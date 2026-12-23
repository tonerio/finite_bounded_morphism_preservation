/-
Copyright 2026 tonerio.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import FinitePreservation.Model
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Finite.List

/-!
# Preservation in the finite without p-definability in the finite

The witness is `witness`, the conjunction of transitivity and irreflexivity.

* Preservation in the finite (`witness_preservedInFinite`). Transitivity passes along back and
  forth. For irreflexivity, a reflexive world of the image would have a nonempty preimage in
  which every world has a successor inside the preimage. In a finite transitive irreflexive frame
  this is impossible, since the number of successors strictly decreases along an edge.
* No p-sentence is equivalent to the witness in the finite (`not_equivalentInFinite`). Let `k` be
  the quantifier rank of a p-sentence `ψ` and `n = k + 1`. `treeFrame n` is the complete `n`-ary
  tree of height `n` under the strict prefix order, a model of the witness. `chainFrame n` is
  `{0, ..., n}` where `i` sees `j` iff `j < i` or `i = n`; the top `n` carries a loop, so
  `chainFrame n` is not a model. The generic lemma `transfer` shows that p-formulas of rank at
  most `j` pass from one frame to another along any family of positions with the atomic, forth,
  back and bounded-back properties (`GameProps`). Duplicator's positions (`Good`) are lists of
  pairs lying on the graph of one global homomorphism `g` from the tree to `chainFrame n` that
  satisfies the invariant `J`. Existential moves are answered by `g` itself. Universal and
  bounded universal moves are answered by redefining `g` on the subtree below a fresh child
  (`extend`).
* Consistency checks. Every p-sentence is preserved under surjective bounded morphisms between
  arbitrary frames (`preserved_of_isPFormula`, the inductive argument mentioned in Section 3.5 of
  the paper), while the witness is not (`witness_not_preserved`): the natural numbers under `<`
  map onto a single reflexive world.
-/

@[expose] public section

namespace FinitePreservation

/-! ## Part 1: the witness sentence and its preservation in the finite -/

/-- Transitivity and irreflexivity: `∀x ∀y ∀z (R x y ∧ R y z → R x z) ∧ ∀x ¬ R x x`. -/
def witness : Formula :=
  .conj (.all 0 (.all 1 (.all 2 (.imp (.conj (.rel 0 1) (.rel 1 2)) (.rel 0 2)))))
    (.all 0 (.neg (.rel 0 0)))

theorem witness_isSentence : witness.IsSentence := by
  unfold Formula.IsSentence
  decide

theorem sat_witness (F : Frame) (v : ℕ → F.World) :
    witness.Sat F v ↔ (∀ a b c, F.R a b → F.R b c → F.R a c) ∧ ∀ a, ¬ F.R a a := by
  simp [witness, Formula.Sat]

theorem models_witness (F : Frame) :
    F.Models witness ↔ (∀ a b c, F.R a b → F.R b c → F.R a c) ∧ ∀ a, ¬ F.R a a := by
  refine ⟨fun h => ?_, fun h v => (sat_witness F v).2 h⟩
  obtain ⟨w⟩ := F.nonempty
  exact (sat_witness F fun _ => w).1 (h _)

theorem witness_preservedInFinite : PreservedInFinite witness := by
  intro F G hF _ f hsurj hf hFw
  rw [models_witness] at hFw ⊢
  obtain ⟨htr, hirr⟩ := hFw
  refine ⟨fun u v w huv hvw => ?_, fun u huu => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj u
    obtain ⟨y, hxy, rfl⟩ := hf.back x v huv
    obtain ⟨z, hyz, rfl⟩ := hf.back y w hvw
    exact hf.forth x z (htr x y z hxy hyz)
  · classical
    have : Fintype F.World := Fintype.ofFinite F.World
    -- every world of the preimage of `u` has a successor in the preimage; impossible
    have key : ∀ m : ℕ, ∀ x : F.World,
        (Finset.univ.filter (fun z => F.R x z)).card < m → f x ≠ u := by
      intro m
      induction m with
      | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
      | succ m ih =>
        intro x hx hfx
        obtain ⟨x', hxx', hx'⟩ := hf.back x u (by rw [hfx]; exact huu)
        have hsub : Finset.univ.filter (fun z => F.R x' z) ⊂
            Finset.univ.filter (fun z => F.R x z) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x', by simp [hxx'], by simp [hirr x']⟩
          · intro z hz
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact htr x x' z hxx' hz
        have := Finset.card_lt_card hsub
        exact ih x' (by omega) hx'
    obtain ⟨x, hx⟩ := hsurj u
    exact key _ x (Nat.lt_succ_self _) hx

/-- The natural numbers under `<`. -/
abbrev natFrame : Frame where
  World := ℕ
  R a b := a < b
  nonempty := ⟨0⟩

/-- A single reflexive world. -/
abbrev loopFrame : Frame where
  World := Unit
  R _ _ := True
  nonempty := ⟨()⟩

/-- Over arbitrary frames the witness is not preserved: the constant map from the natural numbers
under `<` onto a single reflexive world is a surjective bounded morphism. -/
theorem witness_not_preserved : ¬ Preserved witness := by
  intro h
  have hN : natFrame.Models witness :=
    (models_witness natFrame).2 ⟨fun _ _ _ hab hbc => lt_trans hab hbc, fun a => lt_irrefl a⟩
  have hL := h natFrame loopFrame (fun _ => ()) (fun _ => ⟨0, rfl⟩)
    ⟨fun _ _ _ => trivial, fun w _ _ => ⟨w + 1, Nat.lt_succ_self w, rfl⟩⟩ hN
  exact ((models_witness loopFrame).1 hL).2 () trivial

/-! ## Part 2: the generic transfer lemma for p-formulas -/

/-- The quantifier rank of a formula. -/
def Formula.qrank : Formula → ℕ
  | .falsum | .verum | .eq _ _ | .rel _ _ => 0
  | .neg φ => φ.qrank
  | .conj φ ψ | .disj φ ψ | .imp φ ψ => max φ.qrank ψ.qrank
  | .all _ φ | .ex _ φ => φ.qrank + 1

/-- Properties of a family of positions that suffice to transfer p-formulas from `F₁` to `F₂`.
`Good j P` says that the list of pairs `P` is a position from which `j` more rounds can be
played. -/
structure GameProps (F₁ F₂ : Frame) (Good : ℕ → List (F₁.World × F₂.World) → Prop) :
    Prop where
  atom_eq : ∀ j P p q, Good j P → p ∈ P → q ∈ P → p.1 = q.1 → p.2 = q.2
  atom_rel : ∀ j P p q, Good j P → p ∈ P → q ∈ P → F₁.R p.1 q.1 → F₂.R p.2 q.2
  forth : ∀ j P a, Good (j + 1) P → ∃ b, Good j ((a, b) :: P)
  back : ∀ j P b, Good (j + 1) P → ∃ a, Good j ((a, b) :: P)
  bounded_back : ∀ j P p b, Good (j + 1) P → p ∈ P → F₂.R p.2 b →
    ∃ a, F₁.R p.1 a ∧ Good j ((a, b) :: P)

theorem fv_step {F₁ F₂ : Frame} (P : List (F₁.World × F₂.World)) (s : ℕ → F₁.World)
    (t : ℕ → F₂.World) (x : ℕ) (a : F₁.World) (b : F₂.World) (S : Finset ℕ)
    (hfv : ∀ v ∈ S.erase x, (s v, t v) ∈ P) :
    ∀ v ∈ S, (Function.update s x a v, Function.update t x b v) ∈ (a, b) :: P := by
  intro v hv
  by_cases hvx : v = x
  · subst hvx
    simp
  · rw [Function.update_of_ne hvx, Function.update_of_ne hvx]
    exact List.mem_cons_of_mem _ (hfv v (Finset.mem_erase.2 ⟨hvx, hv⟩))

theorem transfer {F₁ F₂ : Frame} {Good : ℕ → List (F₁.World × F₂.World) → Prop}
    (hG : GameProps F₁ F₂ Good) {ψ : Formula} (hψ : IsPFormula ψ) :
    ∀ (j : ℕ) (P : List (F₁.World × F₂.World)) (s : ℕ → F₁.World) (t : ℕ → F₂.World),
      ψ.qrank ≤ j → Good j P → (∀ v ∈ ψ.freeVars, (s v, t v) ∈ P) → ψ.Sat F₁ s →
        ψ.Sat F₂ t := by
  induction hψ with
  | falsum => intro _ _ _ _ _ _ _ h; exact h
  | verum => intro _ _ _ _ _ _ _ _; trivial
  | eq x y =>
    intro j P s t _ hP hfv h
    exact hG.atom_eq j P (s x, t x) (s y, t y) hP (hfv x (by simp [Formula.freeVars]))
      (hfv y (by simp [Formula.freeVars])) h
  | rel x y =>
    intro j P s t _ hP hfv h
    exact hG.atom_rel j P (s x, t x) (s y, t y) hP (hfv x (by simp [Formula.freeVars]))
      (hfv y (by simp [Formula.freeVars])) h
  | conj _ _ ih₁ ih₂ =>
    intro j P s t hr hP hfv h
    simp only [Formula.qrank, max_le_iff] at hr
    exact ⟨ih₁ j P s t hr.1 hP (fun v hv => hfv v (by simp [Formula.freeVars, hv])) h.1,
      ih₂ j P s t hr.2 hP (fun v hv => hfv v (by simp [Formula.freeVars, hv])) h.2⟩
  | disj _ _ ih₁ ih₂ =>
    intro j P s t hr hP hfv h
    simp only [Formula.qrank, max_le_iff] at hr
    rcases h with h | h
    · exact Or.inl (ih₁ j P s t hr.1 hP (fun v hv => hfv v (by simp [Formula.freeVars, hv])) h)
    · exact Or.inr (ih₂ j P s t hr.2 hP (fun v hv => hfv v (by simp [Formula.freeVars, hv])) h)
  | ex x _ ih =>
    intro j P s t hr hP hfv h
    simp only [Formula.qrank] at hr
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := hG.forth j' P a hP
    exact ⟨b, ih j' _ _ _ (by omega) hb (fv_step P s t x a b _ hfv) ha⟩
  | all x _ ih =>
    intro j P s t hr hP hfv h
    simp only [Formula.qrank] at hr
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    intro b
    obtain ⟨a, ha⟩ := hG.back j' P b hP
    exact ih j' _ _ _ (by omega) ha (fv_step P s t x a b _ hfv) (h a)
  | boundedAll y x hne _ ih =>
    intro j P s t hr hP hfv h
    simp only [Formula.qrank] at hr
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Formula.Sat, Function.update_self, Function.update_of_ne hne] at h ⊢
    intro b hb
    have hy : (s y, t y) ∈ P := hfv y (by simp [Formula.freeVars, hne])
    obtain ⟨a, ha, hgood⟩ := hG.bounded_back j' P (s y, t y) b hP hy hb
    refine ih j' _ _ _ (by omega) hgood (fv_step P s t x a b _ fun v hv => hfv v ?_) (h a ha)
    rw [Finset.mem_erase] at hv
    simp [Formula.freeVars, hv.1, hv.2]

/-! ## Part 3: the tree frame and the looped chain -/

/-- Nodes of the complete `n`-ary tree of height `n`: words of length at most `n`. -/
abbrev Node (n : ℕ) := {l : List (Fin n) // l.length ≤ n}

instance (n : ℕ) : Finite (Node n) := (List.finite_length_le (Fin n) n).to_subtype

/-- The height of a node. -/
def ht {n : ℕ} (x : Node n) : ℕ := n - x.1.length

/-- The strict prefix order on nodes. -/
def TR {n : ℕ} (x y : Node n) : Prop := x.1 <+: y.1 ∧ x.1.length < y.1.length

theorem ht_le {n : ℕ} (x : Node n) : ht x ≤ n := Nat.sub_le _ _

theorem TR_ht {n : ℕ} {x y : Node n} (h : TR x y) : ht y < ht x := by
  unfold ht; have := y.2; have := h.2; omega

theorem pre_ht {n : ℕ} {x y : Node n} (h : x.1 <+: y.1) : ht y ≤ ht x := by
  unfold ht; have := h.length_le; omega

/-- The complete `n`-ary tree of height `n` under the strict prefix order. -/
abbrev treeFrame (n : ℕ) : Frame where
  World := Node n
  R := TR
  nonempty := ⟨⟨[], by simp⟩⟩

/-- `{0, ..., n}` where `i` sees `j` iff `j < i` or `i = n`: a descending chain whose top `n`
sees every world, itself included. -/
abbrev chainFrame (n : ℕ) : Frame where
  World := Fin (n + 1)
  R i j := j.val < i.val ∨ i.val = n
  nonempty := ⟨0⟩

/-! ## Part 4: Duplicator's invariant -/

/-- `g` is a global homomorphism from the tree into the looped chain; the loop `n` is only
used at height at least `j`, and chain worlds are used at heights not above their value and
exactly whenever the height is below `j`. -/
structure J (n j : ℕ) (g : Node n → ℕ) : Prop where
  bound : ∀ x, g x ≤ n
  hom : ∀ x y, TR x y → g y < g x ∨ g x = n
  top : ∀ x, g x = n → j ≤ ht x
  chain : ∀ x, g x < n → ht x ≤ g x ∧ min j (g x) ≤ ht x

theorem J.mono {n j : ℕ} {g : Node n → ℕ} (h : J n (j + 1) g) : J n j g where
  bound := h.bound
  hom := h.hom
  top x hx := by have := h.top x hx; omega
  chain x hx := by have := h.chain x hx; omega

/-- Pigeonhole: some child of `l` has a subtree containing none of the listed words. -/
theorem fresh {n : ℕ} (S : List (List (Fin n))) (hS : S.length < n) (l : List (Fin n)) :
    ∃ c : Fin n, ∀ p ∈ S, ¬ (l ++ [c]) <+: p := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin n)).image (fun c => some c) ⊆
      (S.map (fun p => p[l.length]?)).toFinset := by
    intro o ho
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ho
    obtain ⟨c, rfl⟩ := ho
    obtain ⟨p, hp, hpre⟩ := hcon c
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨p, hp, ?_⟩
    obtain ⟨t, rfl⟩ := hpre
    simp
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
    Fintype.card_fin] at h1
  have h2 := List.toFinset_card_le (S.map (fun p => p[l.length]?))
  rw [List.length_map] at h2
  omega

/-! ## Part 5: Duplicator's answer to a universal move -/

/-- An ancestor of a node in the subtree of `x ++ [c]` lying outside that subtree is an
ancestor of `x` or `x` itself. -/
theorem split_lemma {n : ℕ} (x : Node n) (c : Fin n) (u w : Node n) (hR : TR u w)
    (hu : ¬ (x.1 ++ [c]) <+: u.1) (hw : (x.1 ++ [c]) <+: w.1) : u = x ∨ TR u x := by
  have h1 : u.1 <+: x.1 ++ [c] := by
    rcases List.prefix_or_prefix_of_prefix hR.1 hw with h | h
    · exact h
    · exact absurd h hu
  have h2 : u.1.length ≤ x.1.length := by
    by_contra hcon
    have heq : u.1 = x.1 ++ [c] := h1.eq_of_length_le (by simp; omega)
    exact hu (by simp [heq])
  have h3 : u.1 <+: x.1 := List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) h2
  rcases Nat.lt_or_ge u.1.length x.1.length with h | h
  · exact Or.inr ⟨h3, h⟩
  · exact Or.inl (Subtype.ext (h3.eq_of_length_le h))

/-- The redefined map satisfies the invariant with one round fewer. -/
theorem extend_core {n j : ℕ} {g G' : Node n → ℕ} (hJ : J n (j + 1) g)
    (x x' a : Node n) (y θ m : ℕ) (hy : y ≤ n) (hxy : y < g x ∨ g x = n)
    (hsplit : ∀ u w, TR u w → ¬ x'.1 <+: u.1 → x'.1 <+: w.1 → u = x ∨ TR u x)
    (hhtx : ht x' + 1 = ht x)
    (hθ : θ = if g x = n then j else n)
    (hm : m = min (ht x') (min θ y))
    (hhta : ht a = m)
    (hout : ∀ w, ¬ x'.1 <+: w.1 → G' w = g w)
    (hina : G' a = y)
    (hin : ∀ w, x'.1 <+: w.1 → w ≠ a → G' w = if ht w < θ then ht w else n) :
    J n j G' := by
  have hgx := hJ.bound x
  have hxn := ht_le x
  have hxfacts : (g x = n ∧ θ = j ∧ j + 1 ≤ ht x) ∨
      (g x < n ∧ θ = n ∧ y < g x ∧ ht x ≤ g x ∧ min (j + 1) (g x) ≤ ht x) := by
    by_cases h : g x = n
    · exact Or.inl ⟨h, by rw [hθ, ite_eq_left h], hJ.top x h⟩
    · have hlt : g x < n := lt_of_le_of_ne hgx h
      have hc := hJ.chain x hlt
      refine Or.inr ⟨hlt, by rw [hθ, ite_eq_right h], ?_, hc.1, hc.2⟩
      rcases hxy with h' | h'
      · exact h'
      · exact absurd h' h
  have hinv : ∀ w, x'.1 <+: w.1 → w ≠ a →
      (ht w < θ ∧ G' w = ht w) ∨ (θ ≤ ht w ∧ G' w = n) := by
    intro w hw hwa
    rw [hin w hw hwa]
    by_cases h : ht w < θ
    · exact Or.inl ⟨h, by rw [ite_eq_left h]⟩
    · exact Or.inr ⟨by omega, by rw [ite_eq_right h]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- bound
    intro w
    by_cases hw : x'.1 <+: w.1
    · by_cases hwa : w = a
      · rw [hwa, hina]; exact hy
      · rcases hinv w hw hwa with ⟨_, h⟩ | ⟨_, h⟩
        · rw [h]; exact ht_le w
        · rw [h]
    · rw [hout w hw]; exact hJ.bound w
  · -- homomorphism
    intro u w hR
    have hlt := TR_ht hR
    by_cases hu : x'.1 <+: u.1
    · have hw : x'.1 <+: w.1 := hu.trans hR.1
      have hu' := pre_ht hu
      by_cases hwa : w = a
      · have hua : u ≠ a := fun h => by
          rw [h, ← hwa] at hlt; exact lt_irrefl _ hlt
        have hlt' : ht a < ht u := hwa ▸ hlt
        rw [hwa, hina]
        rcases hinv u hu hua with ⟨h1, h2⟩ | ⟨_, h2⟩
        · rw [h2]; left; omega
        · rw [h2]; right; rfl
      · by_cases hua : u = a
        · have hlt' : ht w < ht a := hua ▸ hlt
          rw [hua, hina]
          rcases hinv w hw hwa with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [h2]; left; omega
          · omega
        · rcases hinv u hu hua with ⟨h1, h2⟩ | ⟨_, h2⟩
          · rcases hinv w hw hwa with ⟨_, h3⟩ | ⟨h3, _⟩
            · rw [h2, h3]; left; exact hlt
            · omega
          · rw [h2]; right; rfl
    · by_cases hw : x'.1 <+: w.1
      · rw [hout u hu]
        have hval : G' w < g x ∨ g x = n := by
          rcases hxfacts with ⟨hgx', -, -⟩ | ⟨-, hθn, hyx, hhx, -⟩
          · exact Or.inr hgx'
          · left
            have hw' := pre_ht hw
            by_cases hwa : w = a
            · rw [hwa, hina]; exact hyx
            · rcases hinv w hw hwa with ⟨_, h⟩ | ⟨h1, _⟩
              · rw [h]; omega
              · omega
        rcases hsplit u w hR hu hw with rfl | hux
        · exact hval
        · have h1 := hJ.hom u x hux
          have h2 := hJ.bound u
          omega
      · rw [hout u hu, hout w hw]; exact hJ.hom u w hR
  · -- the loop is used only high up
    intro w hw
    by_cases hwx : x'.1 <+: w.1
    · have hw' := pre_ht hwx
      by_cases hwa : w = a
      · rw [hwa, hina] at hw
        rw [hwa, hhta, hm]
        rcases hxfacts with ⟨-, hθj, hjx⟩ | ⟨hgx', -, hyx, -, -⟩
        · rw [hθj]; omega
        · omega
      · rcases hinv w hwx hwa with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [h2] at hw; omega
        · rcases hxfacts with ⟨-, hθj, -⟩ | ⟨-, hθn, -, -, -⟩
          · omega
          · omega
    · rw [hout w hwx] at hw
      have := hJ.top w hw
      omega
  · -- chain worlds
    intro w hw
    by_cases hwx : x'.1 <+: w.1
    · by_cases hwa : w = a
      · rw [hwa, hina] at hw ⊢
        rw [hhta, hm]
        rcases hxfacts with ⟨-, hθj, hjx⟩ | ⟨-, hθn, hyx, hhx, hmx⟩
        · rw [hθj]; omega
        · rw [hθn]; omega
      · rcases hinv w hwx hwa with ⟨_, h2⟩ | ⟨_, h2⟩
        · rw [h2]; omega
        · rw [h2] at hw; omega
    · rw [hout w hwx] at hw ⊢
      have := hJ.chain w hw
      omega

/-- Duplicator's answer to a request `y` that is an `R`-successor of the image of `x`:
a fresh descendant `a` of `x` and a new map, unchanged on the listed nodes `S`. -/
theorem extend {n j : ℕ} {g : Node n → ℕ} (hJ : J n (j + 1) g) (S : List (Node n))
    (hS : S.length < n) (x : Node n) (y : ℕ) (hy : y ≤ n) (hxy : y < g x ∨ g x = n) :
    ∃ a : Node n, ∃ g' : Node n → ℕ, TR x a ∧ J n j g' ∧ (∀ p ∈ S, g' p = g p) ∧
      g' a = y := by
  classical
  have hx1 : 1 ≤ ht x := by
    rcases Nat.lt_or_ge (g x) n with h | h
    · have := hJ.chain x h
      rcases hxy with h' | h'
      · omega
      · omega
    · have := hJ.top x (le_antisymm (hJ.bound x) h); omega
  have hxlen : x.1.length < n := by unfold ht at hx1; omega
  obtain ⟨c, hc⟩ := fresh (S.map Subtype.val) (by simpa using hS) x.1
  obtain ⟨x', hx'⟩ : ∃ x' : Node n, x'.1 = x.1 ++ [c] :=
    ⟨⟨x.1 ++ [c], by simp; omega⟩, rfl⟩
  have hhtx : ht x' + 1 = ht x := by
    simp only [ht, hx', List.length_append, List.length_singleton]; omega
  obtain ⟨θ, hθ⟩ : ∃ θ : ℕ, θ = if g x = n then j else n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = min (ht x') (min θ y) := ⟨_, rfl⟩
  have hmle : m ≤ ht x' := by rw [hm]; exact min_le_left _ _
  have hx'2 := x'.2
  obtain ⟨a, ha⟩ : ∃ a : Node n, a.1 = x'.1 ++ (List.range (ht x' - m)).map (fun _ => c) :=
    ⟨⟨x'.1 ++ (List.range (ht x' - m)).map (fun _ => c), by
      simp only [List.length_append, List.length_map, List.length_range]
      unfold ht at hmle ⊢; omega⟩, rfl⟩
  have hhta : ht a = m := by
    simp only [ht, ha, List.length_append, List.length_map, List.length_range]
    unfold ht at hmle; omega
  have hxa : x'.1 <+: a.1 := by rw [ha]; exact List.prefix_append _ _
  refine ⟨a, fun w => if x'.1 <+: w.1 then (if w = a then y else if ht w < θ then ht w else n)
    else g w, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [ha, hx', List.append_assoc]; exact List.prefix_append _ _
    · have := hxa.length_le
      rw [hx'] at this
      simp only [List.length_append, List.length_singleton] at this
      omega
  · refine extend_core hJ x x' a y θ m hy hxy ?_ hhtx hθ hm hhta ?_ ?_ ?_
    · intro u w hR hu hw
      rw [hx'] at hu hw
      exact split_lemma x c u w hR hu hw
    · intro w hw
      show (if x'.1 <+: w.1 then _ else g w) = g w
      rw [ite_eq_right hw]
    · show (if x'.1 <+: a.1 then (if a = a then y else _) else g a) = y
      rw [ite_eq_left hxa, ite_eq_left rfl]
    · intro w hw hwa
      show (if x'.1 <+: w.1 then (if w = a then y else _) else g w) = _
      rw [ite_eq_left hw, ite_eq_right hwa]
  · intro p hp
    have hnp : ¬ x'.1 <+: p.1 := by
      rw [hx']; exact hc p.1 (List.mem_map_of_mem hp)
    show (if x'.1 <+: p.1 then _ else g p) = g p
    rw [ite_eq_right hnp]
  · show (if x'.1 <+: a.1 then (if a = a then y else _) else g a) = y
    rw [ite_eq_left hxa, ite_eq_left rfl]

/-! ## Part 6: the game positions and failure of p-definability in the finite -/

/-- Duplicator's positions: at most `k - j` pairs, all on the graph of one map satisfying
the invariant. -/
def Good (n k : ℕ) (j : ℕ) (P : List (Node n × Fin (n + 1))) : Prop :=
  P.length + j ≤ k ∧ ∃ g : Node n → ℕ, J n j g ∧ ∀ p ∈ P, g p.1 = p.2.val

/-- The root of the tree. -/
def root (n : ℕ) : Node n := ⟨[], by simp⟩

theorem ht_root (n : ℕ) : ht (root n) = n := by
  simp [ht, root]

theorem J.at_root {n j : ℕ} {g : Node n → ℕ} (h : J n j g) : g (root n) = n := by
  rcases Nat.lt_or_ge (g (root n)) n with h1 | h1
  · have := (h.chain _ h1).1
    rw [ht_root] at this
    omega
  · exact le_antisymm (h.bound _) h1

theorem gameProps (n k : ℕ) (hk : k ≤ n) :
    GameProps (treeFrame n) (chainFrame n) (Good n k) where
  atom_eq := by
    rintro j P p q ⟨-, g, -, hg⟩ hp hq hpq
    apply Fin.ext
    rw [← hg p hp, ← hg q hq, hpq]
  atom_rel := by
    rintro j P p q ⟨-, g, hJ, hg⟩ hp hq hpq
    show q.2.val < p.2.val ∨ p.2.val = n
    rw [← hg p hp, ← hg q hq]
    exact hJ.hom _ _ hpq
  forth := by
    rintro j P a ⟨hlen, g, hJ, hg⟩
    refine ⟨⟨g a, Nat.lt_succ_of_le (hJ.bound _)⟩, ?_, g, hJ.mono, ?_⟩
    · simp only [List.length_cons]; omega
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact hg p hp
  back := by
    rintro j P b ⟨hlen, g, hJ, hg⟩
    have hb : b.val ≤ n := Nat.lt_succ_iff.mp b.2
    obtain ⟨a, g', -, hJ', hS, hga⟩ := extend hJ (P.map (fun p => p.1))
      (by simp only [List.length_map]; omega) (root n) b.val hb (Or.inr hJ.at_root)
    refine ⟨a, ?_, g', hJ', ?_⟩
    · simp only [List.length_cons]; omega
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hga
      · rw [hS _ (List.mem_map_of_mem hp)]; exact hg p hp
  bounded_back := by
    rintro j P p b ⟨hlen, g, hJ, hg⟩ hp hpb
    have hb : b.val ≤ n := Nat.lt_succ_iff.mp b.2
    have hpb' : b.val < g p.1 ∨ g p.1 = n := by rw [hg p hp]; exact hpb
    obtain ⟨a, g', hxa, hJ', hS, hga⟩ := extend hJ (P.map (fun p => p.1))
      (by simp only [List.length_map]; omega) p.1 b.val hb hpb'
    refine ⟨a, hxa, ?_, g', hJ', ?_⟩
    · simp only [List.length_cons]; omega
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hga
      · rw [hS _ (List.mem_map_of_mem hq)]; exact hg q hq

theorem good_init (n k : ℕ) (hk : k ≤ n) : Good n k k [] := by
  refine ⟨by simp, ht, ?_, by simp⟩
  exact {
    bound := ht_le
    hom := fun _ _ h => Or.inl (TR_ht h)
    top := fun _ hx => by omega
    chain := fun _ _ => ⟨le_rfl, min_le_right _ _⟩ }

theorem treeFrame_models_witness (n : ℕ) : (treeFrame n).Models witness := by
  rw [models_witness]
  exact ⟨fun _ _ _ hab hbc => ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩,
    fun _ h => lt_irrefl _ h.2⟩

theorem chainFrame_not_models_witness (n : ℕ) : ¬ (chainFrame n).Models witness := by
  rw [models_witness]
  rintro ⟨-, hirr⟩
  exact hirr ⟨n, Nat.lt_succ_self n⟩ (Or.inr rfl)

/-- No p-sentence is equivalent in the finite to the witness. -/
theorem not_equivalentInFinite {ψ : Formula} (hψ : IsPFormula ψ) (hs : ψ.IsSentence) :
    ¬ EquivalentInFinite witness ψ := by
  intro h
  apply chainFrame_not_models_witness (ψ.qrank + 1)
  rw [h _ (inferInstanceAs (Finite (Fin _)))]
  intro t
  have hT : (treeFrame (ψ.qrank + 1)).Models ψ :=
    (h _ (inferInstanceAs (Finite (Node _)))).1 (treeFrame_models_witness _)
  refine transfer (gameProps (ψ.qrank + 1) ψ.qrank (Nat.le_succ _)) hψ ψ.qrank []
    (fun _ => root _) t le_rfl (good_init _ _ (Nat.le_succ _)) ?_ (hT _)
  intro v hv
  rw [Formula.IsSentence] at hs
  simp [hs] at hv

/-! ## Part 7: p-sentences are preserved over arbitrary frames -/

/-- p-formulas pass from `F` to `G` along a surjective bounded morphism, assignment by
assignment. -/
theorem sat_comp_of_isPFormula {F G : Frame} {f : F.World → G.World}
    (hsurj : Function.Surjective f) (hf : IsBoundedMorphism F G f) {ψ : Formula}
    (hψ : IsPFormula ψ) : ∀ v : ℕ → F.World, ψ.Sat F v → ψ.Sat G (f ∘ v) := by
  induction hψ with
  | falsum => intro _ h; exact h
  | verum => intro _ _; trivial
  | eq x y =>
    intro v h
    simp only [Formula.Sat, Function.comp_apply] at h ⊢
    rw [h]
  | rel x y =>
    intro v h
    simp only [Formula.Sat, Function.comp_apply] at h ⊢
    exact hf.forth _ _ h
  | conj _ _ ih₁ ih₂ => intro v h; exact ⟨ih₁ v h.1, ih₂ v h.2⟩
  | disj _ _ ih₁ ih₂ => intro v h; exact h.imp (ih₁ v) (ih₂ v)
  | ex x _ ih =>
    intro v h
    obtain ⟨a, ha⟩ := h
    refine ⟨f a, ?_⟩
    rw [← Function.comp_update]
    exact ih _ ha
  | all x _ ih =>
    intro v h b
    obtain ⟨a, rfl⟩ := hsurj b
    rw [← Function.comp_update]
    exact ih _ (h a)
  | boundedAll y x hne _ ih =>
    intro v h
    simp only [Formula.Sat, Function.update_self, Function.update_of_ne hne] at h ⊢
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hf.back (v y) b hb
    rw [← Function.comp_update]
    exact ih _ (h a ha)

/-- Every p-formula is preserved under surjective bounded morphisms, over arbitrary frames. -/
theorem preserved_of_isPFormula {ψ : Formula} (hψ : IsPFormula ψ) : Preserved ψ := by
  intro F G f hsurj hf hF v
  have hv : f ∘ (Function.surjInv hsurj ∘ v) = v :=
    funext fun n => Function.surjInv_eq hsurj (v n)
  rw [← hv]
  exact sat_comp_of_isPFormula hsurj hf hψ _ (hF _)

end FinitePreservation
