# van Benthem's preservation theorem for surjective bounded morphisms fails over finite frames

J. van Benthem, B. ten Cate and X. Yang
([arXiv:2603.12171](https://arxiv.org/abs/2603.12171v1)) study which modal definability and
preservation theorems survive the restriction to finite structures. Section 3.5 of the paper
defines a *p-formula* as "a first-order formula obtained from atomic formulas (including equality
statements) using conjunction, disjunction, existential and universal quantifiers, and bounded
universal quantifiers of the form `∀x(Ryx → ⋯)`", calls a p-formula without free variables a
*p-sentence*, and recalls van Benthem's preservation theorem (Theorem 3.15, from *Modal Logic and
Classical Logic*, 1985):

> A first-order sentence φ is preserved under surjective bounded morphisms iff φ is equivalent to
> a p-sentence.

The paper then states:

> We conjecture that this preservation theorem fails in the finite.

We prove the conjecture, already for frames with a single binary relation: some first-order
sentence is preserved under surjective bounded morphisms between finite frames but is equivalent
over finite frames to no p-sentence. The proof takes "`R` is transitive and irreflexive" as the
witness. The compared statements are existential and do not name it; it is defined in
[FinitePreservation/Proof.lean](FinitePreservation/Proof.lean).

## Results

[Challenge.lean](Challenge.lean) states the definitions and the four target theorems.
[Solution.lean](Solution.lean) proves the same declarations, and [comparator.json](comparator.json)
checks that the two agree. All targets are in namespace `FinitePreservation`.

| Target | Certified statement |
| --- | --- |
| `preservation_fails_in_finite` | Some first-order sentence is preserved under surjective bounded morphisms between finite frames and is not equivalent over finite frames to any p-sentence. |
| `not_finite_version_of_theorem_3_15` | The finite version of Theorem 3.15 is false: not every first-order sentence satisfies "preserved under surjective bounded morphisms between finite frames iff equivalent over finite frames to a p-sentence". |
| `pSentence_preserved` | Consistency check for the fragment: every p-sentence is preserved under surjective bounded morphisms between arbitrary frames (the "inductive argument" mentioned in Section 3.5). |
| `exists_preservedInFinite_not_preserved` | Consistency check for the finite restriction: some sentence is preserved under surjective bounded morphisms between finite frames but not between arbitrary frames, as Theorem 3.15 predicts for any sentence that is not p-definable. |

The main statement reads:

```lean
theorem preservation_fails_in_finite :
    ∃ φ : Formula, φ.IsSentence ∧ PreservedInFinite φ ∧
      ∀ ψ : Formula, IsPFormula ψ → ψ.IsSentence → ¬ EquivalentInFinite φ ψ
```

## The witness

```text
φ  =  ∀x ∀y ∀z (Rxy ∧ Ryz → Rxz)  ∧  ∀x ¬Rxx
```

On finite frames, `φ` is the first-order correspondent of Löb's axiom `□(□p → p) → □p`
(Theorem 5.5 of the paper). Frame validity of a modal formula is preserved under bounded morphic
images, which explains why `φ` is preserved in the finite. The proof below is direct. Over
arbitrary frames `φ` is not preserved: the constant map from `(ℕ, <)` onto a single reflexive
point is a surjective bounded morphism.

## Proof outline

Everything is in [FinitePreservation/Proof.lean](FinitePreservation/Proof.lean).

* **Preservation in the finite.** Let `f : F → G` be a surjective bounded morphism between finite
  frames, with `F` transitive and irreflexive. For transitivity of `G`, lift a path
  `u → v → w` to `F` by surjectivity and the back condition, compose in `F` and push the edge
  forward. For irreflexivity, suppose `u R u` in `G`. By the back condition, every point `x` of
  the nonempty preimage of `u` has a successor `x'` in that preimage. As `F` is transitive and
  irreflexive, the successor set of `x'` is a proper subset of the successor set of `x`, so the
  successor-set size would decrease forever in a finite frame.
* **No p-sentence is equivalent to `φ` in the finite.** Let `ψ` be a p-sentence of quantifier rank
  `k` and put `n = k + 1`.
  * `treeFrame n` consists of the words of length at most `n` over an `n`-letter alphabet under
    the strict prefix order, the complete `n`-ary tree of height `n`. It is transitive and
    irreflexive, so it satisfies `φ`.
  * `chainFrame n` is `{0, …, n}` with `i R j` iff `j < i` or `i = n`. The top `n` is reflexive,
    so `φ` fails there.
  * `transfer` is the soundness half of a one-sided Ehrenfeucht–Fraïssé game for p-formulas. If
    a family of positions (lists of pairs of points) carries equalities and edges from the first
    frame to the second and has forth, back and bounded-back moves, then a p-formula of rank at
    most `j` that holds in the first frame at a position with `j` rounds left also holds in the
    second frame.
  * Duplicator keeps all pairs on the graph of one homomorphism `g` from the tree to the chain,
    subject to an invariant `J` that depends on the number `j` of rounds left. The loop `n` is
    used only at heights at least `j`, and points of the chain are used at heights not above their
    value (see `J` for the exact invariant). Existential moves are answered by `g` itself. Universal and bounded universal moves
    are answered by redefining `g` on the subtree below a fresh child, which exists by pigeonhole
    because at most `k < n` points are pebbled.
  * Hence `ψ`, which holds in `treeFrame n`, also holds in `chainFrame n`, where `φ` fails.
* **Consistency checks.** `pSentence_preserved` is the usual induction over p-formulas, using
  forth for atoms, surjectivity for `∀` and the back condition for bounded `∀`.
  `exists_preservedInFinite_not_preserved` uses the map `(ℕ, <) → •` described above.

## Modelling choices

The definitions are in [FinitePreservation/Model.lean](FinitePreservation/Model.lean) and are
restated verbatim in [Challenge.lean](Challenge.lean). All section, definition and theorem
numbers refer to the PDF of arXiv:2603.12171v1.

* **Signature.** First-order logic with equality over a single binary relation symbol `R`. From
  Section 3.2 on (last paragraph of Section 3.2), the paper restricts attention to sentences over
  signatures consisting of binary relations only, and Section 3.5 includes equality statements
  among the atomic formulas. One relation is the basic modal case, so a counterexample there
  refutes the finite version of Theorem 3.15.
* **Syntax.** Variables are natural numbers. Formulas are built from `⊥`, `⊤`, `x = y` and `R x y`
  with `¬`, `∧`, `∨`, `→`, `∀x` and `∃x`. Free variables and sentences are defined syntactically.
  The witness uses only `¬`, `∧`, `→`, `∀` and `R`.
* **Frames and truth.** A frame is a nonempty type of worlds with a binary relation
  (Definition 3.7 uses frames `F = (W, (R_a))`; the paper does not discuss empty domains, and
  nonempty domains are the standard convention of first-order and modal semantics). A formula is
  true in a frame when it is satisfied under every assignment; for sentences this is the usual
  notion of truth. The theorems do not depend on this convention. The empty frame is a bounded
  morphic image of the empty frame only, and both separating frames are nonempty. Frames live in
  `Type`, which loses nothing because every finite frame is isomorphic to one on `Fin m`.
* **Bounded morphisms (Definition 3.7).** Forth: `R w v` implies `R' (f w) (f v)`. Back:
  `R' (f w) u` implies `R w v` for some `v` with `f v = u`. The printed phrase "for all `i ≤ n`"
  ranges over the relations of a multi-relational signature and is vacuous here. A bounded morphic
  image is the codomain of a surjective bounded morphism (`Function.Surjective`).
* **p-formulas (Section 3.5).** `IsPFormula` is a predicate on first-order formulas, so a
  p-sentence is literally a first-order sentence. Its atomic formulas are `⊥`, `⊤`, `x = y` and
  `R x y`, closed under `∧`, `∨`, `∃x`, `∀x` and `∀x (R y x → ⋯)`. Implication occurs only as the
  guard of a bounded universal quantifier, and bounded existential quantifiers `∃x (R y x ∧ ⋯)`
  are already covered by `∃`, `∧` and atoms. Two readings go beyond the wording of Section 3.5.
  * `⊥` and `⊤` count as atomic formulas. This only enlarges the fragment, so the non-definability
    half of our theorem becomes stronger. It is also needed for Theorem 3.15 itself: the sentence
    `∃y ∀x ¬Ryx` ("there is a dead end") is preserved under surjective bounded morphisms, while
    every `⊥`-free p-sentence is true in the one-point reflexive frame. Including `⊤` adds
    nothing, since `x = x` expresses it.
  * In `∀x (R y x → ⋯)` the variable `y` is distinct from `x`. Section 3.3 states this
    convention for bounded quantifiers ("`y` is a variable distinct from `x`"). It is also forced
    by the paper's remark that p-sentences are preserved under bounded morphic images: with
    `y = x`, `∀x (R x x → ⊥)` would express irreflexivity, which is not preserved (a 2-cycle maps
    onto a reflexive point). `pSentence_preserved` confirms that the modelled fragment is
    preserved.
* **Preservation and equivalence in the finite.** `PreservedInFinite φ` requires
  `F ⊨ φ → G ⊨ φ` for all finite frames `F`, `G` and every surjective bounded morphism `F → G`.
  Finiteness of `G` already follows from finiteness of `F` and surjectivity. `EquivalentInFinite`
  is "equivalent in the finite" in the sense of Theorem 3.10: the same truth value in every finite
  frame. `Preserved` is the unrestricted notion of Theorem 3.15 and is used only by the two
  consistency checks.
* **Authors.** The arXiv listing names the authors Johan van Benthem, Balder ten Cate and Xi Yang.

## Checking

Lean `4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```sh
lake --wfail build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env leanchecker FinitePreservation.Model
lake env leanchecker FinitePreservation.Proof
lake env leanchecker Solution
lake comparator --config comparator.json --paranoid
scripts/verify-comparator.sh --paranoid
```

`scripts/Audit.lean` checks every declaration in `FinitePreservation` and `Solution` against
`[propext, Classical.choice, Quot.sound]`. Only the isolated `Challenge.lean` contains statement
placeholders. `scripts/verify-comparator.sh` also runs the bundled `con-ron --verified` and
`nanoda_bin` kernels. Extra arguments are passed on to `lake comparator`.

## References

* J. van Benthem, B. ten Cate and X. Yang, *When do modal definability and preservation theorems
  transfer to the finite?*, arXiv:2603.12171v1 (12 March 2026),
  <https://arxiv.org/abs/2603.12171v1>.
* J. van Benthem, *Modal Logic and Classical Logic*, Bibliopolis, Naples, 1985.
