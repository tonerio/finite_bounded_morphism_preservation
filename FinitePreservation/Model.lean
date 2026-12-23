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

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic

/-!
# First-order frame logic, bounded morphisms and p-formulas

The definitions below follow Section 3 of J. van Benthem, B. ten Cate and X. Yang, *When do modal
definability and preservation theorems transfer to the finite?*, arXiv:2603.12171v1
(12 March 2026).

* Formulas are first-order formulas with equality over a signature with a single binary relation
  symbol `R` (from Section 3.2 on, the paper considers signatures of binary relations only).
  Variables are natural numbers, and the atomic formulas are `⊥`, `⊤`, `x = y` and `R x y`.
* A frame is a nonempty set of worlds with one accessibility relation. A formula is true in a
  frame when it is satisfied under every assignment of worlds to variables; for sentences this
  is the usual notion of truth.
* A bounded morphism (Definition 3.7) is a map satisfying the forth condition
  `R w v → R' (f w) (f v)` and the back condition `R' (f w) u → ∃ v, R w v ∧ f v = u`.
* The p-formulas of Section 3.5 are built from atomic formulas using conjunction, disjunction,
  existential and universal quantifiers, and bounded universal quantifiers `∀x (R y x → ⋯)`,
  where `y` is a variable distinct from `x` (the convention for bounded quantifiers stated in
  Section 3.3).
* A formula is preserved under surjective bounded morphisms (Theorem 3.15) when its truth passes
  from every frame to each of its bounded morphic images. The finite version quantifies over
  finite frames only, and two formulas are equivalent in the finite when they are true in the
  same finite frames.
-/

@[expose] public section

namespace FinitePreservation

/-- First-order formulas with equality over a signature with a single binary relation symbol
`R`. Variables are natural numbers. -/
inductive Formula : Type where
  /-- The constant `⊥`. -/
  | falsum : Formula
  /-- The constant `⊤`. -/
  | verum : Formula
  /-- The equality atom `x = y`. -/
  | eq : ℕ → ℕ → Formula
  /-- The relational atom `R x y`. -/
  | rel : ℕ → ℕ → Formula
  /-- Negation `¬ φ`. -/
  | neg : Formula → Formula
  /-- Conjunction `φ ∧ ψ`. -/
  | conj : Formula → Formula → Formula
  /-- Disjunction `φ ∨ ψ`. -/
  | disj : Formula → Formula → Formula
  /-- Implication `φ → ψ`. -/
  | imp : Formula → Formula → Formula
  /-- Universal quantification `∀x φ`. -/
  | all : ℕ → Formula → Formula
  /-- Existential quantification `∃x φ`. -/
  | ex : ℕ → Formula → Formula

namespace Formula

/-- The free variables of a formula. -/
def freeVars : Formula → Finset ℕ
  | falsum | verum => ∅
  | eq x y | rel x y => {x, y}
  | neg φ => φ.freeVars
  | conj φ ψ | disj φ ψ | imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | all x φ | ex x φ => φ.freeVars.erase x

/-- A sentence is a formula without free variables. -/
def IsSentence (φ : Formula) : Prop :=
  φ.freeVars = ∅

end Formula

/-- A Kripke frame: a nonempty set of worlds with one binary accessibility relation. -/
structure Frame where
  /-- The worlds of the frame. -/
  World : Type
  /-- The accessibility relation. -/
  R : World → World → Prop
  /-- Frames have nonempty domains, as first-order structures do. -/
  nonempty : Nonempty World

/-- Satisfaction of a formula in the frame `F` under an assignment `v` of worlds to
variables. -/
def Formula.Sat (F : Frame) : Formula → (ℕ → F.World) → Prop
  | .falsum, _ => False
  | .verum, _ => True
  | .eq x y, v => v x = v y
  | .rel x y, v => F.R (v x) (v y)
  | .neg φ, v => ¬ φ.Sat F v
  | .conj φ ψ, v => φ.Sat F v ∧ ψ.Sat F v
  | .disj φ ψ, v => φ.Sat F v ∨ ψ.Sat F v
  | .imp φ ψ, v => φ.Sat F v → ψ.Sat F v
  | .all x φ, v => ∀ a : F.World, φ.Sat F (Function.update v x a)
  | .ex x φ, v => ∃ a : F.World, φ.Sat F (Function.update v x a)

/-- `φ` is true in the frame `F`: it is satisfied under every assignment. -/
def Frame.Models (F : Frame) (φ : Formula) : Prop :=
  ∀ v : ℕ → F.World, φ.Sat F v

/-- A bounded morphism from `F` to `G` (Definition 3.7). -/
structure IsBoundedMorphism (F G : Frame) (f : F.World → G.World) : Prop where
  /-- The forth condition: `R w v` implies `R' (f w) (f v)`. -/
  forth : ∀ w v : F.World, F.R w v → G.R (f w) (f v)
  /-- The back condition: `R' (f w) u` implies `R w v` for some `v` with `f v = u`. -/
  back : ∀ (w : F.World) (u : G.World), G.R (f w) u → ∃ v : F.World, F.R w v ∧ f v = u

/-- The p-formulas of Section 3.5. -/
inductive IsPFormula : Formula → Prop where
  /-- The atomic formula `⊥`. -/
  | falsum : IsPFormula .falsum
  /-- The atomic formula `⊤`. -/
  | verum : IsPFormula .verum
  /-- Equality atoms `x = y`. -/
  | eq (x y : ℕ) : IsPFormula (.eq x y)
  /-- Relational atoms `R x y`. -/
  | rel (x y : ℕ) : IsPFormula (.rel x y)
  /-- Conjunction. -/
  | conj {φ ψ : Formula} : IsPFormula φ → IsPFormula ψ → IsPFormula (.conj φ ψ)
  /-- Disjunction. -/
  | disj {φ ψ : Formula} : IsPFormula φ → IsPFormula ψ → IsPFormula (.disj φ ψ)
  /-- Existential quantification `∃x φ`. -/
  | ex (x : ℕ) {φ : Formula} : IsPFormula φ → IsPFormula (.ex x φ)
  /-- Universal quantification `∀x φ`. -/
  | all (x : ℕ) {φ : Formula} : IsPFormula φ → IsPFormula (.all x φ)
  /-- Bounded universal quantification `∀x (R y x → φ)`, with `y` distinct from `x`. -/
  | boundedAll (y x : ℕ) {φ : Formula} : y ≠ x → IsPFormula φ →
      IsPFormula (.all x (.imp (.rel y x) φ))

/-- `φ` is preserved under surjective bounded morphisms: whenever `φ` is true in a frame `F` and
`f` is a surjective bounded morphism from `F` to `G`, `φ` is true in `G`. -/
def Preserved (φ : Formula) : Prop :=
  ∀ (F G : Frame) (f : F.World → G.World), Function.Surjective f → IsBoundedMorphism F G f →
    F.Models φ → G.Models φ

/-- `φ` is preserved under surjective bounded morphisms in the finite: the same condition,
required for finite frames `F` and `G` only. -/
def PreservedInFinite (φ : Formula) : Prop :=
  ∀ (F G : Frame), Finite F.World → Finite G.World → ∀ f : F.World → G.World,
    Function.Surjective f → IsBoundedMorphism F G f → F.Models φ → G.Models φ

/-- `φ` and `ψ` are equivalent in the finite: they are true in the same finite frames. -/
def EquivalentInFinite (φ ψ : Formula) : Prop :=
  ∀ F : Frame, Finite F.World → (F.Models φ ↔ F.Models ψ)

end FinitePreservation
