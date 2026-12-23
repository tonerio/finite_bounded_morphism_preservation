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

public import FinitePreservation.Proof

/-!
# Solution: the preservation theorem for surjective bounded morphisms fails in the finite

Proofs of the declarations stated in `Challenge.lean`. The witness and the argument are in
`FinitePreservation/Proof.lean`.
-/

@[expose] public section

namespace FinitePreservation

theorem preservation_fails_in_finite :
    ∃ φ : Formula, φ.IsSentence ∧ PreservedInFinite φ ∧
      ∀ ψ : Formula, IsPFormula ψ → ψ.IsSentence → ¬ EquivalentInFinite φ ψ :=
  ⟨witness, witness_isSentence, witness_preservedInFinite,
    fun _ hψ hs => not_equivalentInFinite hψ hs⟩

theorem not_finite_version_of_theorem_3_15 :
    ¬ ∀ φ : Formula, φ.IsSentence →
      (PreservedInFinite φ ↔
        ∃ ψ : Formula, IsPFormula ψ ∧ ψ.IsSentence ∧ EquivalentInFinite φ ψ) := fun h => by
  obtain ⟨ψ, hψ, hs, he⟩ := (h witness witness_isSentence).1 witness_preservedInFinite
  exact not_equivalentInFinite hψ hs he

theorem pSentence_preserved :
    ∀ ψ : Formula, IsPFormula ψ → ψ.IsSentence → Preserved ψ :=
  fun _ hψ _ => preserved_of_isPFormula hψ

theorem exists_preservedInFinite_not_preserved :
    ∃ φ : Formula, φ.IsSentence ∧ PreservedInFinite φ ∧ ¬ Preserved φ :=
  ⟨witness, witness_isSentence, witness_preservedInFinite, witness_not_preserved⟩

end FinitePreservation
