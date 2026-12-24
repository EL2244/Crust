import Sylvanite.Proof.Math.Quantum.Block
import Sylvanite.Spec.Lemmas.Math.Quantum.SparseDb
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Quantum.SparseDb
/-!
Erasing an entry of the database does not raise `raw`, and bounds on the number of sorted lists `SDb` of at most `T`
pairs.
-/
open ENNReal Function
namespace Sylvanite.Quantum
set_option linter.unusedSectionVars false
variable {Q K : Type} {R : Q → Type} [DecidableEq Q] {M : Reg Q} [LinearOrder K] (κ : M.D ↪ K)

variable {κ} {l l' : List (Entry R M)}

theorem raw_erase_le' (db : Db R M) (x) : raw (update db x none) ≤ raw db := by
  simpa using raw_erase_le db x (db x)

namespace SDb
variable {T : ℕ}

variable [∀ q, Fintype (R q)]

theorem card_le : Fintype.card (SDb R κ T) ≤ (1 + ∑ x : M.D, Fintype.card (R x)) ^ T := by
  have := Fintype.card_le_of_injective (fun (s : SDb R κ T) (i : Fin T) => s.1[i.1]?)
    fun s s' e => Subtype.ext (List.ext_getElem? fun i => by
      by_cases h : i < T
      · exact congrFun e ⟨i, h⟩
      · rw [List.getElem?_eq_none (by have := s.2.2; omega),
          List.getElem?_eq_none (by have := s'.2.2; omega)])
  simpa [add_comm] using this

/-- The list fits in `T (a + b + 1)` qubits for inputs of `a` bits and values of `b` bits. -/
theorem card_le_pow {a b : ℕ} (ha : M.D.card ≤ 2 ^ a) (hb : ∀ x : M.D, Fintype.card (R x) ≤ 2 ^ b) :
    Fintype.card (SDb R κ T) ≤ 2 ^ (T * (a + b + 1)) := by
  refine card_le.trans ?_
  rw [mul_comm, pow_mul]
  refine Nat.pow_le_pow_left ?_ T
  have h₁ : ∑ x : M.D, Fintype.card (R x) ≤ 2 ^ a * 2 ^ b :=
    (Finset.sum_le_card_nsmul _ _ _ fun x _ => hb x).trans (by simpa using ha)
  have h₂ : 1 ≤ 2 ^ (a + b) := Nat.one_le_two_pow
  rw [pow_succ, pow_add] at *
  omega

end SDb
end Sylvanite.Quantum
