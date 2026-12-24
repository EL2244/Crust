import Graupel.Keygen.Whole.Proof.Read
/-! # Key generation: the moduli of the groups in the layout -/
namespace Graupel.Keygen.Whole.Moduli
open Finset
open Checks (prime)

theorem row : ∀ r ∈ allRows, ∏ l with prime l ∈ r.primes, prime l = r.primes.prod ∧ 2 ^ 83 ≤ r.primes.prod := by decide +kernel
theorem tie_value : ∏ l : Fin 34 with l.val < 3, prime l = 232798721 * 234572801 * 232207361 := by decide +kernel
attribute [local irreducible] rowsUnderSk rowsUnderOk group
theorem of_group (g : Group) : ∏ l with prime l ∈ g.primes, prime l = g.primes.prod ∧ 2 ^ 83 ≤ g.primes.prod := by
  rcases g with i | i | _ | j
  · exact row _ (Read.mem_sk i)
  · exact row _ (List.mem_of_mem_filter (show _ ∈ allRows.filter _ by unfold rowsUnderOk at *; exact List.getElem_mem i.2))
  · decide +kernel
  · show ∏ l with prime l ∈ lockPrimes, prime l = lockPrimes.prod ∧ 2 ^ 83 ≤ lockPrimes.prod
    decide +kernel
theorem modulus_some {b : Fin 55} {g : Group} (h : group b = some g) : layout.modulus b = g.primes.prod := by
  rw [← (of_group g).1]
  exact prod_congr (Finset.ext fun l => by simp only [h, mem_filter, Option.elim_some]) fun _ _ => rfl
theorem modulus_none {b : Fin 55} (h : group b = none) : layout.modulus b = 232798721 * 234572801 * 232207361 := by
  rw [← tie_value]
  exact prod_congr (Finset.ext fun l => by simp only [h, mem_filter, Option.elim_none]) fun _ _ => rfl
theorem fits : layout.Fits := fun (b : Fin 55) => by
  have big : 2 ^ 83 ≤ layout.modulus b := by
    cases h : group b with
    | none => rw [modulus_none h]; norm_num
    | some g => rw [modulus_some h]; exact (of_group g).2
  refine ⟨?_, le_trans ?_ (Nat.pow_le_pow_left big 2)⟩ <;> dsimp only <;> split_ifs <;> norm_num
end Graupel.Keygen.Whole.Moduli
