import Pingo.Robust.Statement.Figures
import Pingo.Robust.Proof.Responses.Priced
import Pingo.Bound.Proof.Sums
/-! # Robust Pingo: the sum over a block and the count of kept pieces -/
noncomputable section
namespace Pingo.Robust.Proof
open Finset Common
open Pingo.Bound (proofSum halvedSum)
open Pingo.Bound.Proof

theorem blocks : Blocks := by
  intro x hx
  refine ⟨fun n two known s y e hs b hn => ?_, ?_⟩
  · have p0 : 0 ≤ proofSum := by rw [proofSum_eq]; norm_num
    have h0 : 0 ≤ halvedSum := le_trans (by norm_num) le_halvedSum
    refine (sum_le_count (by cases two <;> simp <;> positivity)
      (fun i => add_le_add (proof_le (hs i) two) ((priced x hx _ _ (b i)).2 two).2) hn).trans ?_
    rw [sBlock, ← add_div, ← mul_div_assoc]
    gcongr
    cases two
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have : x.1 ∈ rows := (List.of_mem_zip hx).1
    simp only [rows, Coin.rows, List.getElem_cons_succ, List.getElem_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> norm_num [Bound.pieces, Bound.turns, entries_eq, (by decide : Coin.Key.ramp ≠ .family)]

end Pingo.Robust.Proof
