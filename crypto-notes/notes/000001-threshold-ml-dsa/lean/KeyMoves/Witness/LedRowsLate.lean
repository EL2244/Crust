import KeyMoves.Witness.LedRows

/-! # A resharing on late links, and with few good lines, on one table

* `rows_late_first`, `rows_late_last`: a good old line is late once, in round 0 or in round 10.
* `rows_left_out`, `rows_no_source`: the premise on counts fails, the links stand, and no good role is identified. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- Old line 3 is late in round 0. If line 4 confirms, all good new places store. If it does not, they refuse, the run gives no name, and none of them is out. -/
theorem rows_late_first : (∃ r ∈ report [] {1, 2, 3} K₀.all {1, 2, 3} {1, 2, 4} (fun x j => x = 1 ∧ j = old 3) 0 true,
      r.out = [(old 3, false)] ∧ r.named ∧ Lie D₁ K₁ r.points (5, 7)) ∧
    report [] {1, 2, 3} K₀.all {1, 2, 3} {1, 2, 4} (fun x j => x = 1 ∧ j = old 3) 0 false = some ⟨true, true, [(old 3, false)], false, [], [0, 0, 0]⟩ := by
  decide +kernel
/-- Old line 3 is late in round 10 alone, and line 4 does not confirm. The run ends with no name and no finding, so this clause needs timely links. -/
theorem rows_late_last : report [] {1, 2, 3} K₀.all {1, 2, 3} K₀.all (fun x j => x = 12 ∧ j = old 3) 0 false =
    some ⟨true, true, [], false, [], [0, 0, 0]⟩ := by decide +kernel
/-- The honest old line 3 is not invited. A lie of line 4 spoils the run and names nobody. With no lie all good new places store. -/
theorem rows_left_out : report [] {1, 2} {1, 2, 4} {1, 2, 3} {1, 2, 4} (fun _ _ => false) 1 true = some ⟨false, true, [], false, [], [0, 0, 0]⟩ ∧
    ∃ r ∈ report [] {1, 2} {1, 2, 4} {1, 2, 3} {1, 2, 4} (fun _ _ => false) 0 true, r.out = [] ∧ r.named ∧ Lie D₁ K₁ r.points (5, 7) := by decide +kernel
/-- The good old place 3 has lost the source, refuses the invitation and is silent. Line 4 lies, and nobody is identified. -/
theorem rows_no_source : report [3] {1, 2, 3} K₀.all {1, 2, 3} {1, 2, 4} (fun _ _ => false) 1 true =
    some ⟨false, true, [(old 3, false)], false, [], [0, 0, 0]⟩ := by decide +kernel

end KeyMoves.Witness
