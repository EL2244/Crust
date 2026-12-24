import Rime.Estimates.Repair.Proof.Recorded.Wit
import Rime.Estimates.Repair.Proof.Recorded.WitRun
noncomputable section
namespace Rime.Estimates.Repair.Recorded
open Rime.Estimates.Recorded
variable [Caps]
open Classical Finset
open Rime.Estimates.Live (row row_mem row_hinted row_good rowW)
theorem won : Won := fun z hz => by
  have hz : row.t = z.1 ∧ row.n = z.2.1 ∧ z.2.2 < row.t ∧ row.t ≤ row.n := by revert z; decide
  obtain ⟨C, -, e⟩ := exists_subset_card_eq (s := (univ : Finset (Fin row.n))) (n := z.2.2) (by simp; omega)
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by simp; omega)
  exact ⟨row, row_mem, hz.1, hz.2.1, row_hinted, rowW row C i fun _ => 0, ⟨e, hz.2.2.1, hi, Live.toyScheme_binds⟩, _,
    (Live.good_wins row_good C i _ .weak).trans_le (order.1 row _ _).1⟩
theorem witnessed : Witnessed := ⟨won, flagged, bites, tests, zeroed⟩
end Rime.Estimates.Repair.Recorded
