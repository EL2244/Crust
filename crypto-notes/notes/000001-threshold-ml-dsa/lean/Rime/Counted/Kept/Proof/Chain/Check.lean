import Rime.Counted.Kept.Proof.Chain.RowA
import Rime.Counted.Kept.Proof.Chain.RowB
import Rime.Counted.Kept.Proof.Chain.RowC
import Rime.Counted.Kept.Proof.Chain.RowD
import Rime.Counted.Kept.Proof.Chain.RowE
import Rime.Counted.Kept.Proof.Chain.RowF
import Rime.Counted.Kept.Proof.Chain.RowG
import Rime.Counted.Kept.Proof.Chain.RowH
import Rime.Counted.Kept.Proof.Chain.RowI
import Rime.Counted.Kept.Proof.Chain.RowJ
open Rime.Counted.Kept.Numbers
namespace Rime.Counted.Kept
theorem covered : ∀ ρ ∈ Rime.rows, Covered table ρ := fun ρ h => by
  obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 h
  have hi : i < 30 := (List.getElem?_eq_some_iff.1 e).1
  interval_cases i
  exacts [covered0 ρ e, covered1 ρ e, covered2 ρ e, covered3 ρ e, covered4 ρ e, covered5 ρ e, covered6 ρ e, covered7 ρ e, covered8 ρ e, covered9 ρ e,
    covered10 ρ e, covered11 ρ e, covered12 ρ e, covered13 ρ e, covered14 ρ e, covered15 ρ e, covered16 ρ e, covered17 ρ e, covered18 ρ e, covered19 ρ e,
    covered20 ρ e, covered21 ρ e, covered22 ρ e, covered23 ρ e, covered24 ρ e, covered25 ρ e, covered26 ρ e, covered27 ρ e, covered28 ρ e, covered29 ρ e]
theorem parts : Parts table := parts_of covered
end Rime.Counted.Kept
