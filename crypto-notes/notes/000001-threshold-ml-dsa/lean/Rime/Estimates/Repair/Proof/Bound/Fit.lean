import Rime.Estimates.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Statement.Terms
import Rime.Estimates.Repair.Proof.Work
noncomputable section
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
export Rime.Estimates.Bound (row_sizes)
theorem fitFlags {ρ : Row} (h : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Fit C' ld) :
    Keygen.Fit (Masked.signer ρ W) C' ld (Rest.Share.work ρ) :=
  ⟨(row_sizes ρ h).1, (row_sizes ρ h).2.1.le, f.honest, f.sub, f.lead, f.small, Masked.countable_ans, f.sound, Masked.works ρ W,
    (row_sizes ρ h).2.1, rfl, fun _ _ _ _ _ => rfl⟩
export Rime.Estimates.Bound (few pos_under pos_counted pos_quantum)
end Rime.Estimates.Repair.Bound
