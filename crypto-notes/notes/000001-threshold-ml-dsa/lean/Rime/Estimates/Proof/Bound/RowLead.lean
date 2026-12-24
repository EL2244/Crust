import Rime.Estimates.Proof.Bound.RowBase
import Rime.Estimates.Proof.Box.End
import Rime.Estimates.Proof.Sessions.CountShape
import Rime.Estimates.Proof.Sessions.Sort
noncomputable section
namespace Rime.Estimates.Bound
open Classical Function Shared.Games Common
variable {ok : Clause}
section
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {j : ℕ} (hj : 2 ≤ j)
include hj
theorem leads_sums : Leads (Rest.Share.toSums C') Rest.Dealt.Call.isOra Rest.Sums.Call.isOra (·.cells) (Cells W.qC) (max · 2)
    (Rest.Share.work ρ) 2 j True ok := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Rest.Share.shape ρ W C'
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨coded_if (Rest.Share.coded ρ W j hj), fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
end
theorem written {F : Rest.Core.Frame} {k : ℕ} {s : Rest.Core.State} (h : Rest.Core.Small F k s) : Written (k * F.na) (s.g, s.set) :=
  ⟨h.1, h.2.1.trans (by exact_mod_cast Nat.mul_le_mul_left k h.2.2)⟩
end Rime.Estimates.Bound
