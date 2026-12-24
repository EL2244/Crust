import Rime.BoundSessions.Proof.Sessions.Plan
import Rime.BoundSessions.Proof.Sessions.ShareCountShape
import Rime.BoundSessions.Proof.Sessions.ShareSort
import Rime.Proof.Bound.RowSide
open Common.Hop
noncomputable section
namespace Rime.BoundSessions
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen
open Rime.Bound
theorem leads_sums {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {j : ℕ} (hj : 2 ≤ j) (adds : Prop) :
    ShapedAbove (Share.toSums C') Dealt.Call.isOra Sums.Call.isOra (·.cells) (Bound.Cells W.qC) (max · 2) (Share.work ρ) 2 j adds := by
  obtain ⟨a, Inv, b, c, -, d⟩ := Share.shape ρ W C'
  refine ⟨_, Inv, a, c, d, b, fun _ => ⟨Share.coded ρ W j hj, fun y hy => ?_⟩⟩
  cases y with
  | f y => exact ⟨.f y, rfl, rfl⟩
  | _ => cases hy
variable (tl : Tools) (ls : Lasts) (led : Led)

include tl ls led
omit tl ls led in
theorem flat_points (ρ : Row) (W : World ρ.n) : Flat (Sg ρ W).law := fun u => by cases u <;> exact even fun _ => rfl
end Rime.BoundSessions
