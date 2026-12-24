import Rime.BoundSessions.Proof.Sessions.SharePlan
import Rime.Proof.Bound.SmallIdleBase
import Rime.Proof.Box.Many
import Rime.Witness.Live.KeyEval
noncomputable section
namespace Rime.BoundSessions.Bound
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Bound.Idle
theorem sums_only {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {B : Share.Player ρ W}
    (b : ∀ k, Only (fun _ => False) Any (B k)) (j) : Only (fun _ => False) Any ((Share.toSums C').run B j) :=
  run_quiet (P := Any) (Share.toSums C') Any j ((only_sample _).map fun _ _ => trivial) b fun _ _ _ _ => trivial
theorem ideal_only {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) {B}
    (b : ∀ k, Only (fun _ => False) Any (B k)) (i) : Only (fun _ => False) Any ((Core.Many.toIdeal C').run B i) :=
  run_quiet (P := Any) (Core.Many.toIdeal C') Any i ((only_sample _).bind fun _ _ => trivial) b fun _ _ _ _ => trivial
end Rime.BoundSessions.Bound
