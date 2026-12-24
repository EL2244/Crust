import Moulin.Proof.Engine.BridgeLaw
import MoulinUnaided.Carries.Proof.Engine.BridgeUp
import MoulinUnaided.Carries.Proof.Model.Network
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Bridge
open Classical Finset
open scoped ENNReal
open _root_.Common (ofCoins Tab lazy lazyT lazyT_bind lazyT_map lazy_bind lazy_map)
variable {G : Setup} {F : Face G} {α β γ ι : Type}

variable (K : After F α)
variable {K} {h} (hh : Hosts K h)
include hh
variable (ρ : Rules G) (s : Crs G) (μ : Mode F) (acc : World G → Prop)
def hostC (K : After F α) (x : Move F) (t : (Crs G × Mode F) × World G × K.σ) :
    Common.Prog K.Z K.V (x.Reply × (Crs G × Mode F) × World G × K.σ) :=
  (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (answerC ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2
theorem law_codedC (A : Common.Prog (Move F) Move.Reply α) (v : World G) (w : St K) :
    (distM 0 (((coded A).serve (answerC ρ s (upMode μ)) v).serve h w)).map (fun r => r.2.2 && decide (acc r.1.2)) =
      lazy K.ν (A.serve (hostC ρ K) ((s, μ), v, w.1.1) >>= fun r => ending acc K r.1 r.2) w.1.2 := by
  have e (x' : Move (more F α)) (k' : x'.Reply → Coin.Prog (Move (more F α)) Move.Reply Unit) (v w) :
      distM 0 (((Coin.Prog.ask x' k').serve (answerC ρ s (upMode μ)) v).serve h w) =
      (distM 0 ((answerC ρ s (upMode μ) x' v).serve h w)).bind fun r =>
        distM 0 (((k' r.1.1).serve (answerC ρ s (upMode μ)) r.1.2).serve h r.2) :=
    (congrArg (distM 0) (serve_bind h _ _ w)).trans (lawM_bind _ _ _)
  have aux (y) (v w) : distM 0 ((answerC ρ s (upMode μ) (.base (.inr y)) v).serve h w) =
      (distM 0 (h (.base (.inr y)) w)).map fun r => ((some r.1, v), r.2) := by
    rw [answerC_base, answer, if_pos (show (more F α).outer (.inr y) from trivial), serve_map, lawM_map]
    exact congrArg _ (congrArg _ (bind_pure (h (.base (.inr y)) w)))
  induction A generalizing v w with
  | ret a =>
    rw [coded, e, aux, hh.last, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun b => PMF.pure_map _ _)) ?_
    exact (lazy_map _ _ _).symm
  | draw p k ih =>
    rw [coded, e, aux, hh.pick, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    exact (congrArg _ (funext fun n => ih _ v w)).trans (bind_code p fun b =>
      lazy K.ν ((k b).serve (hostC ρ K) ((s, μ), v, w.1.1) >>= fun r => ending acc K r.1 r.2) w.1.2)
  | ask x k ih =>
    have e' : lazy K.ν ((Common.Prog.ask x k).serve (hostC ρ K) ((s, μ), v, w.1.1) >>= fun r => ending acc K r.1 r.2) w.1.2 =
        (lazyT K.ν ((ofCoins (answerC ρ s μ x v)).serve K.around w.1.1) w.1.2).bind fun r =>
          lazy K.ν ((k r.1.1.1).serve (hostC ρ K) ((s, μ), r.1.1.2, r.1.2) >>= fun r => ending acc K r.1 r.2) r.2 := by
      refine (congrArg (lazy K.ν · w.1.2) (bind_assoc (hostC ρ K x _) _ _)).trans ?_
      rw [lazy_bind, hostC, lazyT_map, PMF.bind_map]; rfl
    rw [e']
    cases x
    all_goals
      rw [coded, e]
      first | rw [← up_baseC] | rw [← up_startC] | rw [← up_auditC] | rw [← up_coinC] | rw [← up_gateC] | rw [← up_replyC] | rw [← up_lookC]
      rw [law_up hh, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
end Moulin.Engine.Bridge
