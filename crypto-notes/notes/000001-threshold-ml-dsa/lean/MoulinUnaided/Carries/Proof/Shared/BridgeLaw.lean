import MoulinUnaided.Carries.Proof.Model.Network
import MoulinUnaided.Carries.Proof.Engine.BridgeUp
import MoulinUnaided.Carries.Proof.Shared.Plan
import MoulinUnaided.Proof.Shared.BridgeLaw
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Bridge
open Classical Finset
open Moulin.Engine.Bridge
open scoped ENNReal
open _root_.Common (ofCoins Tab lazy lazyT lazyT_bind lazyT_map lazy_bind lazy_map)
variable {G : Setup} {F : Face G} {α β γ ι : Type} (ν : Naming G)

variable (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F)
theorem up_realOnC : upMode (α := α) (realC ρ : Mode F) = realC ρ := up_realC ρ noStr
theorem up_hybridOnC (π : Moulin.Engine.Task G → Trapdoor G) (i own back) :
    upMode (α := α) (hybridC ρ S π i own back : Mode F) = hybridC ρ S π i own back := by
  unfold upMode hybridC
  congr 1
  funext w c a v
  dsimp only
  split_ifs
  · exact up_boxed (F := F) ρ _ w a v
  · exact congrFun (congrFun (congrFun (congrFun (congrArg Mode.pass (up_realOnC (α := α) ρ)) w) c) a) v
theorem up_baseOnC (x : F.Q) (w) :
    Bridge.up (α := α) (answerC ρ S μ (.base x) w) = answerC ρ S (upMode μ) (.base (.inl x)) w := up_baseC ρ noStr μ x w
theorem up_startOnC (j t w) :
    Bridge.up (α := α) (answerC ρ S μ (.start j t) w) = answerC ρ S (upMode μ) (.start j t) w := up_startC ρ (S t) μ j t w
theorem up_replyOnC (c r h o w) : Bridge.up (α := α) (answerC ρ S μ (.reply c r h o) w) =
    answerC ρ S (upMode μ) (.reply c r h o) w := up_replyC ρ noStr μ c r h o w
theorem up_coinOnC (e d w) :
    Bridge.up (α := α) (answerC ρ S μ (.coin e d) w) = answerC ρ S (upMode μ) (.coin e d) w := by
  by_cases h : Early w e d
  · rw [answer_earlyC _ _ _ h, answer_earlyC _ _ _ h]; rfl
  · exact (congrArg _ (if_neg h)).trans ((up_coinC ρ noStr μ e d w).trans (if_neg h).symm)
theorem up_gateOnC (c v w) :
    Bridge.up (α := α) (answerC ρ S μ (.pass c v) w) = answerC ρ S (upMode μ) (.pass c v) w := up_gateC ρ noStr μ c v w
theorem up_auditOnC (c w) :
    Bridge.up (α := α) (answerC ρ S μ (.audit c) w) = answerC ρ S (upMode μ) (.audit c) w := up_auditC ρ noStr μ c w
theorem up_lookOnC (w) : Bridge.up (α := α) (answerC ρ S μ .look w) = answerC ρ S (upMode μ) .look w := up_lookC ρ noStr μ w
theorem answer_moreC (y) (w) : answerC ρ S (upMode (α := α) μ) (.base (.inr y)) w =
    (fun r => (some r, w)) <$> Coin.call (Top.base (F := more F α) (.inr y)) :=
  (show Moulin.Engine.answerC ρ noStr (upMode (α := α) μ) (.base (.inr y)) w = _ by
    rw [answerC_base, Moulin.Engine.answer, if_pos (show (more F α).outer (.inr y) from trivial)])

variable {K : After F α} {h} (hh : Hosts K h) (s : Crs ν.N) (acc : World G → Prop)
def hostC (K : After F α) (x : Move F) (t : (Crs ν.N × Mode F) × World G × K.σ) :
    Common.Prog K.Z K.V (x.Reply × (Crs ν.N × Mode F) × World G × K.σ) :=
  (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (answerC ρ (ν.str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2
include hh
theorem law_codedC (A : Common.Prog (Move F) Move.Reply α) (v : World G) (w : Bridge.St K) :
    (distM 0 (((coded A).serve (answerC ρ (ν.str s) (upMode μ)) v).serve h w)).map (fun r => r.2.2 && decide (acc r.1.2)) =
      lazy K.ν (A.serve (hostC ν ρ K) ((s, μ), v, w.1.1) >>= fun r => ending ν acc K r.1 r.2) w.1.2 := by
  have e (x' : Move (more F α)) (k' : x'.Reply → Coin.Prog (Move (more F α)) Move.Reply Unit) (v w) :
      distM 0 (((Coin.Prog.ask x' k').serve (answerC ρ (ν.str s) (upMode μ)) v).serve h w) =
      (distM 0 ((answerC ρ (ν.str s) (upMode μ) x' v).serve h w)).bind fun r =>
        distM 0 (((k' r.1.1).serve (answerC ρ (ν.str s) (upMode μ)) r.1.2).serve h r.2) :=
    (congrArg (distM 0) (serve_bind h _ _ w)).trans (lawM_bind _ _ _)
  have aux (y) (v w) : distM 0 ((answerC ρ (ν.str s) (upMode μ) (.base (.inr y)) v).serve h w) =
      (distM 0 (h (.base (.inr y)) w)).map fun r => ((some r.1, v), r.2) := by
    rw [answer_moreC, serve_map, lawM_map]
    exact congrArg _ (congrArg _ (bind_pure (h (.base (.inr y)) w)))
  induction A generalizing v w with
  | ret a =>
    rw [coded, e, aux, hh.last, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun b => PMF.pure_map _ _)) ?_
    exact (lazy_map _ _ _).symm
  | draw p k ih =>
    rw [coded, e, aux, hh.pick, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    exact (congrArg _ (funext fun n => ih _ v w)).trans (bind_code p fun b =>
      lazy K.ν ((k b).serve (hostC ν ρ K) ((s, μ), v, w.1.1) >>= fun r => ending ν acc K r.1 r.2) w.1.2)
  | ask x k ih =>
    have e' : lazy K.ν ((Common.Prog.ask x k).serve (hostC ν ρ K) ((s, μ), v, w.1.1) >>= fun r => ending ν acc K r.1 r.2) w.1.2 =
        (lazyT K.ν ((ofCoins (answerC ρ (ν.str s) μ x v)).serve K.around w.1.1) w.1.2).bind fun r =>
          lazy K.ν ((k r.1.1.1).serve (hostC ν ρ K) ((s, μ), r.1.1.2, r.1.2) >>= fun r => ending ν acc K r.1 r.2) r.2 := by
      refine (congrArg (lazy K.ν · w.1.2) (bind_assoc (hostC ν ρ K x _) _ _)).trans ?_
      rw [lazy_bind, hostC, lazyT_map, PMF.bind_map]; rfl
    rw [e']
    cases x
    all_goals
      rw [coded, e]
      first
        | rw [← up_baseOnC] | rw [← up_startOnC] | rw [← up_auditOnC] | rw [← up_coinOnC] | rw [← up_gateOnC] | rw [← up_replyOnC]
        | rw [← up_lookOnC]
      rw [law_up hh, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
end MoulinUnaided.Engine.Shared.Bridge
