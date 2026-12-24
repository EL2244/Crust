import Ml87.Glaze.Moulin.Proof.Engine.BridgeLaw
import Ml87.Glaze.MoulinUnaided.Proof.Shared.Plan
-- A copy of `MoulinUnaided.Proof.Shared.BridgeLaw`, cut to what is used here, with no constant changed.
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Bridge
open Classical Finset
open Moulin.Engine.Bridge
open scoped ENNReal
open _root_.Common (ofCoins Tab lazy lazyT lazyT_bind lazyT_map lazy_bind lazy_map)
variable {G : Setup} {F : Face G} {α β γ ι : Type} (ν : Naming G)

theorem up_planting : Bridge.up (α := α) (trapdoors ν : Mid F _) = trapdoors ν := by
  simp only [trapdoors, up_family, up_bind, up_pure, elt, up_map, up_each]; rfl
theorem up_names : Bridge.up (α := α) (crs : Mid F (Crs ν.N)) = crs := by
  simp only [crs, up_family, up_bind, up_pure, elt, up_map, up_each, up_below]
variable (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F)
theorem up_realOn : upMode (α := α) (real ρ : Mode F) = real ρ := up_real ρ noStr
theorem up_hybridOn (π : Moulin.Engine.Task G → Trapdoor G) (i own back) :
    upMode (α := α) (hybrid ρ S π i own back : Mode F) = hybrid ρ S π i own back := by
  unfold upMode hybrid
  congr 1
  funext w c a v
  dsimp only
  split_ifs
  · exact up_boxed (F := F) ρ _ w a v
  · exact congrFun (congrFun (congrFun (congrFun (congrArg Mode.pass (up_realOn (α := α) ρ)) w) c) a) v
theorem up_baseOn (x : F.Q) (w) :
    Bridge.up (α := α) (answer ρ S μ (.base x) w) = answer ρ S (upMode μ) (.base (.inl x)) w := up_base ρ noStr μ x w
theorem up_startOn (j t w) :
    Bridge.up (α := α) (answer ρ S μ (.start j t) w) = answer ρ S (upMode μ) (.start j t) w := up_start ρ (S t) μ j t w
theorem up_replyOn (c r h o w) : Bridge.up (α := α) (answer ρ S μ (.reply c r h o) w) =
    answer ρ S (upMode μ) (.reply c r h o) w := up_reply ρ noStr μ c r h o w
theorem up_coinOn (e d w) :
    Bridge.up (α := α) (answer ρ S μ (.coin e d) w) = answer ρ S (upMode μ) (.coin e d) w := by
  by_cases h : Early w e d
  · rw [answer_early _ _ _ h, answer_early _ _ _ h]; rfl
  · exact (congrArg _ (if_neg h)).trans ((up_coin ρ noStr μ e d w).trans (if_neg h).symm)
theorem up_gateOn (c v w) :
    Bridge.up (α := α) (answer ρ S μ (.pass c v) w) = answer ρ S (upMode μ) (.pass c v) w := up_gate ρ noStr μ c v w
theorem up_auditOn (c w) :
    Bridge.up (α := α) (answer ρ S μ (.audit c) w) = answer ρ S (upMode μ) (.audit c) w := up_audit ρ noStr μ c w
theorem up_lookOn (w) : Bridge.up (α := α) (answer ρ S μ .look w) = answer ρ S (upMode μ) .look w := up_look ρ noStr μ w
theorem answer_more (y) (w) : answer ρ S (upMode (α := α) μ) (.base (.inr y)) w =
    (fun r => (some r, w)) <$> Coin.call (Top.base (F := more F α) (.inr y)) :=
  (show Moulin.Engine.answer ρ noStr (upMode (α := α) μ) (.base (.inr y)) w = _ by
    rw [Moulin.Engine.answer, if_pos (show (more F α).outer (.inr y) from trivial)])

variable {K : After F α} {h} (hh : Hosts K h) (s : Crs ν.N) (acc : World G → Prop)
def host (K : After F α) (x : Move F) (t : (Crs ν.N × Mode F) × World G × K.σ) :
    Common.Prog K.Z K.V (x.Reply × (Crs ν.N × Mode F) × World G × K.σ) :=
  (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (answer ρ (ν.str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2
def ending (K : After F α) (a : α) (t : (Crs ν.N × Mode F) × World G × K.σ) : Common.Prog K.Z K.V Bool :=
  (· && decide (acc t.2.1)) <$> K.last a t.2.2
include hh
theorem law_coded (A : Common.Prog (Move F) Move.Reply α) (v : World G) (w : Bridge.St K) :
    (distM 0 (((coded A).serve (answer ρ (ν.str s) (upMode μ)) v).serve h w)).map (fun r => r.2.2 && decide (acc r.1.2)) =
      lazy K.ν (A.serve (host ν ρ K) ((s, μ), v, w.1.1) >>= fun r => ending ν acc K r.1 r.2) w.1.2 := by
  have e (x' : Move (more F α)) (k' : x'.Reply → Coin.Prog (Move (more F α)) Move.Reply Unit) (v w) :
      distM 0 (((Coin.Prog.ask x' k').serve (answer ρ (ν.str s) (upMode μ)) v).serve h w) =
      (distM 0 ((answer ρ (ν.str s) (upMode μ) x' v).serve h w)).bind fun r =>
        distM 0 (((k' r.1.1).serve (answer ρ (ν.str s) (upMode μ)) r.1.2).serve h r.2) :=
    (congrArg (distM 0) (serve_bind h _ _ w)).trans (lawM_bind _ _ _)
  have aux (y) (v w) : distM 0 ((answer ρ (ν.str s) (upMode μ) (.base (.inr y)) v).serve h w) =
      (distM 0 (h (.base (.inr y)) w)).map fun r => ((some r.1, v), r.2) := by
    rw [answer_more, serve_map, lawM_map]
    exact congrArg _ (congrArg _ (bind_pure (h (.base (.inr y)) w)))
  induction A generalizing v w with
  | ret a =>
    rw [coded, e, aux, hh.last, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun b => PMF.pure_map _ _)) ?_
    exact (lazy_map _ _ _).symm
  | draw p k ih =>
    rw [coded, e, aux, hh.pick, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    exact (congrArg _ (funext fun n => ih _ v w)).trans (bind_code p fun b =>
      lazy K.ν ((k b).serve (host ν ρ K) ((s, μ), v, w.1.1) >>= fun r => ending ν acc K r.1 r.2) w.1.2)
  | ask x k ih =>
    have e' : lazy K.ν ((Common.Prog.ask x k).serve (host ν ρ K) ((s, μ), v, w.1.1) >>= fun r => ending ν acc K r.1 r.2) w.1.2 =
        (lazyT K.ν ((ofCoins (answer ρ (ν.str s) μ x v)).serve K.around w.1.1) w.1.2).bind fun r =>
          lazy K.ν ((k r.1.1.1).serve (host ν ρ K) ((s, μ), r.1.1.2, r.1.2) >>= fun r => ending ν acc K r.1 r.2) r.2 := by
      refine (congrArg (lazy K.ν · w.1.2) (bind_assoc (host ν ρ K x _) _ _)).trans ?_
      rw [lazy_bind, host, lazyT_map, PMF.bind_map]; rfl
    rw [e']
    cases x
    all_goals
      rw [coded, e]
      first
        | rw [← up_baseOn] | rw [← up_startOn] | rw [← up_auditOn] | rw [← up_coinOn] | rw [← up_gateOn] | rw [← up_replyOn]
        | rw [← up_lookOn]
      rw [law_up hh, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
end MoulinUnaided.Engine.Shared.Bridge
