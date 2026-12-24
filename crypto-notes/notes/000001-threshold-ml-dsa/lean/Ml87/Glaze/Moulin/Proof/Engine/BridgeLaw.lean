import Shared.Games.Base.Mean
import Ml87.Glaze.Moulin.Engine.Reductions
import Ml87.Glaze.Moulin.Proof.Engine.BaseSampler
import Ml87.Glaze.Moulin.Proof.Engine.BridgeUp
-- A copy of `Moulin.Proof.Engine.BridgeLaw`, cut to what is used here, with no constant changed.
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Bridge
open Classical Finset
open scoped ENNReal
open _root_.Common (ofCoins Tab lazy lazyT lazyT_bind lazyT_map lazy_bind lazy_map)
variable {G : Setup} {F : Face G} {α β γ ι : Type}

def code (p : PMF β) : β → ℕ := (Set.countable_iff_exists_injOn.1 p.support_countable).choose
def decode (p : PMF β) (n : ℕ) : β := have : Nonempty β := ⟨p.support_nonempty.some⟩; Function.invFunOn (code p) p.support n
theorem bind_code (p : PMF β) (f : β → PMF γ) : (p.map (code p)).bind (fun n => f (decode p n)) = p.bind f := by
  rw [PMF.bind_map]
  refine Base.bind_congr_support fun b hb => congrArg f ?_
  have : Nonempty β := ⟨b⟩
  exact Set.InjOn.leftInvOn_invFunOn (Set.countable_iff_exists_injOn.1 p.support_countable).choose_spec hb
theorem lawM_ofLaw (H : Bytes → Out) (p : PMF β) : distM H (ofLaw p) = p :=
  (bind_code p .pure).trans (PMF.bind_pure p)

def coded : Common.Prog (Move F) Move.Reply α → Coin.Prog (Move (more F α)) Move.Reply Unit
  | .ret a => .ask (.base (.inr (.inr a))) fun _ => .ret ()
  | .draw p k => .ask (.base (.inr (.inl (p.map (code p))))) fun n => coded (k (decode p (n.getD 0)))
  | .ask (.base x) k => .ask (.base (.inl x)) fun r => coded (k r)
  | .ask (.start j t) k => .ask (.start j t) fun r => coded (k r)
  | .ask (.audit c) k => .ask (.audit c) fun r => coded (k r)
  | .ask (.coin e d) k => .ask (.coin e d) fun r => coded (k r)
  | .ask (.pass c v) k => .ask (.pass c v) fun r => coded (k r)
  | .ask (.reply c r h o) k => .ask (.reply c r h o) fun r => coded (k r)
  | .ask .look k => .ask .look fun r => coded (k r)
variable (K : After F α)
abbrev St := (K.σ × Tab K.V) × Bool
abbrev lifted : Upper (more F α) where
  σ := St K
  init := (fun r => (r.1, r.2, false)) <$> K.upper.init
  answer
    | .inl x, w => (fun r => (r.1, r.2, w.2)) <$> K.upper.answer x w.1
    | .inr (.inl μ), w => (·, w) <$> Coin.call (Ask.pick μ)
    | .inr (.inr a), w => (fun b => ((), w.1, b)) <$> ofLaw (lazy K.ν (K.last a w.1.1) w.1.2)
  enter v e w := (fun r => (r.1, r.2, w.2)) <$> K.upper.enter v e w.1
def keep (b : Bool) (r : (β × K.σ) × Tab K.V) : β × St K := (r.1.1, (r.1.2, r.2), b)
structure Hosts (h : (x : Top (more F α)) → St K → M (x.Reply (more F α) × St K)) : Prop where
  base : ∀ x w, distM 0 (h (.base (.inl x)) w) = (lazyT K.ν (K.answer x w.1.1) w.1.2).map (keep K w.2)
  draw : ∀ e l w, distM 0 (h (.draw e l) w) = (l.pmf e).map (·, w)
  enter : ∀ v e w, distM 0 (h (.enter v e) w) = (lazyT K.ν (K.enter v e w.1.1) w.1.2).map (keep K w.2)
  pick : ∀ μ w, distM 0 (h (.base (.inr (.inl μ))) w) = μ.map (·, w)
  last : ∀ a w, distM 0 (h (.base (.inr (.inr a))) w) = (lazy K.ν (K.last a w.1.1) w.1.2).map fun b => ((), w.1, b)
theorem lawM_step (p : Common.Prog K.Z K.V (β × K.σ)) (T b) :
    distM 0 ((fun r => (r.1, r.2, b)) <$> K.step p T) = (lazyT K.ν p T).map (keep K b) := by
  rw [lawM_map, After.step, lawM_ofLaw, PMF.map_comp]; rfl
theorem lawM_draw (e : Bool) (l : Dist) : distM 0 (if e then Coin.call (Ask.gauss l.aim.1 l.aim.2) else l.built) = l.pmf e := by
  cases e
  · exact (lawM_eq _ _).trans (lawOf_built _ l)
  · exact PMF.bind_pure _
theorem hosts_around : Hosts K (around (lifted K)) where
  base _ _ := lawM_step K _ _ _
  draw e l _ := (lawM_map _ _ _).trans (congrArg _ (lawM_draw e l))
  enter _ _ _ := lawM_step K _ _ _
  pick μ _ := (lawM_map _ _ _).trans (congrArg _ (PMF.bind_pure μ))
  last _ _ := (lawM_map _ _ _).trans (congrArg _ (lawM_ofLaw _ _))
abbrev closed : After F α := { K with enter := fun _ _ w => pure (none, w) }
theorem hosts_shut : Hosts (closed K) (shut (lifted K)) where
  base x w := (hosts_around K).base x w
  draw e l w := (hosts_around K).draw e l w
  enter _ _ w := (PMF.pure_map (keep (closed K) w.2) ((none, w.1.1), w.1.2)).symm
  pick μ w := (hosts_around K).pick μ w
  last a w := (hosts_around K).last a w
variable {K} {h} (hh : Hosts K h)
include hh
theorem law_up (p : Mid F β) (w : St K) : distM 0 ((up p).serve h w) =
    (lazyT K.ν ((ofCoins p).serve K.around w.1.1) w.1.2).map (keep K w.2) := by
  induction p generalizing w with
  | ret b => exact (PMF.pure_map (keep K w.2) ((b, w.1.1), w.1.2)).symm
  | coin n k ih => exact (congrArg (PMF.bind _) (funext fun i => ih i w)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih =>
    have e (x') (k' : x'.Reply (more F α) → Mid (more F α) β) : distM 0 ((Coin.Prog.ask x' k').serve h w) =
      (distM 0 (h x' w)).bind fun r => distM 0 ((k' r.1).serve h r.2) := lawM_bind _ _ _
    have e' : lazyT K.ν ((ofCoins (.ask x k)).serve K.around w.1.1) w.1.2 = (lazyT K.ν (K.around x w.1.1) w.1.2).bind
      fun r => lazyT K.ν ((ofCoins (k r.1.1)).serve K.around r.1.2) r.2 := lazyT_bind _ _ _
    rw [e', PMF.map_bind]
    cases x with
    | base y => rw [up, e, hh.base, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ _)
    | enter v n => rw [up, e, hh.enter, PMF.bind_map]; exact congrArg _ (funext fun r => ih _ _)
    | draw x l =>
      rw [up, e, hh.draw, PMF.bind_map]
      have d : lazyT K.ν (K.around (.draw x l) w.1.1) w.1.2 = (l.pmf x).map fun z => ((z, w.1.1), w.1.2) := rfl
      rw [d, PMF.bind_map]
      exact congrArg _ (funext fun r => ih _ w)
variable (ρ : Rules G) (s : Crs G) (μ : Mode F) (acc : World G → Prop)
def host (K : After F α) (x : Move F) (t : (Crs G × Mode F) × World G × K.σ) :
    Common.Prog K.Z K.V (x.Reply × (Crs G × Mode F) × World G × K.σ) :=
  (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$> (ofCoins (answer ρ t.1.1 t.1.2 x t.2.1)).serve K.around t.2.2
def ending (K : After F α) (a : α) (t : (Crs G × Mode F) × World G × K.σ) : Common.Prog K.Z K.V Bool :=
  (· && decide (acc t.2.1)) <$> K.last a t.2.2
theorem law_coded (A : Common.Prog (Move F) Move.Reply α) (v : World G) (w : St K) :
    (distM 0 (((coded A).serve (answer ρ s (upMode μ)) v).serve h w)).map (fun r => r.2.2 && decide (acc r.1.2)) =
      lazy K.ν (A.serve (host ρ K) ((s, μ), v, w.1.1) >>= fun r => ending acc K r.1 r.2) w.1.2 := by
  have e (x' : Move (more F α)) (k' : x'.Reply → Coin.Prog (Move (more F α)) Move.Reply Unit) (v w) :
      distM 0 (((Coin.Prog.ask x' k').serve (answer ρ s (upMode μ)) v).serve h w) =
      (distM 0 ((answer ρ s (upMode μ) x' v).serve h w)).bind fun r =>
        distM 0 (((k' r.1.1).serve (answer ρ s (upMode μ)) r.1.2).serve h r.2) :=
    (congrArg (distM 0) (serve_bind h _ _ w)).trans (lawM_bind _ _ _)
  have aux (y) (v w) : distM 0 ((answer ρ s (upMode μ) (.base (.inr y)) v).serve h w) =
      (distM 0 (h (.base (.inr y)) w)).map fun r => ((some r.1, v), r.2) := by
    rw [answer, if_pos (show (more F α).outer (.inr y) from trivial), serve_map, lawM_map]
    exact congrArg _ (congrArg _ (bind_pure (h (.base (.inr y)) w)))
  induction A generalizing v w with
  | ret a =>
    rw [coded, e, aux, hh.last, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine Eq.trans (congrArg _ (funext fun b => PMF.pure_map _ _)) ?_
    exact (lazy_map _ _ _).symm
  | draw p k ih =>
    rw [coded, e, aux, hh.pick, PMF.map_comp, PMF.bind_map, PMF.map_bind]
    exact (congrArg _ (funext fun n => ih _ v w)).trans (bind_code p fun b =>
      lazy K.ν ((k b).serve (host ρ K) ((s, μ), v, w.1.1) >>= fun r => ending acc K r.1 r.2) w.1.2)
  | ask x k ih =>
    have e' : lazy K.ν ((Common.Prog.ask x k).serve (host ρ K) ((s, μ), v, w.1.1) >>= fun r => ending acc K r.1 r.2) w.1.2 =
        (lazyT K.ν ((ofCoins (answer ρ s μ x v)).serve K.around w.1.1) w.1.2).bind fun r =>
          lazy K.ν ((k r.1.1.1).serve (host ρ K) ((s, μ), r.1.1.2, r.1.2) >>= fun r => ending acc K r.1 r.2) r.2 := by
      refine (congrArg (lazy K.ν · w.1.2) (bind_assoc (host ρ K x _) _ _)).trans ?_
      rw [lazy_bind, host, lazyT_map, PMF.bind_map]; rfl
    rw [e']
    cases x
    all_goals
      rw [coded, e]
      first | rw [← up_base] | rw [← up_start] | rw [← up_audit] | rw [← up_coin] | rw [← up_gate] | rw [← up_reply] | rw [← up_look]
      rw [law_up hh, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih _ _ _)
end Moulin.Engine.Bridge
