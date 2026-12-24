import Moulin.Proof.Signer.U.GLinkBase
import MoulinUnaided.Proof.Box.TopJoin
open Common.Hop Moulin.Proof.Box Moulin.Proof.OneKey MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp
open Classical Shared.Games Common MoulinUnaided.Box Shared.Gauss
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

theorem val_through {Q α σ τ : Type} {R : Q → Type} {b : (x : Q) → τ → PMF (R x × τ)} {b₀ : (x : Q) → σ → PMF (R x × σ)}
    (π : τ → σ) (step : ∀ x t, (b x t).map (fun r => (r.1, π r.2)) = b₀ x (π t)) (fin : α → σ → ℝ≥0∞) (p : Prog Q R α) (t : τ) :
    val b (fun a t => fin a (π t)) p t = val b₀ fin p (π t) := by
  induction p generalizing t with
  | ret a => rw [val_ret, val_ret]
  | draw q k ih => rw [val_draw, val_draw]; exact congrArg _ (funext fun c => ih c t)
  | ask x k ih => rw [val_ask, val_ask, ← step, avg_map]; exact congrArg _ (funext fun r => ih r.1 r.2)
theorem sim_run (A : Attacker G Plea) :
    (sim G).run A () = (fun r => lastU r.1 r.2) <$> (A ()).serve Sim.answer .init := by
  have : (sim G).run A () = aside (sim G).ν (MoulinUnaided.Box.below ((fun r => lastU r.1 r.2) <$> (A ()).serve Sim.answer .init)) := by
    rw [MoulinUnaided.Box.below, Hop.via_map, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_below _ _ _)).trans ?_
  rw [Functor.map_map]
  exact id_map _
theorem play_sim (A : Attacker G Plea) :
    play (pure ((), [], fun _ => [])) (boxL G) (fun o s => Firm.verdict o s.1 s.2) ((sim G).run A) =
      play (pure ((), Sim.init, [], fun _ => [])) (Law.nest Sim.answer (boxL G))
        (fun o s => Firm.verdict (lastU o s.1) s.2.1 s.2.2) A := by
  simp only [play, pure_bind, sim_run, Law.serve_serve, map_eq_pure_bind, serve_bind, LawfulMonad.bind_assoc]
  rfl
theorem nest_simU (O : Table) (x : MoulinUnaided.Box.Call G) (t : Trio G) :
    (fixed O (bothSimU x t)).map (fun r => (r.1, r.2.1.1, r.2.1.2, r.2.2.2)) =
      fixed O (Law.nest Sim.answer (boxL G) x (t.1.1, t.1.2, t.2.2)) := by
  rw [← MoulinUnaided.Box.fixed_map, bothSimU, lifted, Functor.map_map]
  rfl
def spread (O : Table) (t : Trio G) : PMF (State G × Book) := (unif (Noises G)).map fun n => (t.1.plus O n, t.2.1)
theorem couples_lift (marg : Marginal) (pl : Plain) (O : Table) (t : Trio G) (x : MoulinUnaided.Box.Call G) (c : Couples O t.1 x)
    (F : x.Reply × State G × Book → ℝ≥0∞) (hF : ∀ r, F r ≤ 1) :
    avg (spread O t) (fun s => avg (fixed O (noting MoulinUnaided.Box.answer adds x s)) F) ≤
      avg (fixed O (bothU x t)) (fun r => avg (spread O r.2) fun s => F (r.1, s)) + t.1.1.s.lawCost x * unit := by
  have := c (fun r => F (r.1, r.2, adds x r.1 t.1.1.s t.1.1.s t.2.1)) fun _ => hF _
  rw [← (marg G O t x).1, avg_map] at this
  refine le_trans (le_of_eq ?_) (this.trans (add_le_add_left (le_of_eq ?_) _))
  · rw [spread, avg_map]
    refine congrArg _ (funext fun n => ?_)
    simp only [Function.comp_def, noting, MoulinUnaided.Box.fixed_map, avg_map]
    refine congrArg _ (funext fun r => ?_)
    rw [adds_post x r.1 _ r.2 (t.1.plus O n), pl]
  · refine mean_congr _ fun r hr => ?_
    simp only [Function.comp_def, spread, avg_map]
    rw [lifted_book O t _ r hr]
section
variable (O : Table) (Inv : (G : Setup) → Table → Trio G → Prop)
abbrev HU (x : MoulinUnaided.Box.Call G) (s : State G × Book) : PMF (x.Reply × State G × Book) := fixed O (noting MoulinUnaided.Box.answer adds x s)
abbrev BU (x : MoulinUnaided.Box.Call G) (t : Trio G) : PMF (x.Reply × Trio G) := fixed O (bothU x t)
abbrev BS (x : MoulinUnaided.Box.Call G) (t : Trio G) : PMF (x.Reply × Trio G) := fixed O (bothSimU x t)
abbrev InvU (t : Trio G) : Prop := t.1.Facts O ∧ Inv G O t
abbrev finU (o : Plea) (s : State G × Book) : ℝ≥0∞ := fixed O (verdict false o s.1 s.2) true
abbrev finB (o : Plea) (t : Trio G) : ℝ≥0∞ := fixed O (Firm.verdict (lastU o t.1.1) t.1.2 t.2.2) true
theorem keeps_lift (marg : Marginal) (x : MoulinUnaided.Box.Call G) (t : Trio G) (k : Keeps O t.1 x)
    (keep : ∀ r ∈ (BU O x t).support, Inv G O r.2) :
    avg (BU O x t) (fun r => @ite _ (InvU O Inv r.2) (Classical.propDecidable _) 0 1) ≤ t.1.1.s.checkCost x * unit := by
  rw [Keeps, ← (marg G O t x).1, avg_map] at k
  refine le_trans (le_of_eq (mean_congr _ fun r hr => ?_)) k
  simp only [Function.comp_def, InvU, keep r hr, and_true]
theorem pays_lift (marg : Marginal) (pays : Pays) (ok : G.Ok) (x : MoulinUnaided.Box.Call G) (t : Trio G) (f : t.1.Facts O) :
    ∀ r ∈ (BU O x t).support, r.2.1.1.s.budget + t.1.1.s.lawCost x + t.1.1.s.checkCost x ≤ t.1.1.s.budget := by
  intro r hr
  have m : (r.1, r.2.1) ∈ (fixed O (both x t.1)).support := by
    rw [← (marg G O t x).1, PMF.support_map]; exact ⟨r, hr, rfl⟩
  have p := pays G O t.1 ok f x (r.1, r.2.1) m
  exact p
theorem stays_lift (marg : Marginal) (stays : StaysFound) (x : MoulinUnaided.Box.Call G) (t : Trio G) (d : t.1.Found) :
    ∀ r ∈ (BS O x t).support, r.2.1.Found := by
  intro r hr
  have m : (r.1, r.2.1) ∈ (fixed O (bothSim x t.1)).support := by
    rw [← (marg G O t x).2, PMF.support_map]; exact ⟨r, hr, rfl⟩
  exact stays G O t.1 x d _ m
theorem last_lift (ends : ∀ (G : Setup) O (t : Trio G) o n, G.Ok → t.1.Facts O → Inv G O t →
      fixed O (verdict false o (t.1.plus O n) t.2.1) true ≤ fixed O (Firm.verdict (lastU o t.1.1) t.1.2 t.2.2) true)
    (ok : G.Ok) (o : Plea) (t : Trio G) (f : InvU O Inv t) : avg (spread O t) (finU O o) ≤ finB O o t := by
  rw [spread, avg_map]
  exact mean_le _ fun n _ => ends G O t o n ok f.1 f.2
theorem same_lift (same : UntilU) (ok : G.Ok) (x : MoulinUnaided.Box.Call G) (t : Trio G) (f : t.1.Facts O) :
    t.1.Found ∨ BU O x t = BS O x t :=
  (same G O t.1 x ok f).imp_right fun e => by simp only [BU, BS, bothU, bothSimU, e]
theorem link_lift (plain : CouplesPlain) (make : CouplesMake) (batch : CouplesBatch) (hand : CouplesHand)
    (net : CouplesNet) (wave : CouplesWave) (gate : KeepsGate) (knet : KeepsNet) (kwave : KeepsWave)
    (stays : StaysFound) (pays : Pays) (marg : Marginal) (pl : Plain) (same : UntilU)
    (start : ∀ G O, Inv G O Trio.init)
    (keep : ∀ (G : Setup) O (t : Trio G) x, G.Ok → t.1.Facts O → Inv G O t → ∀ r ∈ (fixed O (bothU x t)).support, Inv G O r.2)
    (ends : ∀ (G : Setup) O (t : Trio G) o n, G.Ok → t.1.Facts O → Inv G O t →
      fixed O (verdict false o (t.1.plus O n) t.2.1) true ≤ fixed O (Firm.verdict (lastU o t.1.1) t.1.2 t.2.2) true)
    (found : FoundWins) (ok : G.Ok) (p : Prog (MoulinUnaided.Box.Call G) MoulinUnaided.Box.Call.Reply Plea) :
    avg (spread O (Trio.init : Trio G)) (val (HU O) (finU O) p) ≤
      val (BS O) (finB O) p Trio.init + (Trio.init : Trio G).1.1.s.budget * unit :=
  link (h := HU O) (b := BU O) (b' := BS O) (κ := spread O) (Inv := InvU O Inv) (Done := fun t => t.1.Found)
    (bud := fun t => t.1.1.s.budget) (c := fun x t => t.1.1.s.lawCost x) (c' := fun x t => t.1.1.s.checkCost x) (u := unit)
    (fin := finU O) (fin' := finB O) (fun _ _ => PMF.coe_le_one ..) (last_lift O Inv ends ok)
    (fun x t F f hF => couples_lift marg pl O t x (couples_all plain make batch hand net wave G O t.1 ok f.1 x) F hF)
    (fun x t f => keeps_lift O Inv marg x t (keeps_all gate knet kwave G O t.1 ok f.1 x) (keep G O t x ok f.1 f.2))
    (fun x t f => pays_lift O marg pays ok x t f.1) (fun x t f => same_lift O same ok x t f.1)
    (one_le_val (fun x t d => stays_lift O marg stays x t d) fun o t d => (found G O t o d).ge) p .init
    ⟨gate.1 G O, start G O⟩
end

theorem joined : Joined := by
  intro plain make batch hand net wave gate knet kwave stays pays marg pl same ⟨Inv, start, keep, ends⟩ found G A ok
  have fix (O : Table) : fixed O (play (pure ((), (State.init, ([] : Book)))) (noting MoulinUnaided.Box.answer adds)
        (fun o s => verdict false o s.1 s.2) A) true ≤
      1 * fixed O (play (pure ((), Sim.init, [], fun _ => [])) (Law.nest Sim.answer (boxL G))
        (fun o s => Firm.verdict (lastU o s.1) s.2.1 s.2.2) A) true +
        fixed O (pure false : Box.X Bool) true + (State.init : State G).budget * unit := by
    have := link_lift O Inv plain make batch hand net wave gate knet kwave stays pays marg pl same start keep ends found ok (A ())
    have e : spread O (Trio.init : Trio G) = (unif (Noises G)).map fun _ => (State.init, []) :=
      congrArg (PMF.map · _) (funext fun n => congrArg (·, []) (plus_init O n))
    rw [e, avg_map, Function.comp_def, avg_const] at this
    have v := val_through (b := BS O) (b₀ := fun x s => fixed O (Law.nest Sim.answer (boxL G) x s))
      (fun t : Trio G => (t.1.1, t.1.2, t.2.2)) (nest_simU O)
      (fun o s => fixed O (Firm.verdict (lastU o s.1) s.2.1 s.2.2) true) (A ()) .init
    rw [fixed_play, fixed_play, MoulinUnaided.Box.fixed_pure, MoulinUnaided.Box.fixed_pure, avg_pure, avg_pure, one_mul]
    exact (this.trans_eq (congrArg (· + _) v)).trans (add_le_add_left le_self_add _)
  have := (@fixes _ _ _ _ _ _ _ Box.Ora.law (pure ((), (State.init, ([] : Book)))) (noting MoulinUnaided.Box.answer adds)
    (fun o s => verdict false o s.1 s.2) A).2.2 _ _ _ 1 _ ENNReal.one_ne_top
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) unit_ne_top) fix
  rw [game, Firm.firm, chance_on, chance_on]
  erw [play_sim]
  rw [← budget_init]
  simpa [lazy_pure] using this
end Moulin.Proof.FirmUp
