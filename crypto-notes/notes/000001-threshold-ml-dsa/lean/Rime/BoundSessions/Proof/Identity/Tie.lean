import Rime.BoundSessions.Proof.Identity.Base
import Rime.Proof.Identity.Tie
open Common.Hop Rime.Keygen
namespace Rime.BoundSessions.Identity
export Rime.Identity (bind_unif euf_at forgingAt hedged serve_serve serve_state via_self)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (HonestParty begin serve_via slot)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Keygen.Shell
export Rime.Keygen.Shell (Asked Sg Wins serve_then)
end Rime.BoundSessions.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Keygen Rime.BoundSessions.Keygen.Shell Rime.Tool
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β σ τ : Type}

theorem lift_track (ρ : Route T) (x : HonestParty G → Key) (p : Full T α) (l : Asked G) :
    (p.via (lift ρ)).serve (track x) l = (p.serve (track x) l).via ρ := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask c k ih =>
    rcases c with c | z
    · show (call (Sum.inl c) >>= fun r => (k r).via (lift ρ)).serve (track x) l = _
      rw [serve_then]; exact ih _ _
    · show (BoundSessions.Keygen.Shell.low (ρ z) >>= fun r => (k r).via (lift ρ)).serve (track x) l = (Prog.ask z fun v => ((k v).serve (track x) l)).via ρ
      rw [serve_then, low_track, bind_map_left]
      exact congrArg _ (funext fun v => ih v l)
theorem routed_call : routed (T := T) (fun _ => call) = toEuf T := by
  have (c : Sg G ⊕ Ora T ⊕ BoundSessions.Keygen.Cell G) : lift (T := T) call c = call c := by rcases c with c | z <;> rfl
  have e : (fun x s => (BoundSessions.Keygen.Shell.serve x s).via (lift (if x.isOra then call else call))) = BoundSessions.Keygen.Shell.serve (T := T) := by
    funext x s; rw [ite_self, funext this, via_self]
  exact congrArg (fun h => ({ toEuf T with host := h } : BoundSessions.Keygen.ToEuf T)) e

def answers (τ : ℕ → Route T) (c : Call T) (s : Now T) : Full T (c.Reply × Now T) :=
  (BoundSessions.Keygen.Shell.serve c s).via (lift (if c.isOra then call else τ (slot s.1 c)))
theorem read_routed (τ : ℕ → Route T) (x : HonestParty G → Key) (c : Call T) (t : Now T × Asked G) : read call τ c (t.1, x, t.2) =
    (fun r : c.Reply × Now T × Asked G => (r.1, r.2.1, x, r.2.2)) <$> (fun r : (c.Reply × Now T) × Asked G => (r.1.1, r.1.2, r.2)) <$>
      (answers τ c t.1).serve (track x) t.2 := by
  rw [answers, lift_track, Functor.map_map]; exact Hop.via_map ..
theorem at_keys (τ : ℕ → Route T) (i : HonestParty G) (x : HonestParty G → Key) (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) :
    ((p.via hedge).serve (answers τ) s >>= fun r => BoundSessions.Keygen.Shell.low (BoundSessions.Keygen.Shell.found r.1 r.2)).serve (track x) [] >>=
      (fun r => pure (@decide (∃ a ∈ r.1, a.1 = i ∧ Wins x a r.2) (propDecidable _))) =
    p.serve (host call τ) (s, x, []) >>= fun r => closing call i r.1 r.2 := by
  have e : p.serve (host call τ) (s, x, []) = (p.via hedge).serve (read call τ) (s, x, []) := (Rime.Keygen.serve_via ..).symm
  rw [e, serve_state (fun t : Now T × Asked G => ((t.1, x, t.2) : St T)) _ _ (read_routed τ x) _ (s, []), serve_then,
    serve_serve, bind_map_left, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  rw [low_track, bind_map_left, closing, via_self]
  exact congrArg (_ >>= ·) (funext fun _ => congrArg pure (decide_eq_decide.2 Iff.rfl))
theorem forging_routed (τ : ℕ → Route T) (i : HonestParty G) (A : Attacker T) (hA : Hedged A) :
    (forgingAt G.W.identity i).chance ((routed τ).run A) = (game τ i).chance A := by
  refine (chance_on ..).trans (Eq.trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_) (chance_game ..).symm)
  refine bind_unif (α := HonestParty G → Key) _ _ _ _ fun x => ?_
  let y := BoundSessions.Keygen.Shell.begin (T := T) fun j => (G.W.identity.gen (x j)).1
  refine (lazy_forging x ((A y.1).serve (answers τ) y.2 >>= fun r => BoundSessions.Keygen.Shell.low (BoundSessions.Keygen.Shell.found r.1 r.2))
    (fun r => @decide (∃ a ∈ r.1, a.1 = i ∧ Wins r.2.1 a r.2.2) (propDecidable _)) (fun _ => none) []).trans ?_
  exact (Alike.lazy_eq (Alike.bind_left (Alike.serve_left (Alike.bind_left (Alike.serve_left (hA y.1) _ _) _) _ _) _) _ _).trans
    (congrArg (lazy (BoundSessions.Keygen.Shell.law T) · _) (at_keys τ i x (A y.1) y.2))
theorem ties : Ties := fun _ T i A hA =>
  ⟨by rw [← routed_call, euf_at, forging_routed _ i A hA], by rw [toFresh, euf_at, forging_routed _ i A hA]⟩

theorem lift_trackR (ρ : Route T) (x : HonestParty G → Key) (p : Full T α) (l : Asked G) :
    (p.via (liftR ρ)).serve (track x) l = (p.serve (trackR x) l).via ρ := by
  induction p generalizing l with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b l)
  | ask c k ih =>
    rcases c with c | z
    · exact congrArg (Prog.draw _) (funext fun r => ih _ _)
    · show (BoundSessions.Keygen.Shell.low (ρ z) >>= fun r => (k r).via (liftR ρ)).serve (track x) l = (Prog.ask z fun v => ((k v).serve (trackR x) l)).via ρ
      rw [serve_then, low_track, bind_map_left]
      exact congrArg _ (funext fun v => ih v l)
def answersR (τ : ℕ → Route T) (c : Call T) (s : Now T) : Full T (c.Reply × Now T) :=
  (BoundSessions.Keygen.Shell.serve c s).via (liftR (if c.isOra then call else τ (slot s.1 c)))
theorem read_routedR (τ : ℕ → Route T) (x : HonestParty G → Key) (c : Call T) (t : Now T × Asked G) : readR call τ c (t.1, x, t.2) =
    (fun r : c.Reply × Now T × Asked G => (r.1, r.2.1, x, r.2.2)) <$> (fun r : (c.Reply × Now T) × Asked G => (r.1.1, r.1.2, r.2)) <$>
      (answersR τ c t.1).serve (track x) t.2 := by
  rw [answersR, lift_trackR, Functor.map_map]; exact Hop.via_map ..
theorem at_keysR (τ : ℕ → Route T) (i : HonestParty G) (x : HonestParty G → Key) (p : Prog (Call T) Call.Reply (Forgery G)) (s : Now T) :
    ((p.via hedge).serve (answersR τ) s >>= fun r => BoundSessions.Keygen.Shell.low (BoundSessions.Keygen.Shell.found r.1 r.2)).serve (track x) [] >>=
      (fun r => pure (@decide (∃ a ∈ r.1, a.1 = i ∧ Wins x a r.2) (propDecidable _))) =
    p.serve (hostR call τ) (s, x, []) >>= fun r => closing call i r.1 r.2 := by
  have e : p.serve (hostR call τ) (s, x, []) = (p.via hedge).serve (readR call τ) (s, x, []) := (Rime.Keygen.serve_via ..).symm
  rw [e, serve_state (fun t : Now T × Asked G => ((t.1, x, t.2) : St T)) _ _ (read_routedR τ x) _ (s, []), serve_then,
    serve_serve, bind_map_left, bind_map_left, LawfulMonad.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  rw [low_track, bind_map_left, closing, via_self]
  exact congrArg (_ >>= ·) (funext fun _ => congrArg pure (decide_eq_decide.2 Iff.rfl))
theorem forging_redraw (i : HonestParty G) (A : Attacker T) (hA : Hedged A) :
    (forgingAt G.W.identity i).chance ((toRedraw T).run A) = (gameR fresh i).chance A := by
  refine (chance_on ..).trans (Eq.trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_) (chance_on ..).symm)
  refine bind_unif (α := HonestParty G → Key) _ _ _ _ fun x => ?_
  let y := BoundSessions.Keygen.Shell.begin (T := T) fun j => (G.W.identity.gen (x j)).1
  refine (lazy_forging x ((A y.1).serve (answersR fresh) y.2 >>= fun r => BoundSessions.Keygen.Shell.low (BoundSessions.Keygen.Shell.found r.1 r.2))
    (fun r => @decide (∃ a ∈ r.1, a.1 = i ∧ Wins r.2.1 a r.2.2) (propDecidable _)) (fun _ => none) []).trans ?_
  exact (Alike.lazy_eq (Alike.bind_left (Alike.serve_left (Alike.bind_left (Alike.serve_left (hA y.1) _ _) _) _ _) _) _ _).trans
    (congrArg (lazy (BoundSessions.Keygen.Shell.law T) · _) (at_keysR fresh i x (A y.1) y.2))
theorem tiesR : TiesR := fun _ T i A hA => by rw [euf_at, forging_redraw i A hA]
end Rime.BoundSessions.Identity
