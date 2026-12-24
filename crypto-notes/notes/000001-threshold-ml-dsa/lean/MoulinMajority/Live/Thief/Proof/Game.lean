import MoulinMajority.Live.Thief.Proof.Top
/-! # The thief in the game with reads -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Live.Thief
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β : Type}

theorem serve_plain (p : Prog (Move G) Move.Reply β) (z : GameState G) :
    (p.via fun x => call (R := Act.Reply) (Act.move x)).serve Act.answer z = p.serve Threshold.core z := by
  induction p generalizing z with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b z)
  | ask x k ih => exact congrArg (Prog.bind (Threshold.core x z)) (funext fun r => ih r.1 r.2)
theorem serve_calls (p : X β) (z : GameState G) :
    (p.via fun y => call (R := Act.Reply) (Act.move (.online (.ora y)))).serve Act.answer z = (·, z) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
attribute [local irreducible] sign KeyOnly.stock in
theorem forges_le (D : Driver G) (n R N) : (game (forges R N)).chance (network D n) ≤ (leaky G false).chance (thief D n R N) := by
  rw [leaky, game, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Threshold.lazy_mono fun g => ?_)
  rw [Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [thief, Common.serve_seq, plain, serve_plain, LawfulMonad.bind_assoc, fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun r _ => ?_
  have e : (r.2.2.stored.map fun x => (x.1, x.2.1)).findIdx (·.2 = r.1.1.1) = place r.1.1.1 r.2.2 := by rw [List.findIdx_map]; rfl
  change _ ≤ fixed g (Prog.serve Act.answer (((call (Ora.a r.1.1.1.rho) >>= fun A => sign (G := G) (.keygen r.1.1.1.committee) r.1.1.1.rho A
    (keyFrom R (read R r.1.1.1 r.2.2)) (newMessage r.2.2) N).via fun z => call (R := Act.Reply) (Act.move (.online (.ora z)))) >>= fun σ =>
      pure (σ.elim (Win.key 0 0) (.forged ((r.2.2.stored.map fun x => (x.1, x.2.1)).findIdx (·.2 = r.1.1.1)) (newMessage r.2.2)))) r.2 >>= _) true
  rw [Common.serve_seq, serve_calls, e, forges, ← LawfulMonad.bind_assoc (call _), bind_map_left, LawfulMonad.bind_assoc _ _ (fun r : Win × GameState G => _)]
  generalize (call (Ora.a r.1.1.1.rho) >>= fun A => sign (G := G) (.keygen r.1.1.1.committee) r.1.1.1.rho A (keyFrom R (read R r.1.1.1 r.2.2)) (newMessage r.2.2) N) = p
  rw [fixed_bind, fixed_bind, bind_true, bind_true]
  refine avg_le_avg fun σ _ => ?_
  cases σ with
  | none => exact (show (PMF.pure false : PMF Bool) true = 0 by simp).trans_le zero_le
  | some σ => exact le_rfl
theorem same (all : Bool) (A : Adversary G Win) : (leaky G all).chance (plain A) = (game (KeyOnly.stock all false)).chance A := by
  rw [leaky, game, chance_on, chance_on, Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [plain, serve_plain]
attribute [local irreducible] KeyOnly.stock keyFrom in
theorem finds_eq (D : Driver G) (n R) : (game (finds R)).chance (network D n) = (leaky G true).chance (finder D n R) := by
  rw [leaky, game, chance_on, chance_on, Hop.play, Hop.play, pure_bind, pure_bind]
  dsimp only
  rw [finder, Common.serve_seq, plain, serve_plain, LawfulMonad.bind_assoc]
  refine congrArg (fun f => (lazy Ora.law (_ >>= f) _ true).toReal) (funext fun r => ?_)
  have e : (r.2.2.stored.map fun x => (x.1, x.2.1)).findIdx (·.2 = r.1.1.1) = place r.1.1.1 r.2.2 := by rw [List.findIdx_map]; rfl
  rw [finds, ← e]; rfl
theorem inGame : InGame := fun _ => ⟨fun A => ⟨same false A, same true A⟩, fun D n R => ⟨forges_le D n R, finds_eq D n R⟩⟩
end MoulinMajority.Live.Thief
