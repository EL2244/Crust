import MoulinUnaided.Carries.Proof.Active.Plan
import MoulinUnaided.Proof.Active.Split
/-! # One table by side and input is two tables, for the engine's rounds and the later rounds -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined Suite
open OneKey (Tools Stream keyFor seat seat_card)
open EngineWire (Limits Read)
open EngineWire.Apart (Sides Cut marking)
open IdealSigner (Oracle)
open Crossed (Side)
open KeyChain (lookup_half keeps_inr setAt_apply)
open Exchanges (setAt setAt_self setAt_ne)

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ}

theorem right_eqC (B : Beside (heardC Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ)) :
    Prod.fst <$> (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (boardC Q T L n) C (watchedC Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())).serve early' (.init, fun _ => none) =
    ((readGame (boardC Q T L n) C (loggedC ((boardC Q T L n).unanswered 4)) B).serve right (⊥, fun _ => none, .init, fun _ => none)).bind
      fun r => .ret (r.1 ∧ ¬ r.2.2.2.1.late) := by
  unfold aside Channels.Apart.game
  rw [serve_map, serve_map, serve_map, lower_eq _ (⊥, fun _ => none, .init, fun _ => none),
    show watchedC Q T L n = fun a w => loggedC ((boardC Q T L n).unanswered 4) a w >>= _ from rfl, read_then (τ := τ), ← read_serve (τ := τ), serve_seq, serve_map,
    serve_serve_pair]
  generalize readGame (boardC Q T L n) C (loggedC ((boardC Q T L n).unanswered 4)) B = N
  simp only [Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← serve_abs (fun u : Right T => ((), u)) (h := right) (fun _ _ => by rw [right, Functor.map_map]) N (⊥, fun _ => none, .init, fun _ => none), bind_map_left]
  rfl

/-! ## The two tables -/
theorem split_leC (B : Beside (heardC Q T L n) T.suite (fun _ : Side (plan T) => Unit) (Forgery τ))
    (hB : (readGame (boardC Q T L n) C (loggedC ((boardC Q T L n).unanswered 4)) B).Calls stray 0) :
    (Env.random Oracle.law).Pr (aside (fun _ => unif Stream) (Crossed.apart
      ((readGame (boardC Q T L n) C (loggedC ((boardC Q T L n).unanswered 4)) B).via sides))) ≤
    (env _).Pr (aside (fun _ => unif T.suite.Stream) (Channels.Apart.game (boardC Q T L n) C (watchedC Q T L n)
      fun x => Prod.fst <$> (B x).serve (within (τ := τ) doubled) ())) := by
  rw [env_pr, left_eq, right_eqC]
  generalize readGame (boardC Q T L n) C (loggedC ((boardC Q T L n).unanswered 4)) B = N at hB ⊢
  exact Prog.Le.pr _ (half_serve (Rel := Tied) step _ hB ⟨fun _ _ => by simp, fun _ _ => by simp [Sides.init], fun _ _ => False.elim, id, fun _ _ => rfl, fun _ _ => rfl⟩
    _ _ fun r r' e => .ret fun w => ⟨e.1 ▸ w.1, fun l => w.2 (e.2.late l)⟩)
end MoulinUnaided.Active
