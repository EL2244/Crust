import MoulinUnaided.Carries.Statement.Active
import MoulinUnaided.Proof.Active.Plan
/-! # The parts of the proof under an active network -/
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools Stream)
open EngineWire (Limits Read)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α : Type}

variable (Q T L n) in
def watchedC : LogGoal (heardC Q T L n) (Forgery τ) := fun a w => timely (loggedC ((boardC Q T L n).unanswered 4) a w)
def loweredC (B : Apart.Cutter (heardC Q T L n) T.suite (Forgery τ)) : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ) :=
  fun i => Prod.fst <$> (Apart.simulator 2 B ((), fun j => (i.1.2 j).map (·, ∅))).serve (loweringC i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The simulator's adversary reads no stream of the engine and does not ask whether a cut came late. -/
def QuietC (B : Apart.Cutter (heardC Q T L n) T.suite α) : Prop := ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ)
  (fun y : Ora (Z.setup C R) => y matches .inr (.inl (.inr _)) | .inr (.inr _)) false fun _ => false) fun _ => false) 0
/-- The game over the board is below the game on the engine's network, whatever answers the calls. -/
def OnBoardC : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) L n
  (B : Apart.Cutter (heardC Q T L n) T.suite (Forgery τ)) (E : Env (Ora (Z.setup C R)) (Ora.Ans _)), QuietC B →
  (boardC Q T L n).adv E C (watchedC Q T L n).onBoard (Apart.simulator 2 B) ≤
    E.Pr (timely ((EngineWire.Named.gameC T.wider (rules n) L (after Q Z C R) (loweredC B)).via widen))
def AskingC : Prop := AlwaysC fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ party F₀ _ A _ s m w p _ => QuietC (aloneC party F₀ A) ∧
  Apart.Budget (aloneC party F₀ A) s (2 ^ 180) 2 ∧ EngineWire.Apart.Asks (lowerC party F₀ A) m (w + p)
end MoulinUnaided.Active
