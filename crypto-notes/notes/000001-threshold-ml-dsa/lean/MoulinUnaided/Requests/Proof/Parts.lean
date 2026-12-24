import MoulinUnaided.Requests.Statement
import MoulinUnaided.Active.Main
/-! # The parts of the proof under an active network -/
noncomputable section
namespace MoulinUnaided.Requests
open MoulinUnaided.Lists (τ' rounds' State lists model' protocol' unlist)
open Active hiding Ora inner
open Active (Ora)
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open EngineWire (Limits Read)
open IdealSigner (Oracle)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α : Type}

variable (Q T L n) in
def watched : LogGoal (heard Q T L n) (Forgery τ') := fun a w => timely (logged ((board Q T L n).bearing.unanswered 4) a w)
def lowered (B : Apart.Cutter (heard Q T L n) T.suite (Forgery τ')) : EngineWire.Apart.Cutter (rest Q Z C R).face T.engine (Forgery τ') :=
  fun i => Prod.fst <$> (Apart.simulator 2 B ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
/-- The simulator's adversary reads no stream of the engine and does not ask whether a cut came late. -/
def Quiet (B : Apart.Cutter (heard Q T L n) T.suite α) : Prop := ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ')
  (fun y : Ora (Z.setup C R) => y matches .inr (.inl (.inr _)) | .inr (.inr _)) false fun _ => false) fun _ => false) 0
/-- The game over the board is below the game on the engine's network, whatever answers the calls. -/
def OnBoard : Prop := ∀ (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) L n
  (B : Apart.Cutter (heard Q T L n) T.suite (Forgery τ')) (E : Env (Ora (Z.setup C R)) (Active.Ora.Ans _)), Quiet B →
  (board Q T L n).adv E C (watched Q T L n).onBoard (Apart.simulator 2 B) ≤
    E.Pr (timely ((EngineWire.Named.game T.wider (rules n) L (after Q Z C R) (lowered B)).via Active.widen))
def Asking : Prop := Always fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ party F₀ _ A _ s m w p _ => Quiet (alone party F₀ A) ∧
  Apart.Budget (alone party F₀ A) s (2 ^ 190) 2 ∧ EngineWire.Apart.Asks (lower party F₀ A) m (w + p)
end MoulinUnaided.Requests
