import Block.Active.Statement.Game
import MoulinUnaided.Proof.Active.Moved
/-! # The parts of the proof under an active network -/
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
set_option linter.unusedSectionVars false
variable [p : Params]
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α : Type}

/-- The verdict, if no cut in the engine came late. -/
def timely {G : Engine.Setup} (p : Prog (Ora G) (Ora.Ans G) Prop) : Prog (Ora G) (Ora.Ans G) Prop :=
  p >>= fun v => .ask (.inr (.inl (.inr ()))) fun l => .ret (v ∧ ¬ l)
variable (Q T L n) in
def watched : LogGoal (heard Q T L n) (Forgery τ) := fun a w => timely (logged ((board Q T L n).bearing.unanswered 4) a w)
def lowered (B : Apart.Cutter (heard Q T L n) T.suite (Forgery τ)) : EngineWire.Apart.Cutter (face Q Z C R) T.engine (Forgery τ) :=
  fun i => Prod.fst <$> (Apart.simulator 2 B ((), fun j => (i.1.2 j).map (·, ∅))).serve (lowering i.2) (⟨(), C.toList.map .corrupt⟩, fun _ => ∅)
def widen {G : Engine.Setup} : (y : Oracle ⊕ EngineWire.Apart.Cut G ⊕ Read G) → Prog (Ora G) (Ora.Ans G)
    (Two Oracle.Answer (Two (fun _ => Unit) fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) y)
  | .inl z => .ask (.inl z) .ret | .inr (.inl p) => .ask (.inr (.inl (.inl p))) .ret | .inr (.inr y) => .ask (.inr (.inr y)) .ret
/-- The simulator's adversary reads no stream of the engine and does not ask whether a cut came late. -/
def Quiet (B : Apart.Cutter (heard Q T L n) T.suite α) : Prop := ∀ w, (B w).Calls (Sum.elim (realMoves (τ := τ)
  (fun y : Ora (Z.setup C R) => y matches .inr (.inl (.inr _)) | .inr (.inr _)) false fun _ => false) fun _ => false) 0
omit p in
/-- The game over the board is below the game on the engine's network, whatever answers the calls. -/
def OnBoard : Prop := ∀ [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R : ℕ) (T : Tools (Z.setup C R)) L n
  (B : Apart.Cutter (heard Q T L n) T.suite (Forgery τ)) (E : Env (Ora (Z.setup C R)) (Ora.Ans _)), Quiet B →
  (board Q T L n).adv E C (watched Q T L n).onBoard (Apart.simulator 2 B) ≤
    E.Pr (timely ((EngineWire.Named.game T.wider (rules n) L (after Q Z C R) (lowered B)).via widen))
def Asking : Prop := Always fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ party F₀ _ A _ s h m w q _ => Quiet (alone party F₀ A) ∧
  Apart.Budget (alone party F₀ A) s h 2 ∧ EngineWire.Apart.Asks (lower party F₀ A) m (w + q)
end MoulinBlock.Active
