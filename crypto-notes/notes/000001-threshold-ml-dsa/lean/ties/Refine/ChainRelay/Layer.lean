import Refine.ChainRelay.Spec.Runs
import Consensus.Main
/-! # The relay is a layer of the game on lists

Each validator of each epoch runs the rules of Spec on a configuration, with its seed, that is drawn at the start. The
network hands events to these relays in any order and sees their actions. A call of the game reaches the honest parties only
if the test `lets` passes on the events and actions of all relays so far, which stands for any way in which engines act on what
their relays gave them. The rules take no key and make no call of the game, so this is a layer in the sense of Consensus.Layered. By
Refine.ChainRelay.runs the actions are those of the translated core. -/
noncomputable section
namespace Refine.ChainRelay
open Common

/-- An event for the relay with this number, or a call of the game. -/
inductive Net
  | relay (i : ℕ) (e : Spec.Event)
  | game (c : _root_.Consensus.Call)
abbrev Net.Reply : Net → Type
  | .relay .. => List Spec.Action
  | .game _ => Option Common.Bytes

/-- The configurations of the relays, and the events that each has met. -/
abbrev Relays := ℕ → Spec.Conf × List Spec.Event
def Relays.out (r : Relays) (i : ℕ) : List Spec.Action := (Spec.run (r i).1 (r i).2).2

def layer (lets : Relays → _root_.Consensus.Call → Bool) : _root_.Consensus.Layer Net Net.Reply Relays
  | .relay i e, r =>
    let r' : Relays := Function.update r i ((r i).1, (r i).2 ++ [e])
    pure (r'.out i, r')
  | .game c, r => if lets r c then (·, r) <$> call c else pure (none, r)

/-- **Safety under the relay.** For all draws of configurations and seeds, a fork or evidence against an innocent member needs a
forgery or a collision, at the bound of Consensus.safety. -/
def Safe : Prop := ∀ (G : _root_.Consensus.Setting) (n : ℕ) (confs : PMF (ℕ → Spec.Conf)) lets
  (A : Prog Net Net.Reply Unit), 2 ≤ G.length →
  _root_.Consensus.Bounded G n (_root_.Consensus.through (layer lets) (confs.map fun C i => (C i, [])) A)

theorem safe : Safe := fun G n _ _ A h => _root_.Consensus.layered G n _ _ _ _ _ A h

/-- **The layer bars no move.** If the test lets all calls pass, each adversary of the game on lists, read as an adversary on
this network, plays the game itself. An event for a relay returns the actions of its rules. -/
def Open : Prop :=
  (∀ (A : _root_.Consensus.Adversary) (r : Relays),
    Prod.fst <$> (A.via fun c => call (Net.game c)).serve (layer fun _ _ => true) r = A) ∧
  ∀ lets i e (r : Relays), Prod.fst <$> layer lets (.relay i e) r = pure (Spec.run (r i).1 ((r i).2 ++ [e])).2

theorem bars_nothing : Open := by
  refine ⟨fun A r => ?_, fun lets i e r => ?_⟩
  · induction A with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · show Prog.ret _ = Prog.ret _
    simp [Relays.out]

end Refine.ChainRelay
