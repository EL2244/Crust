import MoulinMajority.Sealed.Adaptive.Proof.Inner.ThresholdLineageFlow
import MoulinMajority.Adaptive.Proof.SaneBase
import MoulinMajority.Adaptive.Proof.TopVal
import MoulinMajority.Adaptive.Static.Proof.FlowMove
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
/-! # A move of the game with falls, on the two states, at a given set of fallen parties -/
noncomputable section
namespace MoulinMajority.Adaptive.Sessions
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

abbrev Pair' (G : Setup) := Party G × Party G
/-- The openings of signing sessions that a move logs. -/
abbrev Entries (G : Setup) := List (Party G × Task G × ℕ)
section
variable [Bad]
def Open (p : Pair' G) : Prop := p.1 ∈ G.corrupt ∨ p.2 ∈ G.corrupt
/-- In a resharing the adversary names streams with fallen parties alone. -/
def namesAt (w : World G) (c : ℕ) (p : Private G) : Private G :=
  if ∃ a ∈ w.runs[c]?, a.transcript.task.receivers ≠ ∅ then { p with named := fun i => if i ∈ G.corrupt then p.named i else none } else p
/-- The answer to a move, with the entries that it logs. -/
def moveAt {m : Type → Type 1} [Monad m] (η : Hooks G m) (μ : Mode G (StateT (State G) m)) :
    (x : Move G) → GameState G → m ((x.Reply × Entries G) × GameState G)
  | .start j t, z => (fun r => ((r.1.1, []), r.1.2, r.2)) <$> (Adaptive.begin μ j t z.1).run z.2
  | .online (.sign c ts msg), z => (fun r => (r.1, z.1, r.2)) <$> State.open η c ts msg z.2
  | .reply c r p, z => (fun r => ((r.1, []), r.2)) <$> host μ (.reply c r (namesAt z.1 c p)) z
  | x, z => (fun r => ((r.1, []), r.2)) <$> host μ x z
/-- How the game with falls answers a move. -/
abbrev core (x : Move G) (z : GameState G) : X (x.Reply × GameState G) :=
  (fun r => (r.1.1, r.2)) <$> moveAt realHooks (mode realHooks fun _ _ _ => pure 0) x z
end
theorem names_at (z : Stand G) (c : ℕ) (p : Private G) : z.names c p = @namesAt G (Bad.of z.fallen) z.w c p := by
  unfold Stand.names namesAt; rw [corrupt_of]
theorem move_at {m : Type → Type 1} [Monad m] [LawfulMonad m] (η : Hooks G m) (μ : Mode G (StateT (State G) m)) (x : Move G) (z : Stand G) :
    z.move η μ x = (fun r => (r.1.1, { z with w := r.2.1, s := r.2.2, opened := z.opened ++ r.1.2 })) <$>
      @moveAt G (Bad.of z.fallen) m _ η μ x (z.w, z.s) := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _) <;> simp only [Stand.move, moveAt, Functor.map_map, List.append_nil]
  rw [names_at]
end MoulinMajority.Adaptive.Sessions
