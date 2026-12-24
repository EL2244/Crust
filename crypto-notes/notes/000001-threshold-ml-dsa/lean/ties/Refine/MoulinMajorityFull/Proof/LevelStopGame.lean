import Refine.MoulinMajorityFull.Proof.LevelSpec
import Refine.MoulinMajorityFull.Proof.LevelStopVal
import MoulinMajority.Proof.PostPlan
import MoulinMajority.Proof.RealXHost
open MoulinMajority MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
open Common (Game Layer Nothing)
open Common.Hop (Seen Apart)
variable {G : Setup} (k : Kit G)

abbrev EndE (G : Setup) := OnBytes.Aim × Option (((Out G) × List Entry) × List ℕ) × Bool
def lastE : LayerOutput G (EndE G) → State G → Box.X Bool := fun _ _ => pure false
abbrev gameE := (approvalLayer k fun o : EndE G => OnBytes.tested o.1).comp (onBytes k (lastE (G := G)))
def ptE : Point → (gameE k).Z
  | .inl z => .inr (ByteMove.oraPt k lastE z)
  | .inr f => .inr (ByteMove.funPt k lastE f)
def rareE : (z : (gameE k).Z) → Set ((gameE k).V z)
  | .inr (.inl (.inr (.inr z))) => rareH (.inl z)
  | .inr (.inr (.inl f)) => rareGP (.inr f)
  | _ => ∅
def markE : (z : (gameE k).Z) → (gameE k).V z → ((Fin 3 × Bytes) ⊕ Point) ⊕ (gameE k).Z
  | .inr (.inl (.inr (.inr z))), v => .inl (markV (.inl z) v)
  | .inr (.inr (.inl f)), v => .inl (markV (.inr f) v)
  | z, _ => .inr z
def ptsE (K : ℕ) (o : EndE G) (_ : (gameE k).σ) : List (gameE k).Z :=
  ((o.2.1.elim [] (·.1.2)).take K).map (ptE k ∘ Sigma.fst)
def finE (_ : Bool) (l : Seen (gameE k).V) : Prop := (∃ a ∈ l, a.2 ∈ rareE k a.1) ∨ ¬ Apart (markE k) l
def endGame (K : ℕ) : Game (Party G → Bytes) (Reply (G := G)) (EndE G) :=
  Game.ending (gameE k) (fun _ => true) (ptsE k K) (finE k)
end Refine.MoulinMajorityFull.Level
