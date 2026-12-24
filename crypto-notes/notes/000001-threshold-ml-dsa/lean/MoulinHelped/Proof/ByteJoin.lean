import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Model.Bytes.Game
import MoulinHelped.Model.Claims
open Common
noncomputable section
namespace MoulinHelped.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinHelped
open Common (Layer Gains Sends)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

def ReducedCounts : Prop := ∀ (G : Setup) (k : Kit G) (α : Type), k.Ok → ∀ (A : ByteAdversary G α) (v : Gains) (M : ℕ),
  v.Bounds ByteMove.isOra A → Sends ByteMove.isOra A M →
    (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).Bounds Move.isOra (reduced (k := k) A) ∧
    Sends Move.isOra (reduced (k := k) A) (2 ^ 30 * (M + 2))

theorem close_mono {k : Kit G} {last : α → State G → X Bool} {v : Gains} {M : ℕ} {A : ByteAdversary G α} {x y : ℝ}
    (h : Close (k := k) last v M A x) (l : x ≤ y) : Close (k := k) last v M A y := by
  unfold Close Near at *
  refine h.trans ?_
  gcongr

theorem unpadded_verdict (mu : Bool) : Unpadded (G := G) (adversaryWins mu) := fun a _ _ => by cases a <;> rfl
theorem unpadded_broken : Unpadded (G := G) inconsistent := fun _ _ _ => rfl

end MoulinHelped.Byte
