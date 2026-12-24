import LateApproval.Statement.Quantum
import MoulinCores.ReadsOn.Quantum.Statement
/-! # Frazil after a late approval where SampleInBall reads on, for quantum adversaries

The bound holds for every game on ideal steps that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace LateApproval.ReadsOn.Quantum
open Common _root_.ReadsOn Keys
open MoulinTables (Setup)

/-- `Keys.game` in three parts. -/
def parts (ν : Notion) (s : Setup) := MoulinCores.ReadsOn.Quantum.underKey (σ := State s) ({}, s.start) (fun key => whole key s) (New ν s)
/-- This game has the model's chance. The step holds for classical and quantum adversaries with m moves and approvals, and a step of the game makes at most 544 calls of H. -/
def Step : Prop := ∀ (s : Setup) (ν : Notion) (A : Announcer (profile s) s.Reply (Bytes × Sig)) (v : Gains) (m : ℕ),
  v.Bounds Sum.isLeft (fun _ : Unit => A) → Sends Sum.isLeft (fun _ : Unit => A) m → (parts ν s).chance (fun _ => A) = Pr (game ν s A) ∧
  WithinGames (parts ν s) alone Sum.isLeft (fun _ => A) (Pr (game ν s A) + max 0 (v.search 1 (544 * (m + 2)) (1 / 2 ^ 425)))
/-- The bound of `LateApproval.QuantumNumbers`. -/
def Numbers : Prop := ∀ (s : Setup) (ν : Notion) (F : Attacker s) (q d h m W : ℕ) (a : ℝ), s.Ok → F.Caps Sum.isLeft 1 q d h →
  Sends Sum.isLeft F.shadow m → q ≤ W → d ≤ W → h ≤ W → 2 ^ 22 * (m + 1) ≤ W →
  WithinGames (parts ν s) alone Sum.isLeft F.shadow (numbersAt s W m a (advantage s m (F.shadow ())) +
    (Gains.quantum q d h).search 1 (544 * (m + 2)) (1 / 2 ^ 425))
end LateApproval.ReadsOn.Quantum
