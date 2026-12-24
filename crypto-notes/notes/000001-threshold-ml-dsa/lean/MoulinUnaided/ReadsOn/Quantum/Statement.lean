import MoulinUnaided.JoinedQuantumWire.Deep.Statement
import Common.Channels.Quantum.Statement.Solvers
import Moulin.IdealSigner.ReadsOn.Statement
import Fips204.ReadsOn.Parts.Statement
/-! # Unaided Moulin where SampleInBall reads on, for quantum adversaries

The bounds hold for every game on the lattice engine and on real messages that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). The oracles are the ideal signer's and
the hash G of commitments. -/
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire.ReadsOn
open Classical Common Common.Threshold Common.Channels Moulin _root_.ReadsOn
open Common.Channels.Quantum (root deepRoot quantumMove realLayer)
open MoulinUnaided.QuantumWire (added searched)
open IdealSigner (Oracle)
open IdealSigner.ReadsOn (hash)
variable (f : Functions) (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ)

/-- The code of the game of `Refused.wireForgery`, with G as an oracle (`Refused.Played`). -/
def code := realLayer (τ := τ) (Γ := suite f) (board Q Z C R n) C (onLog ((board Q Z C R n).bearing.unanswered 4)
  (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, ⟨[], [], [], []⟩), (.empty, fun _ _ => False), []), .init _))
variable {f Q Z C R n}
/-- A wins each game that follows this one with chance at most x. -/
def Wins (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)) (x : ℝ) : Prop :=
  WithinGames (_root_.ReadsOn.Parts.closed Oracle.law (code f Q Z C R n)) (_root_.ReadsOn.Parts.left hash _) (quantumMove (τ := τ)) A x
/-- This game has the model's chance. The step holds for classical and quantum adversaries with M moves, and a move makes at most 39 calls of H. -/
def Step : Prop := ∀ f Q Z C R n (A : Adversary (Real (joined Q Z C R n) (suite f)) (Forgery τ)) (v : Gains) (M : ℕ),
  v.Bounds (quantumMove (τ := τ)) A → Sends (quantumMove (τ := τ)) A M → (_root_.ReadsOn.Parts.closed Oracle.law (code f Q Z C R n)).chance A = Refused.wireForgery f A ∧
  Wins A (Refused.wireForgery f A + max 0 (v.search 1 (39 * (M + 2)) (1 / 2 ^ 425)))
/-- `Deep.Reaches`, solved for the chance. -/
def Reaches (𝒜 : Forger f Q Z C R n) (s q d h M : ℕ) (x : ℝ) : Prop := Wins 𝒜.shadow (Refused.solved 𝒜.shadow +
  (√(x + (s * 256 / 2 ^ 256 + (s * 258 + h) / 2 ^ 512)) + (root (τ := τ) (suite f) s q d h 2 + deepRoot (τ := τ) (suite f) s q d h 2)) ^ 2 +
  (Gains.quantum q d h).search 1 (39 * (M + 2)) (1 / 2 ^ 425))
/-- The bounds of `Deep.Secure`. -/
def Secure : Prop := ∀ f Q Z C R n (𝒜 : Forger f Q Z C R n) α s q d h M, Inside 𝒜 α s q d h M →
  let B := inEngine 𝒜.shadow; let D := caller 𝒜.shadow
  Reaches 𝒜 s q d h M (Refused.total Q n B (IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer D) + added Q q d h M)) ∧
  Reaches 𝒜 s q d h M (Refused.total Q n B (IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer D + searched q d h M) + added Q q d h M))
end MoulinUnaided.Joined.QuantumWire.ReadsOn
