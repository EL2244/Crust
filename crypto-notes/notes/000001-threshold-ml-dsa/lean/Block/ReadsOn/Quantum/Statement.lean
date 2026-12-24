import Block.Plain.Quantum.Statement
import Moulin.IdealSigner.ReadsOn.Statement
/-! # Moulin in blocks where SampleInBall reads on, for quantum adversaries

The bounds hold for every game on the lattice engine that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). The oracles are those of the ideal signer. -/
noncomputable section
namespace MoulinBlock.ReadsOn.Quantum
open Classical Common Common.Threshold Moulin Block Block.Joined Block.Plain Block.Plain.Quantum _root_.ReadsOn
open MoulinTracked.Signer (Loss bound toLattices toForgery toStock)
open IdealSigner (Oracle)
open IdealSigner.ReadsOn (hash)
open Block.Quantum (circuit added searched)

/-- `Plain.Quantum.game` as a game on the oracles. -/
def parts [Params] (Q : Caps) (Z : Members) (C : Finset ℕ) (R n : ℕ) := let c := game Q Z C R n
  Game.on Oracle.law (c.first ()) c.host fun f s => (decide ·) <$> c.last f s
/-- This game has the model's chance. The step holds for classical and quantum adversaries with M moves, and a move makes at most 39 calls of H. -/
def Step : Prop := ∀ [Params] Q Z C R n (A : Attacker Q Z C R) (v : Gains) (M : ℕ), v.Bounds (isOracle Q) A → Sends (isOracle Q) A M →
  (parts Q Z C R n).chance A = joined Q n A ∧
  WithinGames (parts Q Z C R n) hash (isOracle Q) A (joined Q n A + max 0 (v.search 1 (39 * (M + 2)) (1 / 2 ^ 425)))
/-- The bounds of `Plain.Quantum.Secure`. -/
def Secure [Params] (N : ℕ) (l : Loss) : Prop := ∀ Q Z C R n (𝒜 : Forger Q Z C R) α q d h M, Z.Ok C → 238 * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 →
  Q.names = 1 → 1 < α → α ≤ 2 ^ 16 → Counts 𝒜 q d h M → q + h + 510 * M ≤ 2 ^ 256 → let B := (circuit Q C (lifted n 𝒜 h) h M).shadow
  let within (Y : ℝ) := WithinGames (parts Q Z C R n) hash (isOracle Q) 𝒜.shadow
    (Joined.Refused.total Q n 𝒜.shadow (bound l Q.resharings α Y + added Q q d h M) + (Gains.quantum q d h).search 1 (39 * (M + 2)) (1 / 2 ^ 425))
  within (toLattices Q.signer B) ∧ within (toForgery Q.signer B + searched q d h M) ∧
    ∀ pre S probes L, 814 ≤ L → L ≤ 2 ^ 64 → within (toStock Q.signer B pre S probes L + searched q d h M)
/-- The bounds of `Plain.Quantum.Lines`. -/
def Lines : Prop := (@Secure .small (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure .small (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure .large (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure .large (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
end MoulinBlock.ReadsOn.Quantum
