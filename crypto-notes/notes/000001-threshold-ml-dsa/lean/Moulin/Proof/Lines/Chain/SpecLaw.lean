import Moulin.Proof.Lines.Chain.Spec
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain
open Shared.Games Common Moulin.Proof.Lines.Box
open Common (Sends)
open Shared.Gauss (selfTarget)
/-- The constants that are proved for Moulin's nonce of four attempts. The last, 2^-199 for each block, is the floor of the
bound. -/
def law21 : Constants := ⟨512, 1 + 1 / 2 ^ 63, 1 + 1 / 2 ^ 60, 1 / 2 ^ 199, 0.06273, ⊤, min⟩
/-- The rejection theorem holds at these constants, and the matrix mixes. -/
def Met : Prop := Premises law21 ∧ Fits ∧ Matrices
def Figure : Prop := ∀ C : Caps, C.resharings ≤ 2 ^ 22 → Kit.m * C.blocks ≤ 2 ^ 69 → C.opens ≤ 2 ^ 64 →
  ∀ (B : Quantum.Attacker Unit Call Call.Reply Output) (n d h M : ℕ) (Y : ℝ), B.Caps Call.isOra 1 n d h →
  Sends Call.isOra B.shadow M → n + h + M ≤ 2 ^ 256 →
  (∀ κ < C.keys, let D := (toCore C).run ((toOne C κ).run B.shadow)
    mlwe ((toKey C).run D) + selfTarget ((toSis C).run D) ≤ Y) →
  (signs C).chance B.shadow ≤
    C.keys * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
end Moulin.Proof.Lines.Chain
