import MoulinMajority.Model.Reduction
/-! # The reduction's bound at concrete counts -/
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Games Common
open Common (Sends)
open Shared.Gauss (selfTarget)
/-- The bound in numbers, for at most 2^22 resharings, 2^67 blocks and 2^64 commitments a key, and 2^256 calls and
messages in all. Y bounds the sum of the two advantages for each key. -/
def Concrete : Prop := ∀ C : Caps, C.resharings ≤ 2 ^ 22 → C.blocks ≤ 2 ^ 67 → C.opens ≤ 2 ^ 64 →
  ∀ (B : Quantum.Attacker Unit Call Call.Reply Output) (n d h M : ℕ) (Y : ℝ), B.Caps Call.isOra 1 n d h →
  Sends Call.isOra B.shadow M → n + h + M ≤ 2 ^ 256 →
  (∀ κ < C.keys, let D := (keyFree C).run ((oneKey C κ).run B.shadow)
    mlwe ((toMLWE C).run D) + selfTarget ((toSelfTarget C).run D) ≤ Y) →
  (idealGame C).chance B.shadow ≤
    C.keys * (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))
end MoulinMajority.Reduction
