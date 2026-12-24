import Rime.Estimates.Proof.Costs.AskSpec
import Rime.Estimates.Repair.Model.Signing
import Rime.Estimates.Repair.Proof.OverTerms
/-! # Suites 7 and 11: decapsulations and uses of F -/
noncomputable section
namespace Rime.Estimates.Repair.Costs
open Rime.Estimates.Costs
variable [Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Keygen
export Rime.Estimates.Costs (Within)
/-- The distinguisher of ML-KEM-1024 in a run decapsulates at most 2 (N - 1) times. -/
def Decaps : Prop := ∀ G (T : Signer G) c C' ld r j i,
  Within (fun A => (toPair G.W.kem (G.n ^ 2) j i).run ((toKem T c C' ld).run ((upper C' ld T r).run A))) (fun _ => true) (2 * (G.n - 1))
/-- The one for repairs decapsulates at most N times for each restore. -/
def Lastings : Prop := ∀ G (T : Signer G) c, Within (fun A => (Moves.toLasting T c).run A) (· matches Lasting.dec ..) (G.n * Caps.restores)
export Rime.Estimates.Costs (purpose Purposed)
/-- The uses of F at each purpose. -/
def uses (ρ : Row) (W : World ρ.n) : ℕ → ℕ
  | 2 => 4 * ρ.K * W.qC | 3 => 4 * ρ.n * W.qC | 4 => 4 * W.qC | 5 => ρ.K * W.qC | 7 => 64 | 9 => ρ.n * W.qC + ρ.n ^ 2 | _ => 0
/-- The distinguisher of F makes at most these uses. -/
def Prfs : Prop := ∀ (ρ : Row) (W : World ρ.n) c C' ld r (s : Finset ℕ),
  let B := fun A => (toPrf (Masked.signer ρ W) c C' ld).run ((upper C' ld (Masked.signer ρ W) r).run A)
  Within B (purpose ·.2 ∈ s) (∑ k ∈ s, uses ρ W k) ∧
    ∀ i, Within (fun A => (toKey W.prf i).run (B A)) (purpose · ∈ s) (∑ k ∈ s, uses ρ W k)
/-- The counts together. -/
def Asked : Prop := Decaps ∧ Lastings ∧ Purposed ∧ Prfs
end Rime.Estimates.Repair.Costs
