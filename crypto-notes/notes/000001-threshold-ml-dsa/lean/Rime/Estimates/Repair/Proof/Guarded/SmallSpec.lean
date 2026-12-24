import Rime.Estimates.Repair.Proof.Guarded.Spec
import Rime.Estimates.Repair.Proof.Statement.Small
/-! # Suites 7 and 11: the number for the signer with checks against faults

Sized and Idle are those of Proof.Statement.Small for this signer, with the same caps, number and limits. -/
open Rime.Estimates.Bound
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
variable [Caps]
open Classical Finset Shared.Games Common Rime.Estimates.Repair.Keygen Rime.Estimates.Repair.Bound
variable (p : Route)
def HardFlags {ρ : Row} {W : World ρ.n} (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (c : Win)
    (A : Attacker (Masked.signer ρ W)) (ε δ : ℝ) : Prop := HardKey p _ c C' ld A ε δ ∧ ∀ r < W.qG,
  HardBox (Rest.Core.Many.frame ρ W 512) (c = .weak) ((Rest.Core.Many.toIdeal C').run ((Rest.Share.toSums C').run
    ((Shown.toShown C').run ((laxFlags ρ W).run ((p.S.toDealt _ C' ld r).run A))))) δ
def Sized : Prop := ∀ δ : ℝ, 1 / 2 ^ 73 ≤ δ →
  ∀ ρ ∈ rows, ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe (Masked.signer ρ W)) q d h N,
  Bound.Fit C' ld → Capped W → Bound.Moved → Keeps A q d h N → ∀ c, HardFlags p C' ld c A.shadow (δ / 2 ^ 29) δ →
    (game _ c).chance A.shadow ≤ 64 * δ ∧ (c = .released → (Recorded.game _ Recorded.Released).chance A.shadow ≤ 64 * δ)
def Idle : Prop := ∀ ρ ∈ rows, ∃ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) (ld : Fin ρ.n) (A : Foe (Masked.signer ρ W)),
  #W.C = ρ.t - 1 ∧ Bound.Fit C' ld ∧ Full W ∧ Keeps A (2 ^ 120) (2 ^ 30) (2 ^ 90) (2 ^ 93) ∧ ∀ c, HardFlags p C' ld c A.shadow 0 0
end Rime.Estimates.Repair.Strict
