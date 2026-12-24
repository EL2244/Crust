import Rime.Mldsa87.Masked.Statement.Number
import Rime.Mldsa87.Masked.Witness.Spec
/-! # The masked form at ML-DSA-87 with stock pieces: the number, and a witness at each row

SizedStock is Sized of Rime.Mldsa87.Masked.Statement.Number at the 20 listed rows with stock pieces, each with its own
K or fewer attempts, and with 2^-71 in place of 2^-68. It has no premise on a rate, its term MLWE reads the key law of
ML-DSA-87, and its end is SelfTargetMSIS or key-only forgery. The caps and limits of Sized hold. -/
open Rime.Mldsa87.MaskedForm.Recorded
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Common Rime.Mldsa87.Keygen
/-- The advantage in MLWE at the key law of ML-DSA-87 is at most δ, and so is that in SelfTargetMSIS or that in key-only
forgery under a uniform key with all of t shown. By End.Hides the last holds if key-only forgery under the standard's
public key and one more term of MLWE sum to at most δ. -/
def StockBox (F : Core.Frame) (weak : Bool) (E : Core.Caller F.t) (δ : ℝ) : Prop :=
  mlweAt stockKey ((Core.toKey F (.claim weak)).run E) ≤ δ ∧
    (selfTarget ((Core.toSis F).run E) ≤ δ ∨ forge (fun _ => unif _) (rename ((Core.toMu F).run E)) ≤ δ)
/-- Each win has a chance of at most 2^-71 at one run of the party h, on typed oracles, if the lattice advantages are at
most 2^-75 and the others at most 2^-102. -/
def SizedStock : Prop :=
  ∀ ρ ∈ allowed, ρ.dist = .uniform → ∀ (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)) ld (A : Foe _) q d h N, Fit C' ld → Capped W →
    Keeps A q d h N → ∀ c, HardKey _ c C' ld A.shadow (1 / 2 ^ 102) (1 / 2 ^ 75) →
    (∀ r < W.qG, StockBox (Core.Many.frame ρ W 480) (c = .weak)
      ((Core.Many.toIdeal C').run ((Share.toSums C').run ((toDealt _ C' ld r).run A.shadow))) (1 / 2 ^ 75)) →
    (game _ c).chance A.shadow ≤ 1 / 2 ^ 71 ∧ (c = .released → (Recorded.game _ Released).chance A.shadow ≤ 1 / 2 ^ 71)
/-- At each of these rows, with T - 1 corrupt parties and toy primitives, an adversary meets the hypotheses of Counted and
Quantum and wins with a chance above 0. -/
def MetStock : Prop := ∀ ρ ∈ allowed, ρ.dist = .uniform → ∃ W : World ρ.n, #W.C = ρ.t - 1 ∧ MetBy (Masked.signer ρ W)
end Rime.Mldsa87.MaskedForm.Bound
