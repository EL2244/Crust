import Ml87.ShortLived.Statement.Env
import Ml87.ShortLived.Proof.Plan
-- A copy of `ShortLived.Proof.EnvPlan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The plan of `Env.RealToIdeal`

The real half leads from `Env.chance` to the simulated signer on real hints (`fixedGame .real`): the rule on set points,
exact Gaussians, values drawn ahead, and the kept challenges. The ideal half leads from there, through hints from a
noisy copy and the split of the share given the copy, to `toKeyEnv`, and after the swap of MLWE-G back to the ideal
signer of `Env.simGame`. -/
noncomputable section
namespace ShortLived.Env.Plan
open Common Common.Ladder ShortLived ShortLived.Many Classical Finset Function
variable (S : Signer) (W : Widths) {α : Type} (fin : Test α)

/-- The game of `Env` with the simulated signer on the values of a source of `ShortLived.Plan`. -/
def fixedGame (src : ShortLived.Plan.Source) (𝒜 : Adversary S α) : Prg Prop := do
  let a ← sample (unif (Rho × Mat))
  let (outs, cs) ← ahead S
  let cs' := kept S cs
  let (t, h) ← ShortLived.Plan.source S W a src cs'
  let r ← (𝒜 a).serve (simHost S a ⟨fun o => (t + o, t), outs, cs, cs', h⟩) .empty
  (fin r.1 (r.2.t.map (·.1)) (digests r.2.sessions)).via (look r.2.table)

/-- **The real half.** -/
def RealHalf : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ →
  ∀ (α : Type) (fin : Test α) (𝒜 : Adversary S α) (q w : ℕ), (∀ a, (𝒜 a).Calls Move.counts q) →
    (∀ a, Leaves (fun x => ∀ t ss, (fin x t ss).Calls (fun _ => true) w) (𝒜 a)) →
  chance S fin 𝒜 ≤ S.cap * (2 * q + 4 * S.cap + w + 4) * μ + (1 + eS) ^ (S.cap + 1) * Pr (fixedGame S W fin .real 𝒜)
/-- **The ideal half.** -/
def IdealHalf : Prop := ∀ (S : Signer) (W : Widths) (σ0 : ℝ × ℝ) (eS μ : ℝ), S.Fit W eS μ → Splits S W σ0 →
  ∀ (α : Type) (fin : Test α) (𝒜 : Adversary S α),
  Pr (fixedGame S W fin .real 𝒜) ≤ chi S * ((1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2)) ^ 3840 *
    mlweG σ0 (toKeyEnv fin W σ0 𝒜) + chi S * ((1 + Common.Gauss.delta 2) / (1 - Common.Gauss.delta 2)) ^ 3840 * chi S *
    Pr (simGame S fin 𝒜 (ideal S W))
end ShortLived.Env.Plan
