import Ml87.Glaze.Moulin.Statement.Sampler
-- A copy of `Moulin.Proof.Games.Eng.Spec`, cut to what is used here, with no constant changed.
open Common Moulin.Sampler
noncomputable section
namespace Shared.Games.Engine
open Classical Finset Real
def D (s : ℝ) (K n : ℕ) : ℝ :=
  (1 + 2 * r s (K + 1) / (1 - exp (-(2 * K + 3) / (2 * s ^ 2))) / Z s K) * (1 + 2 * K * Z s K / 256 ^ n)
def Draw : Prop := ∀ (s : ℝ) (K n : ℕ), 0 < s → Near (draw s K n) s (D s K n)
def delta (a : ℝ) : ℝ := 2 * ∑' j : ℕ, exp (-2 * π ^ 2 * a ^ 2 * ((j : ℝ) + 1) ^ 2)
def J (a : ℝ) : ℝ := 1 + delta a + 1 / 2 ^ 250
def Join : Prop := ∀ (p p' : PMF ℤ) (s1 s2 F1 F2 a : ℝ) (k : ℕ), Near p s1 F1 → Near p' s2 F2 →
  3 ≤ s1 → 3 ≤ s2 → 1 ≤ a → let s' := √(s1 ^ 2 + k ^ 2 * s2 ^ 2); a ≤ s1 * s2 / s' →
  Near (do let v ← p; let x ← p'; pure (v + k * x)) s' (F1 * F2 * J a)
def Values : Prop := ∀ (s : ℝ) (K n i last : ℕ), 6.8542 ≤ s → 1 ≤ i → last ≤ w (i + 1) →
  let ws := weights i last
  Near (value (draw s K n) ws) (spread s ws) (D s K n ^ ws.length * J (s / 6.8542) ^ (ws.length - 1))
def Constants : Prop := D 13.2 155 16 ≤ 1 + 2 ^ (-104.04 : ℝ) ∧ D 4.2 48 16 ≤ 1 + 2 ^ (-100.48 : ℝ) ∧
  J (13.2 / 6.8542) ≤ 1 + 2 ^ (-104.61 : ℝ)
end Shared.Games.Engine
