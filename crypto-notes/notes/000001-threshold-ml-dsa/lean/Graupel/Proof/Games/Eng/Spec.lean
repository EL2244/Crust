import Graupel.Statement.Smudging
open Common
noncomputable section
namespace Graupel.Proof.Games.Engine
open Classical Finset Real
def Near (p : PMF ℤ) (s F : ℝ) : Prop := ∀ z, p z ≤ .ofReal F * gauss s 0 z
def D (s : ℝ) (K n : ℕ) : ℝ :=
  (1 + 2 * gaussWeight s (K + 1) / (1 - exp (-(2 * K + 3) / (2 * s ^ 2))) / gaussMass s K) * (1 + 2 * K * gaussMass s K / 256 ^ n)
def Draw : Prop := ∀ (s : ℝ) (K n : ℕ), 0 < s → Near (tableDraw s K n) s (D s K n)
def delta (a : ℝ) : ℝ := 2 * ∑' j : ℕ, exp (-2 * π ^ 2 * a ^ 2 * ((j : ℝ) + 1) ^ 2)
def J (a : ℝ) : ℝ := 1 + delta a + 1 / 2 ^ 250
def Join : Prop := ∀ (p p' : PMF ℤ) (s1 s2 F1 F2 a : ℝ) (k : ℕ), Near p s1 F1 → Near p' s2 F2 →
  3 ≤ s1 → 3 ≤ s2 → 1 ≤ a → let s' := √(s1 ^ 2 + k ^ 2 * s2 ^ 2); a ≤ s1 * s2 / s' →
  Near (do let v ← p; let x ← p'; pure (v + k * x)) s' (F1 * F2 * J a)
def Values : Prop := ∀ (s : ℝ) (K n i last : ℕ), 6.8542 ≤ s → 1 ≤ i → last ≤ chainWeight (i + 1) →
  let ws := chainWeights i last
  Near (weightedSum (tableDraw s K n) ws) (chainDeviation s ws) (D s K n ^ ws.length * J (s / 6.8542) ^ (ws.length - 1))
def Constants : Prop := D 13.2 155 16 ≤ 1 + 2 ^ (-104.04 : ℝ) ∧ D 4.2 48 16 ≤ 1 + 2 ^ (-100.48 : ℝ) ∧
  J (13.2 / 6.8542) ≤ 1 + 2 ^ (-104.61 : ℝ)
def Laws : Prop := Near (tableDraw 4.2 48 16) 4.2 (1 + 2 ^ (-100.48 : ℝ)) ∧ ∀ i last : ℕ, 1 ≤ i → last ≤ chainWeight (i + 1) →
  let ws := chainWeights i last
  Near (weightedSum (tableDraw 13.2 155 16) ws) (chainDeviation 13.2 ws)
    ((1 + 2 ^ (-104.04 : ℝ)) ^ ws.length * (1 + 2 ^ (-104.61 : ℝ)) ^ (ws.length - 1))
end Graupel.Proof.Games.Engine
