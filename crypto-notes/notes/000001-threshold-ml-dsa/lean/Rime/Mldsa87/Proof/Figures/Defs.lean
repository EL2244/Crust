import Rime.Mldsa87.Model.Functions
import Rime.Proof.Figures.Defs
/-! # Rime at ML-DSA-87: the laws behind the lattice terms

This module defines the laws of nonces, masks and accept bits that the analysis of rejection compares, at the sizes of
ML-DSA-87. An integer share N stands for the share s with N = D (s₁, 4 s₂), where D is the specification's L. Moments,
chances and means read no size, so they are those of Rime.Proof.Figures.Defs. -/
open Common Rime.Lemmas
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Shared.Games
open scoped ENNReal
/-- The law of the sampler's output on uniform bytes, given that the draw succeeds. v₁ and v₂ are the variances of the two
parts, as fractions. -/
def sampLaw (v₁ v₂ : ℕ × ℕ) : PMF Pair := (given ((unif Strings).map (gaussianSample v₁ v₂)) (·.isSome)).map (·.getD 0)
/-- The law of a mask on uniform blocks of F. -/
def maskLaw : PMF (Vec 7 Fq) := (unif (Fin 138 → Block)).map maskOf
namespace Constants
export Rime.Constants (moment chance avg Within coin after)
/-- A centre with real coefficients. -/
abbrev RealPair := Vec 7 ℝ × Vec 8 ℝ
/-- The discrete Gaussian on pairs with the standard deviations s₁ and s₂ in its two parts and the centre m. -/
def gaussAt (s₁ s₂ : ℝ) (m : RealPair) : PMF Pair :=
  do pure (← each _ fun i => gauss s₁ (m.1 i), ← each _ fun i => gauss s₂ (m.2 i))
/-- The discrete Gaussian with h times the variances of a nonce, 32 V and V, around m. At h = 1 and m = 0 it is the exact
law of a nonce. -/
def wide (h V : ℕ) (m : RealPair) : PMF Pair := gaussAt √(h * (32 * V)) √(h * V) m
/-- The law p given that the image under [A | I] is w. -/
def onCoset (A : Mat) (p : PMF Pair) (w : Vec 8 Fq) : PMF Pair := given p (image A · = w)
/-- The widths s₁ and s₂ smooth the kernel lattice of [A | I]: the sum of exp(-2 π² Σ s² ξ²) over the nonzero points ξ of
its dual is at most ε. -/
def Smooth (s₁ s₂ ε : ℝ) (A : Mat) : Prop := GaussianHints.Good (Ring.Abar (k := 8) (l := 7) A) (Ring.blk 8 7 s₁ s₂) ε
/-- A is smooth at the widths √32 · 941 and 941, with ε = 2^-110. -/
def Good (A : Mat) : Prop := Smooth (√32 * 941) 941 (2 ^ (-110 : ℤ)) A
/-- The accept test, which here also fails once its integer e reaches 2^58. D is the specification's L, and L its lnMZ. -/
def acceptCut (Z D L : ℕ) (c : Challenge) (N x : Pair) (u : Fin 64 → B 8) : Bool :=
  accept Z D L c N x u && decide (2 * D * cross c N x + energy c N + L < 2 ^ 58)
/-- The law of this accept bit on uniform coins. -/
def flagLaw (Z D L : ℕ) (c : Challenge) (N x : Pair) : PMF Bool := (unif (Fin 64 → B 8)).map (acceptCut Z D L c N x)
/-- The centre -c s, for the share s = (N₁ / D, N₂ / (4 D)). -/
def centre (D : ℕ) (c : Challenge) (N : Pair) : RealPair :=
  (fun i => -((scale c N.1 i : ℤ) : ℝ) / D, fun i => -((scale c N.2 i : ℤ) : ℝ) / (4 * D))
end Constants
end Rime.Mldsa87
