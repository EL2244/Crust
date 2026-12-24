import Gyre.Reshare.Corollary
import Common.LowBits.Mean.Main
/-! # The engine with resharing, for a random hash and a uniform ExpandA

The bound against the standard's game with `t₁` alone, in the mean over a table of `H` and over ExpandA, both uniform. The adversary
may depend on both. The terms on atypical keys and on the matrix become numbers. The stock forger asks for `2^38` more signatures. The model and
its ideal parts are those of `Gyre.Reshare`. The integrals are lower
integrals, so the bound limits adversaries whose chance is measurable in the table, as it is for one that reads `H` by calls. The right
side cuts the sum of signed terms at 0 at each table. `Common.LowBits.Mean` has the outer form and the form with true means. -/
noncomputable section
namespace Gyre.Reshare
open Common Classical MeasureTheory
open Gyre.Engine (Setup gyre)
open Finset hiding image
open scoped BigOperators

/-- From the engine to the stock signer with `t₁` alone and ML-DSA-65's own MLWE instance. All other terms are numbers. -/
def AtRandom : Prop := ∀ (p : Setup) (𝒜 : (Bytes → Out) → (Rho → Mat) → Adversary p) (NG N qG a L : ℕ) (pre : Bytes)
    (S : LowBits.Solver), (∀ H E, Bounded (𝒜 H E) qG a) → 814 ≤ L → L ≤ 2 ^ 64 →
  ∫⁻ H, .ofReal (𝔼 E, (World.plain H E).Pr (game gyre H E NG N (𝒜 H E))) ∂LowBits.Mean.tables ≤
    ∫⁻ H, .ofReal (𝔼 E, ∑ g ∈ range NG, ((World.plain H E).euf65 false L
        (LowBits.reduce _ pre S (2 ^ 38) (Online.toStock _ L (toOnline H E g N (𝒜 H E)))) +
      ∑ τ ∈ range N, (World.plain H E).mlwe65 (Online.toMlwe _ false L (toOnline H E g N (𝒜 H E)) τ))) ∂LowBits.Mean.tables +
    .ofReal (NG * (1 / 2 ^ 202 + N / 2 ^ 394 + N / 2 ^ 299) + (qG + p.T * a) * luck p)
set_option exponentiation.threshold 600 in
theorem atRandom : AtRandom := fun p 𝒜 NG N qG a L pre S hb lo hi => by
  have hs : 𝔼 E : Rho → Mat, 𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho)) ≤ (1 : ℝ) / 2 ^ 394 := by
    rw [expect_comm, expect_congr rfl fun rho _ => Online.expect_seed (fun A => min 1 (7 / 4 * Regularity.fine A)) rho,
      expect_const univ_nonempty]
    exact Online.small'
  have l : 0 ≤ luck p := by unfold luck; positivity
  have c : LowBits.cone (2 ^ 38) ≤ 1 / 2 ^ 256 := LowBits.Main.count
  have n0 : (0 : ℝ) ≤ NG := Nat.cast_nonneg _
  refine (LowBits.Mean.closes pre L NG _ _ (NG * (1 / 2 ^ 203 + N / 2 ^ 394 + N / 2 ^ 299) + (qG + p.T * a) * luck p) lo hi
    (by positivity) fun H => ?_).trans_eq (congrArg _ (congrArg _ (by ring)))
  refine (expect_le_expect fun E _ => fromHighBits p H E (𝒜 H E) NG N qG a L (2 ^ 38) pre S (hb H E) (by omega)).trans ?_
  simp only [expect_add_distrib, expect_const univ_nonempty, ← mul_expect, LowBits.Mean.share]
  have w : (1 / 2 ^ 256 + ((2 ^ 38 : ℕ) : ℝ) / 2 ^ 512) ≤ 1 / 2 ^ 203 := by norm_num
  have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)).trans_eq (mul_one_div ..)) n0
  have := mul_le_mul_of_nonneg_left ((add_le_add_left c _).trans w) n0
  linarith
end Gyre.Reshare
