import Pingo.Scores.Statement.Nonce
import Pingo.Coin.Statement.Lack
import Glaze.Statement.Attempt

/-! # Pingo: one attempt (lemma 9 (b) and (e))

The `h` honest active signers of an attempt draw latents and nonces, and score at their challenges. The attempt shows the
images of the nonces and `v_H = n_H + E`, the sum of the honest scores and the coin. At a release it also shows the sum of the
responses.

* `Shown` is part (b): images and `v_H` are nearly independent, the images nearly uniform, and `v_H` has the distribution `Υ`, which
  reads no key.
* `Weights` and `Release` are part (e). `Weights` bounds the masses for uncut latents and `E_∞` on both sides. `Release` bounds the true
  masses from above by those of `𝒬` times a ratio `Ξ` with a small moment. Under `𝒬` the summed response is nearly free of the key,
  given `t` and a known vector, which is a step in the proof on the game on attempts.
* `RealRelease` is part (e) for nonces with real coefficients, uncut latents and `E_∞`. There each response is free of the key.

**Model.** Exact draws, and the premise `Honest` for each signer. The signers are named by any finite type. Each latent has any
distribution with a density of at most `e` times the standard normal one, which lemma 7 (a) gives for each rotation and shift
with `e = e_c`, or `e_c (1 + 2⁻¹¹⁰)` under the floor on the radius. That an attempt shows no more of the latents rests, in `proofs/pingo.md`, on the
games on masks. Each challenge is any function of all images, and the challenges may differ in part (e) too, where that file
takes a common one. The coin is independent of all else. `Factors` says that the masses of an attempt are products of the
masses of single signers at the challenges that the images fix. So a game in which a rotation depends on earlier images can
read the claims at the rotations of each history. A signer that holds an attempt void sends no score. The first part of `Shown`
covers it at the challenge 0, at which a signer that passes the key check at a good matrix is honest. No claim here says how
often a dealt key passes. -/
noncomputable section
namespace Pingo.Scores
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze JointTest Pingo.Coin
open Common hiding Vec
open scoped Matrix ENNReal
variable {d m : ℕ} {H W : Type} [Fintype H]

/-- The images of the nonces of the signers in `H`. -/
def imagesOf (I : Images d W) (y : H → Fin d → ℤ) : H → W := fun i => I.image (y i)

/-- The honest draws of one attempt: latents from `μ`, nonces, challenges from the images by the rule `c`, and scores. -/
def attempt (I : Images d W) (P : H → Party d m) (c : (H → W) → H → Vec m) (μ : H → Measure (Vec (m + 1))) :
    PMF ((H → Fin d → ℤ) × (H → ℤ)) :=
  mix (Measure.pi μ) fun g => do
    let y ← indep fun i => nonceLaw I (P i) (g i)
    let n ← indep fun i => scoreLaw ((atChallenge (P i) (c (imagesOf I y) i)).padded (g i))
    pure (y, n)

/-- The nonces, `v_H = n_H + E`, and the flag that says whether `K < n_E`, for an independent coin of the row `r`. -/
def withCoin {Y : Type} (r : Row) (a : PMF (Y × (H → ℤ))) : PMF (Y × ℤ × Bool) := do
  let x ← a
  let E ← r.flagged
  pure (x.1, E.1 + ∑ i, x.2 i, E.2)

/-- The distribution of a sum of independent draws from `π₁`, one for each member of `H`. -/
def honestTotal (H : Type) [Fintype H] (B : ℝ) : PMF ℤ := (indep fun _ : H => pi1 B).map fun n => ∑ i, n i

/-- `Υ` with the flag of the coin: the coin plus an independent total from `p`. -/
def flaggedTotal (r : Row) (p : PMF ℤ) : PMF (ℤ × Bool) := do
  let n ← p
  let E ← r.flagged
  pure (E.1 + n, E.2)

/-- `𝒬` given the images `w`: independent nonces on their cosets, with the weights `φ_Σ(y_i + c x_i)`. A draw needs short preimages
with no trapdoor, so it serves steps between games and no simulator or reduction. -/
def released (I : Images d W) (P : H → Party d m) (c : (H → W) → H → Vec m) (w : H → W) : PMF (H → Fin d → ℤ) :=
  indep fun i => onCoset I (atChallenge (P i) (c w i)) (w i)

/-- Each signer has the deviation `B`, and is honest at each challenge that the rule can give. -/
def AllHonest (I : Images d W) (η B : ℝ) (P : H → Party d m) (c : (H → W) → H → Vec m) : Prop :=
  ∀ w i, (P i).len = B ∧ Honest I η (atChallenge (P i) (c w i))

/-- **The masses of an attempt are products.** -/
def Factors : Prop := ∀ (d m : ℕ) (H W : Type) [Fintype H] [Finite W] (I : Images d W) (η B : ℝ) (P : H → Party d m)
  (c : (H → W) → H → Vec m) (μ : H → Measure (Vec (m + 1))) [∀ i, IsProbabilityMeasure (μ i)],
  η < 1 → AllHonest I η B P c →
  ∀ y n, attempt I P c μ (y, n) = ∏ i, signer I (atChallenge (P i) (c (imagesOf I y) i)) (μ i) (y i, n i)

/-- **Lemma 9 (b).** Images and scores have at most `(e e_s)^h` times the masses of uniform images in `𝒢₀` and independent draws from
`π₁`. So images and `v_H` have mass at most `(e e_s)^h |𝒢₀|^(-h) Υ(v_H)` on `𝒢₀` and none elsewhere, with the flag of the coin and
without it. -/
def Shown : Prop := ∀ (d m : ℕ) (H W : Type) [Fintype H] [Finite W] (I : Images d W) (η B e : ℝ) (P : H → Party d m)
  (c : (H → W) → H → Vec m) (μ : H → Measure (Vec (m + 1))) (r : Row),
  η < 1 → AllHonest I η B P c → (∀ i, Bounded e (μ i)) →
  let k (w : H → W) : ℝ≥0∞ := .ofReal (e * smoothFactor η) ^ Fintype.card H * ∏ i, evenMass I (w i)
  (∀ w n, (attempt I P c μ).map (fun x => (imagesOf I x.1, x.2)) (w, n) ≤ k w * ∏ i, pi1 B (n i)) ∧
  (∀ w v, (withCoin r (attempt I P c μ)).map (fun x => (imagesOf I x.1, x.2)) (w, v) ≤
    k w * flaggedTotal r (honestTotal H B) v) ∧
  (∀ w v, (withCoin r (attempt I P c μ)).map (fun x => (imagesOf I x.1, x.2.1)) (w, v) ≤
    k w * r.upsilon (honestTotal H B) v) ∧
  ∀ p, (flaggedTotal r p).map Prod.fst = r.upsilon p

/-- `ℛ`, the mass of the nonces `y` and of `v_H = v` with uncut latents and `E_∞`. -/
def uncutMass (I : Images d W) (P : H → Party d m) (c : (H → W) → H → Vec m) (y : H → Fin d → ℤ) (v : ℤ) : ℝ≥0∞ :=
  ∑' n, attempt I P c (fun _ => stdGaussian _) (y, n) * coinInf (v - ∑ i, n i)

/-- **The joint masses are the weights of `𝒬` times a function of `v_H`**: for images in `𝒢₀`, the mass `ℛ` is the product of the
weights and the geometric mass at `v_H`, within `(1 ± ε)(1 ∓ η)^(-h)`. -/
def Weights : Prop := ∀ (d m : ℕ) (H W : Type) [Fintype H] [Finite W] (I : Images d W) (η B : ℝ) (P : H → Party d m)
  (c : (H → W) → H → Vec m), η < 1 → AllHonest I η B P c → ∀ y v, (∀ i, imagesOf I y i ∈ I.good) →
  let x := geometric v * ∏ i, tilted I (atChallenge (P i) (c (imagesOf I y) i)) (y i)
  .ofReal ((1 - eps) / (1 + η) ^ Fintype.card H * x) ≤ uncutMass I P c y v ∧
    uncutMass I P c y v ≤ .ofReal ((1 + eps) / (1 - η) ^ Fintype.card H * x)

/-- The bounds on a ratio `Ξ` under `Q`: mean one, within `2.01 ε` of one, variance at most `1.001 ε²`, and the moment
`e^{0.51 α² ε²}` of each order `α` from 2 to `2²⁸`. -/
def SmallRatio {Y : Type} (Q : PMF Y) (Ξ : Y → ℝ) : Prop :=
  mean Q (fun y => .ofReal (Ξ y)) = 1 ∧ (∀ y, |Ξ y - 1| ≤ 2.01 * eps) ∧
  mean Q (fun y => .ofReal ((Ξ y - 1) ^ 2)) ≤ .ofReal (1.001 * eps ^ 2) ∧
  ∀ α : ℝ, 2 ≤ α → α ≤ 2 ^ 28 → mean Q (fun y => ENNReal.ofReal (Ξ y) ^ α) ≤ .ofReal (exp (0.51 * α ^ 2 * eps ^ 2))

/-- **Lemma 9 (e).** At `η ≤ 2⁻¹¹⁰`, the mass of the nonces and `v_H` with `K < n_E` is at most
`(e e_s)^h |𝒢₀|^(-h) Υ_∞(v_H) 𝒬 Ξ` for images in `𝒢₀`, and zero for others. The ratio `Ξ` reads no rotation, shift or row, and it is small given images and `v_H`. -/
def Release : Prop := ∀ (d m : ℕ) (H W : Type) [Fintype H] [Finite W] (I : Images d W) (η B : ℝ) (P : H → Party d m)
  (c : (H → W) → H → Vec m), η ≤ 2⁻¹ ^ 110 → Fintype.card H ≤ 2 ^ 32 → AllHonest I η B P c →
  ∃ Ξ : (H → Fin d → ℤ) → ℤ → ℝ, (∀ w v, SmallRatio (released I P c w) fun y => Ξ y v) ∧
    ∀ (e : ℝ) (μ : H → Measure (Vec (m + 1))) (r : Row), (∀ i, Bounded e (μ i)) → ∀ y v,
      withCoin r (attempt I P c μ) (y, v, true) ≤
        .ofReal (e * smoothFactor η) ^ Fintype.card H * (∏ i, evenMass I (imagesOf I y i)) *
          upsilonInf (honestTotal H B) v * released I P c (imagesOf I y) y * .ofReal (Ξ y v)

/-- The joint measure of real nonces and `v_H`, with uncut latents, normal noise and `E_∞`. It is not a probability. -/
def realJoint {h : ℕ} (P : Fin h → Party d m) : Measure ((Fin h → Vec d) × ℤ) :=
  ((Measure.count.withDensity coinInf).prod (Measure.pi fun i =>
      (stdGaussian (Vec (m + 1))).prod ((multivariateGaussian 0 (noise (P i))).prod coins))).map fun x =>
    (fun i => (P i).nonce (x.2 i).1 (x.2 i).2.1, x.1 + ∑ i, score ((P i).padded (x.2 i).1) (x.2 i).2.2)

/-- **Lemma 9 (e), for real nonces.** The joint measure has the density `Υ_∞(v) Ξ(y, v)` against Glaze's `𝒬` and the count on the
integers. Here `Υ_∞` lies within `1 ± ε` of the geometric masses, and for each `v` the ratio meets Glaze's three bounds and has
the moment `e^{0.51 α² ε²}`. -/
def RealRelease : Prop := ∀ (d m h : ℕ) (B : ℝ) (P : Fin h → Party d m), (∀ i, (P i).len = B ∧ (P i).Ok) →
  ∃ Ξ : (Fin h → Vec d) × ℤ → ℝ, Measurable Ξ ∧
    realJoint P = ((ideal P).prod .count).withDensity (fun x => upsilonInf (honestTotal (Fin h) B) x.2 * .ofReal (Ξ x)) ∧
    ∀ v, Within (upsilonInf (honestTotal (Fin h) B) v) (geometric v) ∧ NearOne (ideal P) (fun y => Ξ (y, v)) eps ∧
      ∀ α : ℝ, 2 ≤ α → α ≤ 2 ^ 28 → ∫ y, Ξ (y, v) ^ α ∂ideal P ≤ exp (0.51 * α ^ 2 * eps ^ 2)

end Pingo.Scores
