import Ml87.Pingo.Proof.Base.Coin.LackSpec
import Ml87.Pingo.Proof.Base.JointTest.NonceSpec
import Ml87.Pingo.Proof.Base.Scores.NonceSpec
import Ml87.Pingo.Statement.Base.Scores
-- A copy of `Pingo.Scores.Statement.Attempt`, cut to what is used here.
/-! # Pingo: one attempt (Lemma 9 (b) and (e) of proofs/pingo.md) -/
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

end Pingo.Scores
