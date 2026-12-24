import Glaze.Joined.Statement.Terms
import Glaze.Counted.Statement.Rows
/-! # Glaze, joined and counted: the ripple at few releases

The first claim of Lemma B3 of proofs/glaze-counted.md: the bound on one release with its letters, the same on the rows 171 to 178 of ML-DSA-65, and `Λ_r` as
arithmetic on all rows. Draws are exact. No claim here
multiplies over releases (Lemma 10) or prices the abort at `ℬ` in a game, and no game reads these claims.

**Against proofs/glaze-counted.md.** On the rows 171 to 178 the proof reads `ℬ` at the moment of order 48, so `p_ℬ` is `2⁻¹⁹⁵`, as in the joined form, where Table 3 has
`2⁻²³⁹` and less. On row 178 the ripple is `2^-25.69`, where that table has
`2^-25.7`. The event `ℬ` reads the nonces of all honest signers at one challenge, where that file reads one signer. On the rows 181 to 186 neither `ε` nor `p_ℬ` has a proof here. -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Common hiding Vec
open Classical JointTest Real
open Finset hiding image
open scoped ENNReal

/-- `Λ_r/Q_r`, the price of one release at the order `α`. -/
def price (α ε β p ϖ : ℝ) (h : ℕ) : ℝ := p + (1 + 1.01 * β) ^ α * (0.501 * α * ε ^ 2 + ϖ * h * 2⁻¹ ^ 77)
/-- **The step by Taylor's theorem.** `Ξ` and `τ` are the weights `Ξ̃` and `τ̃` of the proof, with its bounds as premises. -/
def Moment : Prop := ∀ (Y : Type) (Q : PMF Y) (Ξ τ : Y → ℝ) (α ε β p ϖ : ℝ) (h : ℕ), 2 ≤ α → α ≤ 2 ^ 14 → 0 ≤ β → β ≤ 2⁻¹ ^ 10 → 0 ≤ p → 0 ≤ ϖ → h ≤ 128 →
  (∀ y, |Ξ y - 1| ≤ 1.01 * β) → mean Q (.ofReal <| Ξ ·) ≤ .ofReal (1 + p) → mean Q (fun y => .ofReal ((Ξ y - 1) ^ 2)) ≤ .ofReal (1.001 * ε ^ 2) →
  (∀ y, 0 ≤ τ y ∧ τ y ≤ h * 2 ^ (-67.8 : ℝ)) → mean Q (.ofReal <| τ ·) ≤ .ofReal (0.999 * ϖ * h * 2⁻¹ ^ 77) →
  mean Q (fun y => .ofReal ((Ξ y * (1 + τ y)) ^ α)) ≤ .ofReal (exp (α * price α ε β p ϖ h))
/-- **From the ripple to the weight.** The uncut masses `R` lie within `1 + δ` of `K (1 + e) Q`, the ripple `e` has the mean square `ε²` and passes `β` with the chance `p`, and the cut masses `R'` pass `R` by a part `X` of small
mass. Where the ripple stays within `β`, `R'` is then a multiple of `Q`, up to a weight with this moment. The proof in proofs/glaze-counted.md has `1 + δ =
e_s^(2 h)` with `h ≤ 9` and `ε ≥ 2⁻⁹⁰`, and 1.05 times a density of 2.8 or 7.5 in the place of `0.99 ϖ`. -/
def Weighs : Prop := ∀ (Y : Type) (Q : PMF Y) (R R' X : Y → ℝ≥0∞) (e : Y → ℝ) (K α ε β δ p ϖ : ℝ) (h : ℕ), 0 < K → 2 ≤ α → α ≤ 2 ^ 14 → 0 < ε → ε ≤ β / 200 → β ≤ 2⁻¹ ^ 10 →
  0 ≤ δ → δ ≤ ε / 10 ^ 4 → 0 ≤ p → 0 ≤ ϖ → h ≤ 128 →
  (∀ y, -1 ≤ e y ∧ R y ≤ .ofReal (1 + δ) * (.ofReal (K * (1 + e y)) * Q y) ∧ .ofReal (K * (1 + e y)) * Q y ≤ .ofReal (1 + δ) * R y) →
  mean Q (fun y => .ofReal (e y ^ 2)) ≤ .ofReal (ε ^ 2) → mean Q (fun y => ind (β < |e y|)) ≤ .ofReal p →
  (∀ y, R' y ≤ .ofReal (1 + h * 2 ^ (-67.8 : ℝ)) * R y ∧ R' y ≤ R y + X y) → ∑' y, X y ≤ .ofReal (K * (0.99 * ϖ * h * 2⁻¹ ^ 77)) →
  ∃ Ξ : Y → ℝ≥0∞, mean Q (Ξ · ^ α) ≤ .ofReal (exp (α * price α ε β p ϖ h)) ∧ ∀ y, |e y| ≤ β → R' y ≤ (∑' z, R z) * Q y * Ξ y

/-- `ε` as Table 3 prints it, but for row 178, `ϖ` by the comb, and the price at `β_r = 2⁻¹⁸`. -/
def Record.ε (x : Record) : ℝ := 2 ^ (-(10 * x.printed.ε - if x.size.number = 178 then 1 else 0 : ℕ) / 100 : ℝ)
def Record.price (x : Record) (α : ℝ) : ℝ := Counted.price α x.ε (2⁻¹ ^ 18) (2⁻¹ ^ 195) (if x.extra.comb = 128 then 3 else 8) (min x.key.T x.key.m)
/-- **Lemma B3 on the rows 171 to 178.** Under a matrix with even cosets, for rests that pass the widened check and each count of honest signers, a pass is a
rejection step off a set `B` of nonces of chance
`2⁻¹⁹⁵`, up to a weight with this moment. It has the form of `Line.Releases`, with this price. -/
def Rippled : Prop := ∀ z ∈ table, z.wide → let L := z.line; ∀ (R : Rotation) (ι : Type) [Fintype ι] (A : Mat) (x : ι → Pair) κ (w : ι → Twist R) c (α : ℝ),
  Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A → (∀ i, L.Passes (x i) (κ i)) → 1 ≤ Fintype.card ι → Fintype.card ι ≤ L.m → Fit c → 2 ≤ α → α ≤ 2 ^ 14 →
  let Q (u : ι → Common.Vec 6 Fq) : PMF (ι → Pair) := indep fun i => given (around L.dev L.devZero (-shifted c ((L.D : ℝ)⁻¹ • real (x i)))) (image A · = u i)
  let flat (u : ι → Common.Vec 6 Fq) : ℝ≥0∞ := .ofReal es ^ Fintype.card ι * ∏ i, inside (u i)
  ∃ (Ξ : (ι → Pair) → ℤ → ℝ≥0∞) (B : (ι → Pair) → Prop), (∀ u v, mean (Q u) (Ξ · v ^ α) ≤ .ofReal (exp (α * z.price α))) ∧
    (∀ y v, ¬ B y → let u i := image A (y i); jointly L A x κ w c (y, v, true) ≤ flat u * top L (Fintype.card ι) v * Q u y * Ξ y v) ∧
    ∀ u, mean (jointly L A x κ w c) (fun y => ind (B y.1 ∧ ∀ i, image A (y.1 i) = u i)) ≤ flat u * .ofReal (2⁻¹ ^ 195)
/-- **`Λ_r` at the order `2¹⁴`** is at most the figure of Table 3 on each row, at the printed `ε` (`2^-25.69` on row 178) and `p_ℬ = 2⁻¹⁹⁵`. On row 183 this
`ε`, which is rounded up, adds `10⁻⁴`.
Neither `ε` nor `p_ℬ` has a proof on the rows 181 to 186. Also `2⁻⁹⁰ ≤ ε ≤ β_r/200`.
**Control.** At `2⁶⁴` releases the ripple costs over 0.5 nat. -/
def Losses : Prop := ∀ x ∈ table, x.Qr * x.price (2 ^ 14) ≤ x.printed.Λ / 1000 + (if x.size.number = 183 then 1 / 10 ^ 4 else 0) ∧
  2⁻¹ ^ 90 ≤ x.ε ∧ x.ε ≤ 2⁻¹ ^ 18 / 200 ∧ 0.5 < 2 ^ 64 * x.price (2 ^ 14)
/-- **The premises of `Rippled` are met**: a matrix has even cosets, a challenge is admissible, and on each row the rest zero passes the widened check. Follow gives the `b` that this check reads. -/
def RippleMet : Prop := (∃ A : Mat, Smoothing.Even (2⁻¹ ^ 110) (√32 * 1183) 1183 A) ∧ (∃ c, Fit c) ∧ ∀ z ∈ table, z.wide → (∃ κ, z.line.Passes 0 κ) ∧ z.line.b = z.printed.b
/-- **Control.** With no term in `ε` the step by Taylor's theorem fails, for a weight that takes two values. -/
def RippleCounts : Prop := ∃ (Q : PMF Bool) (Ξ : Bool → ℝ), (∀ y, |Ξ y - 1| ≤ 1.01 * 2⁻¹ ^ 18) ∧ mean Q (.ofReal <| Ξ ·) ≤ 1 ∧ .ofReal (exp (2 * price 2 0 (2⁻¹ ^ 18) 0 0 1)) < mean Q fun y => .ofReal (Ξ y ^ (2 : ℝ))

end Glaze.Game.Joined.Counted
