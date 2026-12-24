import Ogive.Proof.Attempt.Points
import Rime.Proof.Figures.Smooth
import Rime.Proof.Lemmas.Gaussian.HintSplitCos
import Rime.Proof.Lemmas.Gaussian.HintTheta
import RimeCapped.Proof.Basics
/-! # Gaussian sums over cosets and over the grid, and the law of an exact nonce -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide Good ec eps onCoset RealPair ix abar vq)
open Rime.Lemmas.Ring (blk)
variable {β : Type} {ρ : Row} {A : Mat} {h V : ℕ}

theorem ind_mul (E : Prop) [Decidable E] (a : ℝ≥0∞) : ind E * a = if E then a else 0 := by
  by_cases h : E <;> simp [ind, h]
/-- A law in proportion to f, given an event. -/
theorem given_prop {p : PMF β} {f : β → ℝ≥0∞} {c : ℝ≥0∞} (e : ∀ x, p x = c * f x) {E : β → Prop} (hE : ∃ x, E x ∧ p x ≠ 0) :
    (∀ x, given p E x = ind (E x) * f x * (∑' y, ind (E y) * f y)⁻¹) ∧ (∑' y, ind (E y) * f y) ≠ 0 ∧ (∑' y, ind (E y) * f y) ≠ ⊤ := by
  obtain ⟨x₀, -⟩ := id hE
  have : Inhabited β := ⟨x₀⟩
  obtain ⟨a, b, d⟩ := Rime.Constants.eq_wP (p := given p E) (f := fun x => ind (E x) * f x)
    (c := (∑' y, if E y then p y else 0)⁻¹ * c) fun x => by
      rw [Rime.Constants.given_apply hE, mul_assoc, ind_mul]; split_ifs <;> simp [e]
  exact ⟨fun x => by rw [a, Rime.Constants.wP_apply b d], b, d⟩

theorem wide_eq (h V : ℕ) (m : RealPair) : wide h V m = Rime.Constants.gaussAt √(h * (32 * V) : ℝ) √(h * V : ℝ) m := rfl
theorem bell_eq (h V : ℕ) (m : RealPair) (y : Pair) : bell h V m y =
    Rime.Lemmas.Hybrids.Nd (blk 6 5 √(h * (32 * V) : ℝ) √(h * V : ℝ)) fun i => ((ix y i : ℤ) : ℝ) - ix m i := rfl
theorem sig_pos (hh : 0 < h) (hV : 0 < V) (i) : 0 < blk 6 5 √(h * (32 * V) : ℝ) √(h * V : ℝ) i :=
  Rime.Lemmas.Ring.blk_pos (Rime.Constants.width_pos hh hV).1 (Rime.Constants.width_pos hh hV).2 i
theorem bell_pos (hh : 0 < h) (hV : 0 < V) (m y) : 0 < bell h V m y :=
  mul_pos (prod_pos fun i _ => inv_pos.2 (mul_pos (sig_pos hh hV i) (by positivity))) (exp_pos _)
theorem wide_prop (hh : 0 < h) (hV : 0 < V) (m : RealPair) : ∃ c : ℝ≥0∞, ∀ y, wide h V m y = c * .ofReal (bell h V m y) := by
  obtain ⟨p₁, p₂⟩ := Rime.Constants.width_pos hh hV
  obtain ⟨c, e⟩ := Rime.Constants.gaussAt_prop p₁ p₂ m
  have P0 : 0 < ∏ i, (blk 6 5 √(h * (32 * V) : ℝ) √(h * V : ℝ) i * √(2 * π))⁻¹ :=
    prod_pos fun i _ => inv_pos.2 (mul_pos (sig_pos hh hV i) (by positivity))
  refine ⟨c * .ofReal (∏ i, (blk 6 5 √(h * (32 * V) : ℝ) √(h * V : ℝ) i * √(2 * π))⁻¹)⁻¹, fun y => ?_⟩
  rw [wide_eq, e, mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 P0).le, bell_eq, Rime.Lemmas.Hybrids.Nd, inv_mul_cancel_left₀ P0.ne',
    Rime.Constants.weight]
theorem wide_apply_ne_zero (hh : 0 < h) (hV : 0 < V) (m y) : wide h V m y ≠ 0 := by
  rw [wide_eq]; exact Rime.Constants.gaussAt_ne_zero (Rime.Constants.width_pos hh hV).1 (Rime.Constants.width_pos hh hV).2 m y

/-- The sum of the density over the coset of w. -/
def cosetSum (A : Mat) (h V : ℕ) (m : RealPair) (w : Vec 6 Fq) : ℝ≥0∞ := ∑' y, ind (image A y = w) * .ofReal (bell h V m y)
/-- The bounds on a coset sum. -/
def low : ℝ≥0∞ := .ofReal ((1 - eps) / q ^ 1536)
def high : ℝ≥0∞ := .ofReal ((1 + eps) / q ^ 1536)
theorem eps_lt : eps < 1 := Rime.Constants.eps_le_third.trans_lt (by norm_num)
theorem qpow_pos : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos (by norm_num [q]) _
theorem high_eq : high = .ofReal ec * low := by
  have := eps_lt; have := Rime.Constants.eps_nonneg
  rw [high, low, ← ENNReal.ofReal_mul (by unfold ec; positivity), ec, ← mul_div_assoc, div_mul_cancel₀ _ (by linarith)]
theorem low_ne_zero : low ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos (sub_pos.2 eps_lt) qpow_pos)).ne'
theorem inv_low : low⁻¹ = .ofReal (q ^ 1536 / (1 - eps)) := by
  rw [low, ← ENNReal.ofReal_inv_of_pos (div_pos (sub_pos.2 eps_lt) qpow_pos), inv_div]
theorem card_vq [Fintype (Rime.Lemmas.Ring.Vq 6)] : ((Fintype.card (Rime.Lemmas.Ring.Vq 6) : ℕ) : ℝ) = q ^ 1536 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_zmod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_pow]
attribute [local instance 2000] Classical.propDecidable in
theorem cosetSum_mem (hA : Good A) (hh : 1 ≤ h) (hV : 1183 ^ 2 ≤ V) (m w) : low ≤ cosetSum A h V m w ∧ cosetSum A h V m w ≤ high := by
  have wd := Rime.Constants.widths_le hh hV
  have hσ := sig_pos hh (lt_of_lt_of_le (by norm_num) hV)
  have := (Rime.Lemmas.GaussianHints.smoothA_holds _ _ (abar A) _ eps
    (Matrix.diagonal fun i => blk 6 5 √(h * (32 * V) : ℝ) √(h * V : ℝ) i ^ 2) (ix m) (Rime.Lemmas.Ring.Abar_surjective _)
    (fun i => (wd i).1) Rime.Constants.eps_nonneg hA ?_).1 (vq w)
  · simp only [Rime.Lemmas.GaussianHints.SplitCos.pdfM_diag hσ, card_vq] at this
    rw [← Rime.Constants.tsum_coset] at this
    simp only [cosetSum, bell_eq, low, high, ind_mul]
    exact ⟨this.1, this.2⟩
  · rw [Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal fun i => sub_nonneg.2 (pow_le_pow_left₀ (wd i).1.le (wd i).2 2)
theorem onCoset_apply (hh : 0 < h) (hV : 0 < V) (m w) : (∀ y, onCoset A (wide h V m) w y =
    ind (image A y = w) * .ofReal (bell h V m y) * (cosetSum A h V m w)⁻¹) ∧ cosetSum A h V m w ≠ 0 ∧ cosetSum A h V m w ≠ ⊤ := by
  obtain ⟨c, e⟩ := wide_prop hh hV m
  obtain ⟨x, hx⟩ := image_surjective A w
  unfold onCoset cosetSum
  exact given_prop e (E := (image A · = w)) ⟨x, hx, wide_apply_ne_zero hh hV m x⟩

/-- The sum of the density over all vectors whose image less t lies on the grid. -/
def gridSum (ρ : Row) (A : Mat) (h : ℕ) (m : RealPair) (t : Vec 6 Fq) : ℝ≥0∞ :=
  ∑' y, ind (ρ.OnGrid (image A y - t)) * .ofReal (bell h ρ.V m y)
theorem grid_iff (G : ρ.Gridded) (y : Pair) (t) (v : ρ.Value) :
    image A y = ρ.point v + t ↔ ρ.OnGrid (image A y - t) ∧ ρ.value (image A y - t) = v := by
  rw [← Row.eq_point_iff G, sub_eq_iff_eq_add]
theorem gridSum_eq (G : ρ.Gridded) (m t) : gridSum ρ A h m t = ∑ v : ρ.Value, cosetSum A h ρ.V m (ρ.point v + t) := by
  unfold gridSum cosetSum
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine tsum_congr fun y => ?_
  simp only [grid_iff G, ind_and, mul_assoc, ← mul_sum, ← sum_mul]
  rw [sum_eq_single (ρ.value (image A y - t)) (fun v _ ne => ind_neg ne.symm) (fun n => absurd (mem_univ _) n), ind_pos rfl, one_mul]
theorem gridSum_mem (G : ρ.Gridded) (hA : Good A) (hh : 1 ≤ h) (hV : 1183 ^ 2 ≤ ρ.V) (m t) :
    Fintype.card ρ.Value * low ≤ gridSum ρ A h m t ∧ gridSum ρ A h m t ≤ Fintype.card ρ.Value * high := by
  rw [gridSum_eq G, ← nsmul_eq_mul, ← nsmul_eq_mul]
  exact ⟨card_nsmul_le_sum _ _ _ fun v _ => (cosetSum_mem hA hh hV _ _).1, sum_le_card_nsmul _ _ _ fun v _ => (cosetSum_mem hA hh hV _ _).2⟩
/-- The Gaussian given that its image less t lies on the grid. -/
theorem onGrid_apply (G : ρ.Gridded) (hh : 0 < h) (hV : 0 < ρ.V) (m t) : (∀ y, given (wide h ρ.V m) (fun z => ρ.OnGrid (image A z - t)) y =
    ind (ρ.OnGrid (image A y - t)) * .ofReal (bell h ρ.V m y) * (gridSum ρ A h m t)⁻¹) ∧
      gridSum ρ A h m t ≠ 0 ∧ gridSum ρ A h m t ≠ ⊤ := by
  obtain ⟨c, e⟩ := wide_prop hh hV m
  obtain ⟨x, hx⟩ := image_surjective A (ρ.point 0 + t)
  exact given_prop e (E := fun z => ρ.OnGrid (image A z - t)) ⟨x, ((grid_iff G x t 0).1 hx).1, wide_apply_ne_zero hh hV m x⟩
/-- The mass of a value. -/
theorem value_apply (G : ρ.Gridded) (hh : 0 < h) (hV : 0 < ρ.V) (m t) (v : ρ.Value) :
    ((fun z => ρ.value (image A z - t)) <$> given (wide h ρ.V m) fun z => ρ.OnGrid (image A z - t)) v =
      cosetSum A h ρ.V m (ρ.point v + t) * (gridSum ρ A h m t)⁻¹ := by
  rw [RimeCapped.map_apply', mean, cosetSum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [(onGrid_apply G hh hV m t).1, grid_iff G, ind_and]; ring
theorem exactNonce_eq (ρ : Row) (A : Mat) : ρ.exactNonce A = given (wide 1 ρ.V 0) fun z => ρ.OnGrid (image A z - 0) := by
  simp only [sub_zero]; rfl
theorem card_ne : (Fintype.card ρ.Value : ℝ≥0∞) ≠ 0 ∧ (Fintype.card ρ.Value : ℝ≥0∞) ≠ ⊤ :=
  ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero, ENNReal.natCast_ne_top _⟩

theorem nonceMass : NonceMass := fun ρ A y hV G hA => by
  have V0 : 0 < ρ.V := lt_trans (by norm_num) hV
  have e := (onGrid_apply (A := A) G one_pos V0 0 0).1 y
  rw [← exactNonce_eq, sub_zero] at e
  refine ⟨fun n => by_contra fun c => n (by rw [e, ind_neg c, zero_mul, zero_mul]), ?_⟩
  rw [e, mul_assoc (ENNReal.ofReal _), ← inv_low, ← ENNReal.mul_inv (.inl card_ne.1) (.inl card_ne.2)]
  exact mul_le_mul' (mul_le_of_le_one_left' (ind_le_one _)) (ENNReal.inv_le_inv.2 (gridSum_mem G hA le_rfl hV.le 0 0).1)
theorem splits : Splits := fun ρ A hV G => by
  refine PMF.ext fun ⟨v, y⟩ => ?_
  have a := (onGrid_apply (A := A) G one_pos hV 0 0).1 y
  have b := value_apply (A := A) G one_pos hV 0 0 v
  obtain ⟨c, c0, c1⟩ := onCoset_apply (A := A) one_pos hV 0 (ρ.point v)
  rw [← exactNonce_eq] at a b
  simp only [sub_zero, add_zero] at a b
  have l : ((fun y => (ρ.value (image A y), y)) <$> ρ.exactNonce A) (v, y) = ρ.exactNonce A y * ind (ρ.value (image A y) = v) := by
    rw [RimeCapped.map_apply', mean, tsum_eq_single y fun y' ne => by rw [ind_neg fun e => ne (Prod.mk.inj e).2, mul_zero]]
    exact congrArg _ (ind_congr (by simp))
  refine l.trans (Eq.trans ?_ (Rime.Constants.bind_pair_apply (ρ.valueLaw A) (fun v => onCoset A (wide 1 ρ.V 0) (ρ.point v)) v y).symm)
  rw [Row.valueLaw, b, c, a, Row.eq_point_iff G, ind_and]
  exact ((mul_one _).symm.trans (congrArg _ (ENNReal.mul_inv_cancel c0 c1).symm)).trans (by ring)
end Ogive
