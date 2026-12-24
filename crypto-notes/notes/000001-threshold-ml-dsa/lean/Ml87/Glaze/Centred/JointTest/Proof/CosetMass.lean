import Ml87.Glaze.Centred.JointTest.Statement.Core
import Ml87.Glaze.Common.Smoothing.Proof.Image
import Ml87.Glaze.Common.Tools.GaussConv
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.Centred.JointTest.Proof.CosetMass` at the constants of ML-DSA-87.
/-! # Gaussians on cosets, by their densities -/
noncomputable section
namespace JointTest.Proof
open Common Classical Real
open Common.Smoothing (density Even cosetMass)
open Finset hiding image
open scoped ENNReal

theorem density_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < density s t := by unfold density; positivity
/-- Independent Gaussian coefficients around `u`, with a deviation for each place. -/
def spread (τ u : RealPair) : PMF Pair := indep₂ (fun i => gauss (τ.1 i) (u.1 i)) fun i => gauss (τ.2 i) (u.2 i)
/-- The deviations of a nonce at each place. -/
def three (σ : ℝ × ℝ) (σ₀ : ℝ) : RealPair := (fun _ => σ.1, fun i => if i.val < 256 then σ₀ else σ.2)
theorem around_eq (σ σ₀ u) : around σ σ₀ u = spread (three σ σ₀) u := rfl
theorem three_smul (h : ℝ) (σ : ℝ × ℝ) (σ₀ : ℝ) : three (h * σ.1, h * σ.2) (h * σ₀) = h • three σ σ₀ :=
  Prod.ext rfl (funext fun _ => (mul_ite ..).symm)
/-- The deviations are at least `s1` on the first part and `s2` on the second. -/
def Above (s1 s2 : ℝ) (τ : RealPair) : Prop := (∀ i, s1 ≤ τ.1 i) ∧ ∀ i, s2 ≤ τ.2 i
theorem above_three {σ : ℝ × ℝ} {σ₀ : ℝ} (h : σ.2 ≤ σ₀) : Above σ.1 σ.2 (three σ σ₀) :=
  ⟨fun _ => le_rfl, fun i => by simp only [three]; split_ifs; exacts [h, le_rfl]⟩
/-- All deviations are positive. -/
def Wide (τ : RealPair) : Prop := (∀ i, 0 < τ.1 i) ∧ ∀ i, 0 < τ.2 i
theorem Above.wide {s1 s2 τ} (h : Above s1 s2 τ) (p1 : 0 < s1) (p2 : 0 < s2) : Wide τ :=
  ⟨fun i => p1.trans_le (h.1 i), fun i => p2.trans_le (h.2 i)⟩
/-- The product of normal densities. -/
def densR (τ u : RealPair) (y : Pair) : ℝ := (∏ i, density (τ.1 i) (y.1 i - u.1 i)) * ∏ i, density (τ.2 i) (y.2 i - u.2 i)
theorem densR_pos {τ : RealPair} (t : Wide τ) (u : RealPair) (y : Pair) : 0 < densR τ u y :=
  mul_pos (prod_pos fun _ _ => density_pos (t.1 _) _) (prod_pos fun _ _ => density_pos (t.2 _) _)
attribute [local instance 2000] Classical.propDecidable in
/-- The same on one coset, and zero off it. -/
def dens (A : Mat) (τ u : RealPair) (w : Common.Vec 8 Fq) (y : Pair) : ℝ≥0∞ :=
  if image A y = w then .ofReal (densR τ u y) else 0
/-- The mass of a coset. -/
def mass (A : Mat) (τ u : RealPair) (w : Common.Vec 8 Fq) : ℝ≥0∞ := ∑' y, dens A τ u w y

attribute [local instance 2000] Classical.propDecidable in
theorem mass_band {η s1 s2 : ℝ} {A : Mat} (h1 : η < 1) (p1 : 0 < s1) (p2 : 0 < s2) (even : Even η s1 s2 A) {τ : RealPair}
    (t : Above s1 s2 τ) (u : RealPair) (w : Common.Vec 8 Fq) :
    .ofReal ((1 - η) / (q : ℝ) ^ 2048) ≤ mass A τ u w ∧ mass A τ u w ≤ .ofReal ((1 + η) / (q : ℝ) ^ 2048) := by
  have K : (0 : ℝ) < (q : ℝ) ^ 2048 := pow_pos (by norm_num [q]) _
  have b := abs_le.1 (even τ u t.1 t.2 w)
  set f : Pair → ℝ := fun y => if image A y = w then densR τ u y else 0 with hf
  have e0 : cosetMass A τ u w = ∑' y, f y := by
    rw [cosetMass]
    refine tsum_congr fun y => ?_
    by_cases c : image A y = w
    · rw [hf]; simp only [if_pos c]; rfl
    · rw [hf]; simp only [if_neg c]
  have f0 : ∀ y, 0 ≤ f y := fun y => by
    rw [hf]; simp only []; split_ifs; exacts [(densR_pos (t.wide p1 p2) u y).le, le_rfl]
  rw [e0] at b
  have s : Summable f := by
    by_contra c
    rw [tsum_eq_zero_of_not_summable c] at b
    linarith [b.1]
  have e2 : mass A τ u w = .ofReal (∑' y, f y) := by
    rw [ENNReal.ofReal_tsum_of_nonneg f0 s]
    exact tsum_congr fun y => by rw [hf, dens]; simp only [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  rw [e2]
  generalize (q : ℝ) ^ 2048 = k at *
  constructor <;> refine ENNReal.ofReal_le_ofReal ?_
  · rw [div_le_iff₀ K]; linarith [b.1]
  · rw [le_div_iff₀ K]; linarith [b.2]

theorem prod_gauss {n : ℕ} {s : Fin n → ℝ} (hs : ∀ i, 0 < s i) (u : Fin n → ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ,
    ∏ i, gauss (s i) (u i) (x i) = .ofReal ((∏ i, density (s i) (x i - u i)) * C) := by
  have p (i) : 0 < s i * √(2 * π) / Gauss.theta (s i) (u i) := div_pos (mul_pos (hs i) (by positivity)) (Gauss.theta_pos (hs i) _)
  refine ⟨∏ i, s i * √(2 * π) / Gauss.theta (s i) (u i), prod_pos fun i _ => p i, fun x => ?_⟩
  rw [← prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ => (mul_pos (density_pos (hs i) _) (p i)).le]
  refine prod_congr rfl fun i _ => ?_
  have := (hs i).ne'
  rw [Gauss.gauss_apply this, density, Gauss.rho]
  congr 1
  field_simp
theorem spread_apply {τ : RealPair} (t : Wide τ) (u : RealPair) : ∃ C : ℝ, 0 < C ∧ ∀ y,
    spread τ u y = .ofReal (densR τ u y) * .ofReal C := by
  obtain ⟨C1, p1, e1⟩ := prod_gauss t.1 u.1
  obtain ⟨C2, p2, e2⟩ := prod_gauss t.2 u.2
  refine ⟨C1 * C2, mul_pos p1 p2, fun y => ?_⟩
  rw [spread, Gauss.indep₂_apply, e1, e2, ← ENNReal.ofReal_mul (mul_pos (prod_pos fun _ _ => density_pos (t.1 _) _) p1).le,
    ← ENNReal.ofReal_mul (densR_pos t u y).le, densR, mul_mul_mul_comm]

theorem given_of_weights {β : Type} {p : PMF β} {f : β → ℝ≥0∞} {C : ℝ≥0∞} (c0 : C ≠ 0) (c1 : C ≠ ⊤) (h : ∀ x, p x = f x * C)
    (test : β → Prop) (m : (∑' x, if test x then f x else 0) ≠ 0) (x : β) :
    given p test x = (if test x then f x else 0) * (∑' x, if test x then f x else 0)⁻¹ := by
  have e : p.toOuterMeasure {x | test x} = (∑' x, if test x then f x else 0) * C := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun y => by rw [Set.indicator_apply, h]; by_cases c : test y <;> simp [c]
  rw [given_apply (e ▸ mul_ne_zero m c0), e, ENNReal.mul_inv (.inl m) (.inr c0), h]
  split_ifs
  · rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel c0 c1, mul_one]
  · simp
theorem given_spread {A : Mat} {τ : RealPair} (t : Wide τ) (u : RealPair) (w : Common.Vec 8 Fq)
    (m : mass A τ u w ≠ 0) (y : Pair) : given (spread τ u) (image A · = w) y = dens A τ u w y * (mass A τ u w)⁻¹ := by
  obtain ⟨C, p, e⟩ := spread_apply t u
  exact given_of_weights (ENNReal.ofReal_pos.2 p).ne' ENNReal.ofReal_ne_top e (image A · = w) m y

/-- Two normal densities split into the density of the sum and that of one summand. -/
theorem density_mul {a b c v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h2 : c ^ 2 = a ^ 2 + b ^ 2) (hv : v * c = a * b)
    (x y : ℝ) : density a (x - y) * density b y = density c x * density v (y - b ^ 2 * x / c ^ 2) := by
  have hv' : v = a * b / c := by rw [← hv]; field_simp
  have h3 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  unfold density
  rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add]
  congr 1
  · congr 1; rw [hv', div_pow, h2]; field_simp; ring
  · linear_combination (-(√(2 * π) * √(2 * π))) * hv
theorem prod_density_mul {n : ℕ} {a b c v : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i)
    (h2 : ∀ i, c i ^ 2 = a i ^ 2 + b i ^ 2 ∧ v i * c i = a i * b i) (u u' : Fin n → ℝ) (z y : Fin n → ℤ) :
    (∏ i, density (a i) ((z - y) i - u i)) * ∏ i, density (b i) (y i - u' i) = (∏ i, density (c i) (z i - (u + u') i)) *
      ∏ i, density (v i) (y i - (u' i + b i ^ 2 * (z i - (u + u') i) / c i ^ 2)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have := density_mul (ha i) (hb i) (hc i) (h2 i).1 (h2 i).2 (z i - (u + u') i) (y i - u' i)
  rw [show (((z - y) i : ℤ) : ℝ) - u i = z i - (u + u') i - (y i - u' i) by simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring,
    this, sub_sub]

/-- If the ratio of two distributions is a constant times a value in a band, it is at most the width of the band. -/
theorem ratioLe_band {β : Type} {p g : PMF β} {K lo hi : ℝ≥0∞} {t : β → ℝ≥0∞} (l0 : lo ≠ 0) (l1 : lo ≠ ⊤)
    (ht : ∀ z, lo ≤ t z ∧ t z ≤ hi) (h : ∀ z, p z = K * t z * g z) : RatioLe (hi / lo) p g := fun z => by
  have s : ∑' z, K * lo * g z ≤ ∑' z, p z := ENNReal.tsum_le_tsum fun z => by rw [h]; gcongr; exact (ht z).1
  rw [ENNReal.tsum_mul_left, p.tsum_coe, g.tsum_coe, mul_one] at s
  calc p z ≤ K * hi * g z := by rw [h]; gcongr; exact (ht z).2
    _ = K * lo * (hi / lo) * g z := by rw [mul_assoc K lo, ENNReal.mul_div_cancel l0 l1]
    _ ≤ 1 * (hi / lo) * g z := by gcongr
    _ = _ := by rw [one_mul]

/-- One step: a sum of two draws on cosets against one draw on the summed coset. -/
theorem coset_conv {η s1 s2 : ℝ} {A : Mat} (h1 : η < 1) (p1 : 0 < s1) (p2 : 0 < s2) (even : Even η s1 s2 A) {a b c v : RealPair}
    (ha : Above s1 s2 a) (hb : Above s1 s2 b) (hc : Above s1 s2 c) (hv : Above s1 s2 v)
    (e1 : ∀ i, c.1 i ^ 2 = a.1 i ^ 2 + b.1 i ^ 2 ∧ v.1 i * c.1 i = a.1 i * b.1 i) (e2 : ∀ i, c.2 i ^ 2 = a.2 i ^ 2 + b.2 i ^ 2 ∧ v.2 i * c.2 i = a.2 i * b.2 i)
    (u u' : RealPair) (w w' : Common.Vec 8 Fq) :
    RatioLe (.ofReal (smoothFactor η)) (conv (given (spread a u) (image A · = w)) (given (spread b u') (image A · = w')))
      (given (spread c (u + u')) (image A · = w + w')) := by
  have K : (0 : ℝ) < (q : ℝ) ^ 2048 := pow_pos (by norm_num [q]) _
  have lo : 0 < (1 - η) / (q : ℝ) ^ 2048 := div_pos (by linarith) K
  have band {τ : RealPair} (h : Above s1 s2 τ) := mass_band h1 p1 p2 even h
  have m0 {τ : RealPair} (h : Above s1 s2 τ) u w : mass A τ u w ≠ 0 := ((ENNReal.ofReal_pos.2 lo).trans_le (band h u w).1).ne'
  have m1 {τ : RealPair} (h : Above s1 s2 τ) u w : mass A τ u w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (band h u w).2
  have ap {τ : RealPair} (h : Above s1 s2 τ) u w := given_spread (h.wide p1 p2) u w (m0 h u w)
  let m (z : Pair) : RealPair := (fun i => u'.1 i + b.1 i ^ 2 * (z.1 i - (u.1 + u'.1) i) / c.1 i ^ 2,
    fun i => u'.2 i + b.2 i ^ 2 * (z.2 i - (u.2 + u'.2) i) / c.2 i ^ 2)
  have split (z y : Pair) : dens A a u w (z - y) * dens A b u' w' y = dens A c (u + u') (w + w') z * dens A v (m z) w' y := by
    unfold dens
    by_cases c' : image A y = w'
    · have i : image A (z - y) = w ↔ image A z = w + w' := by rw [image_sub, c', sub_eq_iff_eq_add]
      by_cases cz : image A z = w + w'
      · rw [if_pos cz, if_pos (i.2 cz), if_pos c', if_pos c', ← ENNReal.ofReal_mul (densR_pos (ha.wide p1 p2) _ _).le,
          ← ENNReal.ofReal_mul (densR_pos (hc.wide p1 p2) _ _).le]
        unfold densR
        rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ i, density (c.1 i) _)]
        exact congrArg _ (congrArg₂ (· * ·)
          (prod_density_mul (ha.wide p1 p2).1 (hb.wide p1 p2).1 (hc.wide p1 p2).1 e1 u.1 u'.1 z.1 y.1)
          (prod_density_mul (ha.wide p1 p2).2 (hb.wide p1 p2).2 (hc.wide p1 p2).2 e2 u.2 u'.2 z.2 y.2))
      · rw [if_neg cz, if_neg (mt i.1 cz), zero_mul, zero_mul]
    · rw [if_neg c', if_neg c', mul_zero, mul_zero]
  have := ratioLe_band (p := conv (given (spread a u) (image A · = w)) (given (spread b u') (image A · = w')))
    (g := given (spread c (u + u')) (image A · = w + w'))
    (K := (mass A a u w)⁻¹ * (mass A b u' w')⁻¹ * mass A c (u + u') (w + w')) (ENNReal.ofReal_pos.2 lo).ne' ENNReal.ofReal_ne_top
    (fun z => band hv (m z) w') fun z => by
      rw [Gauss.conv_apply, ap hc]
      simp only [ap ha, ap hb]
      rw [tsum_congr fun y => mul_mul_mul_comm _ _ _ _, ENNReal.tsum_mul_right, tsum_congr (split z), ENNReal.tsum_mul_left, ← mass]
      calc _ = (mass A a u w)⁻¹ * (mass A b u' w')⁻¹ * mass A v (m z) w' * dens A c (u + u') (w + w') z *
          (mass A c (u + u') (w + w') * (mass A c (u + u') (w + w'))⁻¹) := by
            rw [ENNReal.mul_inv_cancel (m0 hc _ _) (m1 hc _ _)]; ring
        _ = _ := by ring
  rwa [← ENNReal.ofReal_div_of_pos lo, div_div_div_cancel_right₀ K.ne'] at this
end JointTest.Proof
