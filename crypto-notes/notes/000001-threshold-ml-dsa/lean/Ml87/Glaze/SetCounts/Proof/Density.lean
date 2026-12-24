import Ml87.Glaze.SetCounts.Statement.Slots
import Ml87.Glaze.Centred.JointTest.Proof.CosetMass
import Ml87.Glaze.Common.Tools.GaussConv
-- A copy of `Glaze.SetCounts.Proof.Density` at the constants of ML-DSA-87.
/-! # Densities on cosets, and a sum of nonces on their cosets -/
set_option maxRecDepth 2000
set_option linter.unusedSectionVars false
noncomputable section
namespace SetCounts
open Common Common.Gauss Finset Function Classical Real
open JointTest.Proof (given_of_weights ratioLe_band)
open scoped ENNReal
variable {n : ℕ} {W : Type} [AddCommGroup W] [Fintype W] {F : Frame n W}

def dens (v x : ℝ) : ℝ := exp (-x ^ 2 / (2 * v)) / √(2 * π * v)
theorem dens_nonneg (v x : ℝ) : 0 ≤ dens v x := by unfold dens; positivity
theorem phi1_sqrt {a : ℝ} (ha : 0 < a) (x : ℝ) : phi1 √a x = dens a x := by
  rw [phi1, rho, dens, sq_sqrt ha.le, ← sqrt_mul ha.le, mul_comm a]
/-- Completing the square in one coordinate. -/
theorem dens_mul {D v : ℝ} (hD : 0 < D) (hv : D < v) (m u y : ℝ) :
    dens D (y - m) * dens (v - D) (u - y) = dens v (u - m) * dens (D * (v - D) / v) (y - (m + D / v * (u - m))) := by
  have h1 : 0 < v - D := sub_pos.2 hv
  have h2 : 0 < v := hD.trans hv
  unfold dens
  rw [div_mul_div_comm, div_mul_div_comm, ← exp_add, ← exp_add, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
  congr 2
  · field_simp; ring
  · field_simp
/-- The weight of an integer vector. -/
def wt (v u : Vec n ℝ) (z : Vec n ℤ) : ℝ≥0∞ := .ofReal (∏ i, dens (v i) (z i - u i))
theorem wt_ne (v u : Vec n ℝ) (z) : wt v u z ≠ ⊤ := ENNReal.ofReal_ne_top
theorem around_eq {v : Vec n ℝ} (hv : ∀ i, 0 < v i) (u : Vec n ℝ) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧ ∀ z, around v u z = wt v u z * C := by
  have r (i) : 0 < √(v i) := sqrt_pos.2 (hv i)
  have c (i) : 0 < √(v i) * √(2 * π) / theta √(v i) (u i) := div_pos (by have := r i; positivity) (theta_pos (r i) _)
  refine ⟨.ofReal (∏ i, √(v i) * √(2 * π) / theta √(v i) (u i)), (ENNReal.ofReal_pos.2 (prod_pos fun i _ => c i)).ne', ENNReal.ofReal_ne_top, fun z => ?_⟩
  rw [around, each_eq, wt, ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg ..), ← prod_mul_distrib,
    ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg (dens_nonneg ..) (c i).le]
  refine prod_congr rfl fun i _ => ?_
  rw [gauss_apply (r i).ne', ← phi1_sqrt (hv i), phi1]
  have := r i
  congr 1; field_simp
theorem around_apply {v : Vec n ℝ} (hv : ∀ i, 0 < v i) (u : Vec n ℝ) (z) : around v u z = wt v u z * (∑' z, wt v u z)⁻¹ := by
  obtain ⟨C, -, -, e⟩ := around_eq hv u
  have : (∑' z, wt v u z) * C = 1 := by rw [← ENNReal.tsum_mul_right, ← (around v u).tsum_coe]; simp only [e]
  rw [e, ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm C _).trans this)]

variable (F) in
/-- The weight of a coset, and the ends of its band. -/
def mass (v u : Vec n ℝ) (w : W) : ℝ≥0∞ := ∑' z, if F.image z = w then wt v u z else 0
abbrev many (W : Type) [Fintype W] : ℝ≥0∞ := Fintype.card W
variable (F) in
def lo : ℝ≥0∞ := .ofReal (1 - F.ε)
variable (F) in
def hi : ℝ≥0∞ := .ofReal (1 + F.ε)
variable (F) in
def es : ℝ≥0∞ := .ofReal F.smooth
theorem many_ne : many W ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
theorem many_top : many W ≠ ⊤ := ENNReal.natCast_ne_top _
theorem lo_top : lo F ≠ ⊤ := ENNReal.ofReal_ne_top
theorem hi_top : hi F ≠ ⊤ := ENNReal.ofReal_ne_top
theorem es_top : es F ≠ ⊤ := ENNReal.ofReal_ne_top
theorem total_eq (v u : Vec n ℝ) : ∑' z, wt v u z = ∑ w, mass F v u w := by
  simp only [mass]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  exact tsum_congr fun z => by simp
variable (fit : F.Fits) (even : F.Even)
include fit
theorem lo_ne : lo F ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 fit.2.2.2.2.2.2.1)).ne'
theorem es_eq : es F = hi F / lo F := ENNReal.ofReal_div_of_pos (sub_pos.2 fit.2.2.2.2.2.2.1)
theorem one_le_smooth : 1 ≤ F.smooth := (one_le_div (sub_pos.2 fit.2.2.2.2.2.2.1)).2 (by linarith [fit.2.2.2.2.2.1])
theorem one_le_es : 1 ≤ es F := ENNReal.one_le_ofReal.2 (one_le_smooth fit)
theorem es_pow (k : ℕ) : ENNReal.ofReal (F.smooth ^ k) = es F ^ k := ENNReal.ofReal_pow (zero_le_one.trans (one_le_smooth fit)) k
theorem pos_of {v : Vec n ℝ} (hv : F.floor ≤ v) (i) : 0 < v i := (fit.2.2.2.1 i).trans_le (hv i)
omit fit in
include even in
theorem band {v : Vec n ℝ} (hv : F.floor ≤ v) (u w) : lo F ≤ many W * mass F v u w ∧ many W * mass F v u w ≤ hi F := even v hv u w
include even
omit fit in
theorem total_band {v : Vec n ℝ} (hv : F.floor ≤ v) (u) : lo F ≤ ∑' z, wt v u z ∧ ∑' z, wt v u z ≤ hi F := by
  have e (x : ℝ≥0∞) : many W * x = ∑ _ : W, x := by simp
  rw [total_eq (F := F), ← ENNReal.mul_le_mul_iff_right (many_ne (W := W)) many_top, ← ENNReal.mul_le_mul_iff_right (b := ∑ w, _) (many_ne (W := W)) many_top, mul_sum, e, e]
  exact ⟨sum_le_sum fun w _ => (band even hv u w).1, sum_le_sum fun w _ => (band even hv u w).2⟩
theorem mass_ne {v : Vec n ℝ} (hv : F.floor ≤ v) (u w) : mass F v u w ≠ 0 := fun h => lo_ne fit (by simpa [h] using (band even hv u w).1)
omit fit in
theorem mass_top {v : Vec n ℝ} (hv : F.floor ≤ v) (u w) : mass F v u w ≠ ⊤ := fun h =>
  hi_top (F := F) (by simpa [h, ENNReal.mul_top many_ne] using (band even hv u w).2)
theorem given_around {v : Vec n ℝ} (hv : F.floor ≤ v) (u w z) :
    given (around v u) (F.image · = w) z = (if F.image z = w then wt v u z else 0) * (mass F v u w)⁻¹ := by
  obtain ⟨C, c0, c1, e⟩ := around_eq (pos_of fit hv) u
  exact given_of_weights c0 c1 e (F.image · = w) (mass_ne fit even hv u w) z
/-- A draw on a coset lies under the weight over the lower end. -/
theorem given_le {v : Vec n ℝ} (hv : F.floor ≤ v) (u w z) : given (around v u) (F.image · = w) z ≤ many W * (lo F)⁻¹ * (ind (F.image z = w) * wt v u z) := by
  have : (mass F v u w)⁻¹ ≤ many W * (lo F)⁻¹ := by
    rw [← ENNReal.mul_le_mul_iff_right (mass_ne fit even hv u w) (mass_top even hv u w), ENNReal.mul_inv_cancel (mass_ne fit even hv u w) (mass_top even hv u w), ← mul_assoc,
      ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (lo_ne fit)) (.inl lo_top), one_mul, mul_comm]
    exact (band even hv u w).1
  rw [given_around fit even hv, mul_comm, ind, ite_mul, one_mul, zero_mul]
  gcongr
/-- The image of a draw is within the smoothing factor of uniform. -/
theorem image_band {v : Vec n ℝ} (hv : F.floor ≤ v) (u w) : let x := mean (around v u) fun z => ind (F.image z = w)
    many W * x ≤ es F ∧ 1 ≤ es F * (many W * x) := by
  intro x
  have e : x = mass F v u w * (∑' z, wt v u z)⁻¹ := by
    simp only [x, mean, mass, around_apply (pos_of fit hv), ← ENNReal.tsum_mul_right, ind]
    exact tsum_congr fun z => by split_ifs <;> simp
  obtain ⟨a, b⟩ := band even hv u w
  obtain ⟨c, d⟩ := total_band even hv u
  have h0 : hi F ≠ 0 := fun h => lo_ne fit (by simpa [h] using c.trans d)
  rw [e, ← mul_assoc, es_eq fit, div_eq_mul_inv]
  refine ⟨by gcongr, le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul' a (ENNReal.inv_le_inv.2 d)) _)⟩
  rw [mul_mul_mul_comm, mul_comm (hi F), mul_mul_mul_comm, ENNReal.mul_inv_cancel (lo_ne fit) lo_top, ENNReal.mul_inv_cancel h0 hi_top, mul_one]
/-- One step: a sum of two draws on cosets against one draw on the summed coset. -/
theorem coset_conv {a b : Vec n ℝ} (ha : F.floor ≤ a) (hb : F.floor ≤ b) (hv : F.floor ≤ fun i => b i * a i / (a i + b i)) (u u' : Vec n ℝ) (w w' : W) :
    RatioLe (es F) (conv (given (around a u) (F.image · = w)) (given (around b u') (F.image · = w'))) (given (around (a + b) (u + u')) (F.image · = w + w')) := by
  have hc : F.floor ≤ a + b := fun i => (ha i).trans (le_add_of_nonneg_right (pos_of fit hb i).le)
  let m (z : Vec n ℤ) : Vec n ℝ := fun i => u' i + b i / (a i + b i) * (z i - u i - u' i)
  have split (z y : Vec n ℤ) : (if F.image (z - y) = w then wt a u (z - y) else 0) * (if F.image y = w' then wt b u' y else 0) =
      (if F.image z = w + w' then wt (a + b) (u + u') z else 0) * if F.image y = w' then wt (fun i => b i * a i / (a i + b i)) (m z) y else 0 := by
    by_cases c' : F.image y = w'
    · have i : F.image (z - y) = w ↔ F.image z = w + w' := by rw [map_sub, c', sub_eq_iff_eq_add]
      by_cases cz : F.image z = w + w'
      · rw [if_pos cz, if_pos (i.2 cz), if_pos c', if_pos c', wt, wt, wt, wt, ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg ..),
          ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => dens_nonneg ..), ← prod_mul_distrib, ← prod_mul_distrib]
        refine congrArg _ (prod_congr rfl fun i _ => ?_)
        have := dens_mul (pos_of fit hb i) (lt_add_of_pos_left _ (pos_of fit ha i)) (u' i) (z i - u i) (y i)
        rw [add_sub_cancel_right] at this
        rw [mul_comm, Pi.sub_apply, Int.cast_sub, sub_right_comm, this]
        simp only [m, Pi.add_apply, sub_sub]
      · rw [if_neg cz, if_neg (mt i.1 cz), zero_mul, zero_mul]
    · rw [if_neg c', if_neg c', mul_zero, mul_zero]
  rw [es_eq fit]
  refine ratioLe_band (K := (many W)⁻¹ * ((mass F a u w)⁻¹ * (mass F b u' w')⁻¹ * mass F (a + b) (u + u') (w + w'))) (lo_ne fit) lo_top (fun z => band even hv (m z) w') fun z => ?_
  rw [conv_apply, given_around fit even hc]
  simp only [given_around fit even ha, given_around fit even hb]
  rw [tsum_congr fun y => mul_mul_mul_comm _ _ _ _, ENNReal.tsum_mul_right, tsum_congr (split z), ENNReal.tsum_mul_left, ← mass]
  generalize mass F (fun i => b i * a i / (a i + b i)) (m z) w' = t
  calc _ = (mass F a u w)⁻¹ * (mass F b u' w')⁻¹ * t * (if F.image z = w + w' then wt (a + b) (u + u') z else 0) * ((many W)⁻¹ * many W) *
      (mass F (a + b) (u + u') (w + w') * (mass F (a + b) (u + u') (w + w'))⁻¹) := by
        rw [ENNReal.mul_inv_cancel (mass_ne fit even hc _ _) (mass_top even hc _ _), ENNReal.inv_mul_cancel many_ne many_top]; ring
    _ = _ := by ring
theorem coset_each {v : Vec n ℝ} (hv : F.floor ≤ (2⁻¹ : ℝ) • v) : ∀ (k : ℕ) (u : Fin (k + 1) → Vec n ℝ) (w : Fin (k + 1) → W),
    RatioLe (es F ^ k) ((each (k + 1) fun i => given (around v (u i)) (F.image · = w i)).map fun y => ∑ i, y i) (given (around ((k + 1) • v) (∑ i, u i)) (F.image · = ∑ i, w i))
  | 0, u, w => by
    have : ((each (0 + 1) fun i => given (around v (u i)) (F.image · = w i)).map fun y => ∑ i, y i) = given (around v (u 0)) (F.image · = w 0) := ext_mean fun g => by
      simp only [each, mean_map, mean_bind', mean_pure', Fin.sum_univ_succ, Fin.cons_zero, univ_eq_empty, sum_empty, add_zero]
    rw [this, Fin.sum_univ_succ u, Fin.sum_univ_succ w]
    simp only [univ_eq_empty, sum_empty, add_zero, zero_add, one_smul, pow_zero]
    exact RatioLe.refl _
  | k + 1, u, w => by
    have ih := coset_each hv k (fun i => u i.succ) fun i => w i.succ
    have p (i) : 0 < v i := by have := pos_of fit hv i; simp only [Pi.smul_apply, smul_eq_mul] at this; linarith
    have h (i) : F.floor i ≤ v i / 2 := (hv i).trans_eq (by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have step := coset_conv fit even (a := v) (b := (k + 1) • v) (fun i => by linarith [h i, p i]) (fun i => by
        simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast; nlinarith [h i, p i]) (fun i => (h i).trans (by
        have := p i
        simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast
        rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith [mul_pos this this]))
      (u 0) (∑ i : Fin (k + 1), u i.succ) (w 0) (∑ i : Fin (k + 1), w i.succ)
    rw [sum_each_succ, Fin.sum_univ_succ u, Fin.sum_univ_succ w, pow_succ, succ_nsmul' v (k + 1)]
    simpa only [one_mul] using ((RatioLe.refl _).conv ih).trans step
/-- A shift by an integer vector moves centre and coset. -/
theorem given_shift {v : Vec n ℝ} (hv : F.floor ≤ v) (u : Vec n ℝ) (w : W) (d : Vec n ℤ) :
    (given (around v u) (F.image · = w)).map (d + ·) = given (around v fun i => d i + u i) (F.image · = F.image d + w) := by
  have sh (y : Vec n ℤ) : wt v (fun i => d i + u i) (d + y) = wt v u y := by simp [wt]
  have im (y : Vec n ℤ) : F.image (d + y) = F.image d + w ↔ F.image y = w := by rw [map_add, add_right_inj]
  have m : mass F v (fun i => d i + u i) (F.image d + w) = mass F v u w := by
    rw [mass, ← (Equiv.addLeft d).tsum_eq]; simp only [Equiv.coe_addLeft, sh, im]; rfl
  ext z
  obtain ⟨y, rfl⟩ := (Equiv.addLeft d).surjective z
  rw [PMF.map_apply, tsum_eq_single y fun y' ne => by simp [ne.symm], given_around fit even hv, given_around fit even hv, m]
  simp only [Equiv.coe_addLeft, sh, im, if_true]
omit even in
theorem half_le {v : Vec n ℝ} (hv : F.floor ≤ (1 - F.η) • v) : F.floor ≤ (2⁻¹ : ℝ) • fun i => v i + 256 := fun i => by
  have a := hv i; have b := fit.2.2.2.1 i; have c := fit.2.2.2.2.2.2.2.2.2.1; have d := fit.2.2.2.2.2.2.2.2.2.2.1
  simp only [Pi.smul_apply, smul_eq_mul] at a ⊢
  have : 0 < v i := by by_contra h; nlinarith
  nlinarith
omit even in
theorem wide_le {v : Vec n ℝ} (hv : F.floor ≤ (1 - F.η) • v) {t : ℕ} (ht : 1 ≤ t) : F.floor ≤ t • fun i => v i + 256 := fun i => by
  have a := half_le fit hv i; have b := fit.2.2.2.1 i
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at a ⊢
  nlinarith
omit fit even in
theorem last_iff {Y : Type} (B : Block n W Y) (x : Attempt n W Y) (ct w z) : B.last F x ct z = w ↔ F.image z = ct x.c + (w + ∑ i ∈ Ico 1 B.t, x.images i) := by
  rw [Block.last, sub_sub, sub_eq_iff_eq_add, add_left_comm]
omit fit even in
theorem release : Release := fun n W Y _ _ _ F fit even B s x w ht hv => by
  obtain ⟨t, share, v, armed⟩ := B
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by simp only at ht; omega⟩
  have := (coset_each fit even (half_le fit hv) k (fun i => -scale x.c (share • (fun k => (s k : ℝ)) + x.known i)) fun i => if i.val = 0 then w else x.images i).map (scale x.c s + ·)
  rw [given_shift fit even (wide_le fit hv ht), PMF.map_comp] at this
  rw [es_pow fit]
  refine RatioLe.mono (k := es F ^ k) ?_ (pow_le_pow_right₀ (one_le_es fit) k.le_succ)
  refine fun z => (this z).trans_eq (congrArg (_ * ·) (congrFun (congrArg _ (congrArg₂ given (congrArg _ (funext fun i => ?_)) (funext fun z => ?_))) z))
  · symm
    simp only [Block.e, Block.shift, scale_add, scale_smul, scale_sum, cast_scale, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.neg_apply, Pi.add_apply,
      sum_neg_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_range]
    ring
  · symm
    rw [last_iff, Fin.sum_univ_succ, sum_Ico_eq_sum_range, sum_range]
    simp [add_comm]
end SetCounts
