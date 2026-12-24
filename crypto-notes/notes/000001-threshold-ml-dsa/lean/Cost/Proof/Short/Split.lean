import Cost.Proof.Short.Posterior
import Common.Tools.Product
import Common.Ladder.Proof.Klein
/-! # The posterior as noise of width 64 seen through a root, then round draws

In the basis the posterior precision is diagonal. Noise `X` of width 64 on each place, scaled by `√λ/64`, where `λ` is
what the covariance has beyond `a²`, and then a draw of width `a` around the centre plus that noise, give the posterior up to
the smoothing error of the lattice at widths 3 and `a`. -/
noncomputable section
namespace Cost.Short
open Classical Common Common.Negacyclic Common.Gauss Finset
open scoped ENNReal
variable {n m : ℕ}

/-- The distribution in proportion to a weight, or a point mass if the weight has no finite positive sum. -/
def normW {α : Type} [Inhabited α] (w : α → ℝ≥0∞) : PMF α :=
  if h : tsum w ≠ 0 ∧ tsum w ≠ ⊤ then .normalize w h.1 h.2 else PMF.pure default
theorem normW_apply {α : Type} [Inhabited α] {w : α → ℝ≥0∞} (h0 : tsum w ≠ 0) (ht : tsum w ≠ ⊤) (x : α) :
    normW w x = w x / tsum w := by
  rw [normW, dif_pos ⟨h0, ht⟩, PMF.normalize_apply, div_eq_mul_inv]
/-- The posterior of one part. -/
def postPart (s y : ℝ) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) : PMF (Vec m ℤ) := normW (wpost s y cs z)
/-- What the covariance has beyond `a²` at a place, and the factor of the noise there. -/
def lam (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (i : Fin (m * 256)) : ℝ := 1 / prec s y cs i - a ^ 2
def noiseC (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (i : Fin (m * 256)) : ℝ := √(lam s y a cs i) / 64
/-- The centre of the draw of width `a`, for the noise `X`. -/
def splitCentre (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) (X : Vec m ℤ) : Vec m ℝ :=
  unhatV fun i => centreHat s y cs z i + noiseC s y a cs i * X i
def splitLaw (s y a : ℝ) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) : PMF (Vec m ℤ) := do
  let X ← each (m * 256) fun _ => gauss 64 0
  each (m * 256) fun i => gauss a (splitCentre s y a cs z X i)

/-! ## One place -/
/-- The precision of the noise given the share, at a place. -/
def qOf (a D : ℝ) : ℝ := 1 / 4096 + D ^ 2 / a ^ 2
theorem square_one {a D : ℝ} (ha : a ≠ 0) (t X : ℝ) :
    X ^ 2 / 4096 + (t - D * X) ^ 2 / a ^ 2 = t ^ 2 / (a ^ 2 + 4096 * D ^ 2) + qOf a D * (X - D * t / a ^ 2 / qOf a D) ^ 2 := by
  have h1 : 0 < a ^ 2 := by positivity
  have h2 : 0 < a ^ 2 + 4096 * D ^ 2 := by positivity
  have h3 : 0 < qOf a D := by unfold qOf; positivity
  unfold qOf at *
  field_simp
  ring
theorem rho_eq (w x : ℝ) (hw : 0 < w) : rho w x = Real.exp (-(1 / w ^ 2) * x ^ 2 / 2) := by
  unfold rho; congr 1; field_simp

/-- The width and the centre of the noise given the share. -/
def wOf (a D : ℝ) : ℝ := (√(qOf a D))⁻¹
def mOf (a D t : ℝ) : ℝ := D * t / a ^ 2 / qOf a D
theorem qOf_pos {a : ℝ} (ha : a ≠ 0) (D : ℝ) : 0 < qOf a D := by unfold qOf; positivity
theorem wOf_pos {a : ℝ} (ha : a ≠ 0) (D : ℝ) : 0 < wOf a D := inv_pos.2 (Real.sqrt_pos.2 (qOf_pos ha D))
theorem wOf_sq {a : ℝ} (ha : a ≠ 0) (D : ℝ) : 1 / wOf a D ^ 2 = qOf a D := by
  rw [wOf, inv_pow, Real.sq_sqrt (qOf_pos ha D).le, one_div, inv_inv]

/-! ## The weight of the share and the noise -/
theorem unhat_sub (u w : Fin 256 → ℝ) : unhat (u - w) = unhat u - unhat w := funext fun k => by
  simp only [unhat, Pi.sub_apply, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
theorem unhatV_sub (u w : Vec m ℝ) : unhatV (u - w) = unhatV u - unhatV w := funext fun i => by
  simp only [unhatV, Pi.sub_apply]
  rw [show elt (u - w) i.divNat = elt u i.divNat - elt w i.divNat from rfl, unhat_sub]; rfl
theorem sq_unhatV (w : Vec m ℝ) : ∑ i, unhatV w i ^ 2 = ∑ i, w i ^ 2 := by rw [← sq_hatV, hatV_unhatV]
variable {s y a : ℝ} {cs : Fin n → Fin 256 → ℤ} {z : Fin n × Fin (m * 256) → ℤ}
/-- The share less the centre, in the basis. -/
def offset (s y : ℝ) (cs : Fin n → Fin 256 → ℤ) (z : Fin n × Fin (m * 256) → ℤ) (x : Vec m ℤ) (i : Fin (m * 256)) : ℝ :=
  hatV (fun i => (x i : ℝ)) i - centreHat s y cs z i
theorem exps (hs : s ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0) (hl : ∀ i : Fin (m * 256), 0 ≤ lam s y a cs i) (x X : Vec m ℤ) :
    Real.exp (-(∑ i, (X i : ℝ) ^ 2 / 4096) / 2) * Real.exp (-(∑ i, ((x i : ℝ) - splitCentre s y a cs z X i) ^ 2 / a ^ 2) / 2) =
      Real.exp (-(∑ i, prec s y cs i * offset s y cs z x i ^ 2) / 2) *
        Real.exp (-(∑ i, qOf a (noiseC s y a cs i) * ((X i : ℝ) - mOf a (noiseC s y a cs i) (offset s y cs z x i)) ^ 2) / 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have d : (fun i => (x i : ℝ)) - splitCentre s y a cs z X =
      unhatV (fun i => offset s y cs z x i - noiseC s y a cs i * X i) := by
    rw [splitCentre, show (fun i => offset s y cs z x i - noiseC s y a cs i * X i) =
      hatV (fun i => (x i : ℝ)) - fun i => centreHat s y cs z i + noiseC s y a cs i * X i from funext fun i => by
        simp only [offset, Pi.sub_apply]; ring, unhatV_sub, unhatV_hatV]
  have e : ∑ i, ((x i : ℝ) - splitCentre s y a cs z X i) ^ 2 = ∑ i, (offset s y cs z x i - noiseC s y a cs i * X i) ^ 2 := by
    have := sq_unhatV (fun i => offset s y cs z x i - noiseC s y a cs i * X i)
    rw [← this, ← d]; simp only [Pi.sub_apply]
  rw [← sum_div (f := fun i => ((x i : ℝ) - splitCentre s y a cs z X i) ^ 2), e, ← sum_div]
  have one : ∀ i, (X i : ℝ) ^ 2 / 4096 + (offset s y cs z x i - noiseC s y a cs i * X i) ^ 2 / a ^ 2 =
      prec s y cs i * offset s y cs z x i ^ 2 +
        qOf a (noiseC s y a cs i) * ((X i : ℝ) - mOf a (noiseC s y a cs i) (offset s y cs z x i)) ^ 2 := fun i => by
    rw [square_one ha, mOf]
    have p := prec_pos (m := m) hs hy cs i
    have hD : 4096 * noiseC s y a cs i ^ 2 = lam s y a cs i := by
      rw [noiseC, div_pow, Real.sq_sqrt (hl i)]; ring
    rw [hD, lam, add_sub_cancel, div_div_eq_mul_div, div_one, mul_comm]
  have := sum_congr rfl fun i (_ : i ∈ univ) => one i
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div] at this
  linarith

theorem prod_rho {ι : Type} [Fintype ι] (w : ι → ℝ) (f : ι → ℝ) :
    ∏ i, ENNReal.ofReal (rho (w i) (f i)) = ENNReal.ofReal (Real.exp (-(∑ i, f i ^ 2 / (w i ^ 2)) / 2)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (rho_pos _ _).le]
  simp only [rho, ← Real.exp_sum]
  congr 2
  rw [← sum_neg_distrib, sum_div]
  exact sum_congr rfl fun i _ => by ring
/-- The sum over the noise of the joint weight. -/
theorem sum_weights (hs : s ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0) (hl : ∀ i : Fin (m * 256), 0 ≤ lam s y a cs i) (x : Vec m ℤ) :
    ∑' X : Vec m ℤ, (∏ i, ENNReal.ofReal (rho 64 (X i))) * ∏ i, ENNReal.ofReal (rho a (x i - splitCentre s y a cs z X i)) =
      wpost s y cs z x * ∏ i, ENNReal.ofReal (theta (wOf a (noiseC s y a cs i)) (mOf a (noiseC s y a cs i) (offset s y cs z x i))) := by
  have one : ∀ X : Vec m ℤ, (∏ i, ENNReal.ofReal (rho 64 (X i))) * ∏ i, ENNReal.ofReal (rho a (x i - splitCentre s y a cs z X i)) =
      wpost s y cs z x * ∏ i, ENNReal.ofReal (rho (wOf a (noiseC s y a cs i))
        ((X i : ℝ) - mOf a (noiseC s y a cs i) (offset s y cs z x i))) := fun X => by
    rw [prod_rho (fun _ => (64 : ℝ)), prod_rho (fun _ => a), prod_rho, wpost, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have e1 : ∑ i, (X i : ℝ) ^ 2 / (64 : ℝ) ^ 2 = ∑ i, (X i : ℝ) ^ 2 / 4096 := by norm_num
    have e2 : ∀ i, ((X i : ℝ) - mOf a (noiseC s y a cs i) (offset s y cs z x i)) ^ 2 / wOf a (noiseC s y a cs i) ^ 2 =
        qOf a (noiseC s y a cs i) * ((X i : ℝ) - mOf a (noiseC s y a cs i) (offset s y cs z x i)) ^ 2 := fun i => by
      rw [← wOf_sq ha]; ring
    simp only [e1, e2]
    rw [exps hs hy ha hl x X]; rfl
  simp only [one, ENNReal.tsum_mul_left]
  congr 1
  rw [Subgaussian.tsum_pi (B := fun _ => ℤ) fun i j => ENNReal.ofReal (rho (wOf a (noiseC s y a cs i))
    ((j : ℝ) - mOf a (noiseC s y a cs i) (offset s y cs z x i)))]
  exact prod_congr rfl fun i _ => (ENNReal.ofReal_tsum_of_nonneg (fun j => (rho_pos _ _).le)
    (summable_rho (wOf_pos ha _) _)).symm

/-- The numbers of the band. -/
def bandHi (a : ℝ) (w : Fin (m * 256) → ℝ) : ℝ :=
  (∏ i, (w i * √(2 * Real.pi) * (1 + delta 3))) * ((theta 64 0)⁻¹ * (a * √(2 * Real.pi) * (1 - delta a))⁻¹) ^ (m * 256)
def bandLo (a : ℝ) (w : Fin (m * 256) → ℝ) : ℝ :=
  (∏ i, (w i * √(2 * Real.pi) * (1 - delta 3))) * ((theta 64 0)⁻¹ * (a * √(2 * Real.pi) * (1 + delta a))⁻¹) ^ (m * 256)
theorem splitLaw_apply (x : Vec m ℤ) : splitLaw s y a cs z x =
    ∑' X : Vec m ℤ, (∏ i, gauss 64 0 (X i)) * ∏ i, gauss a (splitCentre s y a cs z X i) (x i) := by
  change ((each (m * 256) fun _ => gauss 64 0).bind fun X => each (m * 256) fun i => gauss a (splitCentre s y a cs z X i)) x = _
  simp only [PMF.bind_apply, each_apply]
/-- **The band.** -/
theorem split_band (hs : s ≠ 0) (hy : y ≠ 0) (ha : 1 ≤ a) (hl : ∀ i : Fin (m * 256), 0 ≤ lam s y a cs i)
    (hw : ∀ i : Fin (m * 256), 3 ≤ wOf a (noiseC s y a cs i)) (x : Vec m ℤ) :
    ENNReal.ofReal (bandLo a fun i : Fin (m * 256) => wOf a (noiseC s y a cs i)) * wpost s y cs z x ≤ splitLaw s y a cs z x ∧
      splitLaw s y a cs z x ≤ ENNReal.ofReal (bandHi a fun i : Fin (m * 256) => wOf a (noiseC s y a cs i)) * wpost s y cs z x := by
  have a0 : a ≠ 0 := by linarith
  have a0' : (0 : ℝ) < a := by linarith
  set A := a * √(2 * Real.pi)
  have hA : 0 < A := by positivity
  have d1 := delta_lt_one ha
  have d0 := delta_nonneg a
  have d3 := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num)
  have d30 := delta_nonneg 3
  have t64 := theta_pos (show (0 : ℝ) < 64 by norm_num) 0
  set w := fun i => wOf a (noiseC s y a cs i)
  have hθ := fun i => theta_mem (show (0 : ℝ) < 3 by norm_num) (hw i) (mOf a (noiseC s y a cs i) (offset s y cs z x i))
  have ga : ∀ u (j : ℤ), ENNReal.ofReal (rho a (j - u)) * ENNReal.ofReal (A * (1 + delta a))⁻¹ ≤ gauss a u j ∧
      gauss a u j ≤ ENNReal.ofReal (rho a (j - u)) * ENNReal.ofReal (A * (1 - delta a))⁻¹ := fun u j => by
    obtain ⟨l, h⟩ := theta_mem a0' le_rfl u
    have tp := theta_pos a0' u
    rw [gauss_apply a0, ← ENNReal.ofReal_mul (rho_pos _ _).le, ← ENNReal.ofReal_mul (rho_pos _ _).le]
    exact ⟨ENNReal.ofReal_le_ofReal (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (rho_pos _ _).le tp h),
      ENNReal.ofReal_le_ofReal (by rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left (rho_pos _ _).le (by nlinarith) l)⟩
  have g64 : ∀ j : ℤ, gauss 64 0 j = ENNReal.ofReal (rho 64 (j - 0)) * ENNReal.ofReal (theta 64 0)⁻¹ := fun j => by
    rw [gauss_apply (by norm_num), ← ENNReal.ofReal_mul (rho_pos _ _).le, div_eq_mul_inv]
  have key := sum_weights (z := z) hs hy a0 hl x
  have swap : ∀ (c d : ℝ), 0 ≤ c → 0 ≤ d → ∑' X : Vec m ℤ, (∏ i, (ENNReal.ofReal (rho 64 (X i - 0)) * ENNReal.ofReal c)) *
      ∏ i, (ENNReal.ofReal (rho a (x i - splitCentre s y a cs z X i)) * ENNReal.ofReal d) =
      ENNReal.ofReal ((c * d) ^ (m * 256)) * (wpost s y cs z x * ∏ i, ENNReal.ofReal (theta (w i)
        (mOf a (noiseC s y a cs i) (offset s y cs z x i)))) := fun c d hc hd => by
    rw [← key, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun X => ?_
    simp only [sub_zero, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (mul_nonneg hc hd), ENNReal.ofReal_mul hc, mul_pow]; ring
  have tl : ∏ i, ENNReal.ofReal (w i * √(2 * Real.pi) * (1 - delta 3)) ≤ ∏ i, ENNReal.ofReal (theta (w i)
      (mOf a (noiseC s y a cs i) (offset s y cs z x i))) := prod_le_prod' fun i _ => ENNReal.ofReal_le_ofReal (hθ i).1
  have th : ∏ i, ENNReal.ofReal (theta (w i) (mOf a (noiseC s y a cs i) (offset s y cs z x i))) ≤
      ∏ i, ENNReal.ofReal (w i * √(2 * Real.pi) * (1 + delta 3)) := prod_le_prod' fun i _ => ENNReal.ofReal_le_ofReal (hθ i).2
  have pos3 : ∀ i, 0 ≤ w i * √(2 * Real.pi) * (1 - delta 3) := fun i => by
    have := wOf_pos a0 (noiseC s y a cs i); have : 0 < 1 - delta 3 := by linarith
    positivity
  have pos3' : ∀ i, 0 ≤ w i * √(2 * Real.pi) * (1 + delta 3) := fun i => by have := wOf_pos a0 (noiseC s y a cs i); positivity
  rw [splitLaw_apply]
  constructor
  · calc ENNReal.ofReal (bandLo a w) * wpost s y cs z x
        = ENNReal.ofReal (((theta 64 0)⁻¹ * (A * (1 + delta a))⁻¹) ^ (m * 256)) *
            (wpost s y cs z x * ∏ i, ENNReal.ofReal (w i * √(2 * Real.pi) * (1 - delta 3))) := by
          rw [bandLo, ENNReal.ofReal_mul (prod_nonneg fun i _ => pos3 i), ENNReal.ofReal_prod_of_nonneg fun i _ => pos3 i]; ring
      _ ≤ ENNReal.ofReal (((theta 64 0)⁻¹ * (A * (1 + delta a))⁻¹) ^ (m * 256)) *
            (wpost s y cs z x * ∏ i, ENNReal.ofReal (theta (w i) (mOf a (noiseC s y a cs i) (offset s y cs z x i)))) := by gcongr
      _ = _ := (swap _ _ (by positivity) (by positivity)).symm
      _ ≤ _ := ENNReal.tsum_le_tsum fun X => mul_le_mul' (prod_le_prod' fun i _ => (g64 _).ge) (prod_le_prod' fun i _ => (ga _ _).1)
  · calc _ ≤ ∑' X : Vec m ℤ, (∏ i, (ENNReal.ofReal (rho 64 (X i - 0)) * ENNReal.ofReal (theta 64 0)⁻¹)) *
            ∏ i, (ENNReal.ofReal (rho a (x i - splitCentre s y a cs z X i)) * ENNReal.ofReal (A * (1 - delta a))⁻¹) :=
          ENNReal.tsum_le_tsum fun X => mul_le_mul' (prod_le_prod' fun i _ => (g64 _).le) (prod_le_prod' fun i _ => (ga _ _).2)
      _ = ENNReal.ofReal (((theta 64 0)⁻¹ * (A * (1 - delta a))⁻¹) ^ (m * 256)) *
            (wpost s y cs z x * ∏ i, ENNReal.ofReal (theta (w i) (mOf a (noiseC s y a cs i) (offset s y cs z x i)))) :=
          swap _ _ (by positivity) (by have : 0 < 1 - delta a := (by linarith); positivity)
      _ ≤ ENNReal.ofReal (((theta 64 0)⁻¹ * (A * (1 - delta a))⁻¹) ^ (m * 256)) *
            (wpost s y cs z x * ∏ i, ENNReal.ofReal (w i * √(2 * Real.pi) * (1 + delta 3))) := by gcongr
      _ = _ := by
          rw [bandHi, ENNReal.ofReal_mul (prod_nonneg fun i _ => pos3' i), ENNReal.ofReal_prod_of_nonneg fun i _ => pos3' i]; ring

theorem wpost_pos (x : Vec m ℤ) : wpost s y cs z x ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
/-- The ratio of the band. -/
def splitRatio (a : ℝ) (N : ℕ) : ℝ := ((1 + delta 3) * (1 + delta a) / ((1 - delta 3) * (1 - delta a))) ^ N
theorem band_div (ha : 1 ≤ a) (w : Fin (m * 256) → ℝ) (hw : ∀ i, 0 < w i) :
    bandHi a w / bandLo a w = splitRatio a (m * 256) := by
  have d1 := delta_lt_one ha; have d0 := delta_nonneg a
  have d3 := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num); have d30 := delta_nonneg 3
  have t64 := theta_pos (show (0 : ℝ) < 64 by norm_num) 0
  have a0 : (0 : ℝ) < a := by linarith
  have hA : 0 < a * √(2 * Real.pi) := by positivity
  have q1 : 0 < 1 - delta 3 := by linarith
  have q2 : 0 < 1 - delta a := by linarith
  unfold bandHi bandLo splitRatio
  rw [mul_div_mul_comm, ← prod_div_distrib, ← div_pow]
  have e1 : ∀ i, w i * √(2 * Real.pi) * (1 + delta 3) / (w i * √(2 * Real.pi) * (1 - delta 3)) = (1 + delta 3) / (1 - delta 3) :=
    fun i => by have := hw i; field_simp
  simp only [e1, prod_const, card_univ, Fintype.card_fin, ← mul_pow, ← div_pow]
  congr 1
  field_simp
/-- **The split.** -/
theorem split_ratio (hs : s ≠ 0) (hy : y ≠ 0) (ha : 1 ≤ a) (hl : ∀ i : Fin (m * 256), 0 ≤ lam s y a cs i)
    (hw : ∀ i : Fin (m * 256), 3 ≤ wOf a (noiseC s y a cs i)) :
    RatioLe (.ofReal (splitRatio a (m * 256))) (postPart s y cs z) (splitLaw s y a cs z) := by
  have a0 : a ≠ 0 := by linarith
  set w := fun i : Fin (m * 256) => wOf a (noiseC s y a cs i)
  have wp : ∀ i, 0 < w i := fun i => wOf_pos a0 _
  have d1 := delta_lt_one ha; have d3 := delta_lt_one (show (1 : ℝ) ≤ 3 by norm_num)
  have t64 := theta_pos (show (0 : ℝ) < 64 by norm_num) 0
  have a0' : (0 : ℝ) < a := by linarith
  have hlo : 0 < bandLo a w := by
    unfold bandLo
    have h3 : ∀ i, 0 < w i * √(2 * Real.pi) * (1 - delta 3) := fun i => by have := wp i; have : 0 < 1 - delta 3 := (by linarith); positivity
    have : 0 < a * √(2 * Real.pi) * (1 + delta a) := by have := delta_nonneg a; positivity
    exact mul_pos (prod_pos fun i _ => h3 i) (by positivity)
  have hhi : 0 < bandHi a w := by
    unfold bandHi
    have h3 : ∀ i, 0 < w i * √(2 * Real.pi) * (1 + delta 3) := fun i => by have := wp i; have := delta_nonneg 3; positivity
    have : 0 < a * √(2 * Real.pi) * (1 - delta a) := by have : 0 < 1 - delta a := (by linarith); positivity
    exact mul_pos (prod_pos fun i _ => h3 i) (by positivity)
  have B := split_band (z := z) hs hy ha hl hw
  have L0 : tsum (wpost s y cs z) ≠ 0 := fun h => wpost_pos (s := s) (y := y) (cs := cs) (z := z) 0
    (ENNReal.tsum_eq_zero.1 h 0)
  have Lt : tsum (wpost s y cs z) ≠ ⊤ := by
    have : tsum (wpost s y cs z) ≤ (ENNReal.ofReal (bandLo a w))⁻¹ := by
      rw [← mul_one (ENNReal.ofReal (bandLo a w))⁻¹, ← (splitLaw s y a cs z).tsum_coe, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun x => ?_
      exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 hlo).ne' ENNReal.ofReal_ne_top).mp (B x).1
    exact ne_top_of_le_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hlo).ne') this
  rw [← band_div ha w wp]
  refine Common.Lattice.ratio_of_band (w := wpost s y cs z) (L := tsum (wpost s y cs z)) (lo := (ENNReal.ofReal (bandHi a w))⁻¹)
    (fun x => normW_apply L0 Lt x) rfl (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hhi).ne')
    fun x => ⟨?_, ?_⟩
  · rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.2 hhi).ne' ENNReal.ofReal_ne_top]; exact (B x).2
  · have e : ENNReal.ofReal (bandHi a w / bandLo a w) * (ENNReal.ofReal (bandHi a w))⁻¹ = (ENNReal.ofReal (bandLo a w))⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hlo, div_eq_mul_inv, mul_comm (ENNReal.ofReal (bandHi a w)), mul_assoc,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hhi).ne' ENNReal.ofReal_ne_top, mul_one]
    rw [e]
    exact (ENNReal.mul_le_iff_le_inv (ENNReal.ofReal_pos.2 hlo).ne' ENNReal.ofReal_ne_top).mp (B x).1
end Cost.Short
