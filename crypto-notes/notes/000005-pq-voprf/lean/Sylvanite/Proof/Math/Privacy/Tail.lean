import Sylvanite.Spec.Math.Privacy.Tail
import Sylvanite.Proof.Math.Privacy.Khintchine
import Sylvanite.Proof.Math.Privacy.Moments
import Sylvanite.Proof.Math.Privacy.Lemma1
/-!
# Tail bound for the operator norm of R M, R a Bin_1 matrix

Moment method: average (uᵀ R M v)^(2k) over Gaussian u and v. For a fixed R it is at least
gm k ² s1(R M)^(2k); over R, Khintchine's inequality bounds it by gm k (‖u‖² ‖M v‖² / 2)^k.
-/

namespace Sylvanite.Privacy

open MeasureTheory ProbabilityTheory Finset Matrix Math.Projection
open scoped ENNReal

variable {J I D : Type*} [Fintype J] [Fintype I] [Fintype D]

/-- The averaged form ∫∫ (uᵀ B v)^(2k). -/
private noncomputable def form (B : Matrix J D ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ v, ∫⁻ u, ENNReal.ofReal ((∑ j, (B *ᵥ v) j * u j) ^ (2 * k))
    ∂stdGaussian (EuclideanSpace ℝ J) ∂stdGaussian (EuclideanSpace ℝ D)

private theorem form_ge (B : Matrix J D ℝ) (k : ℕ) {u2 : ℝ} (hu : 0 ≤ u2) (x : D → ℝ)
    (hx : u2 * ∑ j, x j ^ 2 < ∑ j, (B *ᵥ x) j ^ 2) :
    ENNReal.ofReal (gm k * (gm k * u2 ^ k)) ≤ form B k := by
  set y := B *ᵥ x with hy
  set Y := ∑ j, y j ^ 2 with hY
  have hX : 0 ≤ ∑ j, x j ^ 2 := by positivity
  have hYpos : 0 < Y := (mul_nonneg hu hX).trans_lt hx
  set b : D → ℝ := fun i => (y ᵥ* B) i / √Y with hb
  have hsq : √Y ^ 2 = Y := Real.sq_sqrt hYpos.le
  have hdot : ∀ v : D → ℝ, (∑ i, b i * v i) ^ 2 = (∑ j, y j * (B *ᵥ v) j) ^ 2 / Y := by
    intro v
    have : ∑ j, y j * (B *ᵥ v) j = ∑ i, (y ᵥ* B) i * v i := dotProduct_mulVec y B v
    rw [this, ← hsq, ← div_pow, Finset.sum_div]
    congr 1; refine sum_congr rfl fun i _ => ?_; simp only [hb]; ring
  have h1 : ∀ v : D → ℝ, (∑ i, b i * v i) ^ 2 ≤ ∑ j, (B *ᵥ v) j ^ 2 := by
    intro v
    rw [hdot, div_le_iff₀ hYpos, mul_comm]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 : u2 ≤ ∑ i, b i ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq univ b x
    rw [hdot, ← hy, show ∑ j, y j * y j = Y by simp [hY, sq], sq, mul_div_assoc,
      div_self hYpos.ne', mul_one] at h
    by_contra hlt
    push Not at hlt
    nlinarith
  have hg := (gm_pos k).le
  calc ENNReal.ofReal (gm k * (gm k * u2 ^ k))
      ≤ ENNReal.ofReal (gm k) * ENNReal.ofReal (gm k * (∑ i, b i ^ 2) ^ k) := by
        rw [← ENNReal.ofReal_mul hg]; gcongr
    _ = ∫⁻ v, ENNReal.ofReal (gm k) * ENNReal.ofReal ((∑ i, b i * v i) ^ (2 * k))
          ∂stdGaussian (EuclideanSpace ℝ D) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inner_pow]
    _ ≤ form B k := by
        refine lintegral_mono fun v => ?_
        simp only
        rw [lintegral_inner_pow, ← ENNReal.ofReal_mul hg, pow_mul]
        gcongr
        exact h1 _

private theorem measurable_inner (B : Matrix J D ℝ) (k : ℕ) :
    Measurable fun p : EuclideanSpace ℝ D × EuclideanSpace ℝ J =>
      ENNReal.ofReal ((∑ j, (B *ᵥ p.1) j * p.2 j) ^ (2 * k)) := by
  refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  simp only [mulVec, dotProduct]
  fun_prop

private theorem sum_form_le {Ω : Type*} [Fintype Ω] {e : Ω → ℤ} (he : IsBin1 e)
    [DecidableEq J] [DecidableEq I] (M : Matrix I D ℝ) {s2 F2 : ℝ} (hs : 0 ≤ s2)
    (hop : ∀ x : D → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ s2 * ∑ j, x j ^ 2)
    (hF : ∑ i, ∑ j, M i j ^ 2 ≤ F2) (k : ℕ) :
    ∑ r : J → I → Ω, form ((of fun j i => (e (r j i) : ℝ)) * M) k
      ≤ Fintype.card (J → I → Ω) * ENNReal.ofReal (gm k / 2 ^ k *
        ((∏ i ∈ range k, ((Fintype.card J : ℝ) + 2 * i)) * ∏ i ∈ range k, (F2 + 2 * i * s2))) := by
  have hg : 0 ≤ gm k / 2 ^ k := by have := gm_pos k; positivity
  have pt : ∀ (v : D → ℝ) (u : J → ℝ), ∑ r : J → I → Ω, ENNReal.ofReal
      ((∑ j, (((of fun j i => (e (r j i) : ℝ)) * M) *ᵥ v) j * u j) ^ (2 * k))
      ≤ Fintype.card (J → I → Ω) * ENNReal.ofReal (gm k / 2 ^ k) *
        ENNReal.ofReal ((∑ i, (M *ᵥ v) i ^ 2) ^ k) * ENNReal.ofReal ((∑ j, u j ^ 2) ^ k) := by
    intro v u
    have h := khintchine he (fun p : J × I => u p.1 * (M *ᵥ v) p.2) k
    rw [← (Equiv.curry J I Ω).symm.sum_comp, Fintype.card_congr (Equiv.curry J I Ω)] at h
    rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by rw [pow_mul]; positivity,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (h.trans_eq ?_))
    · refine sum_congr rfl fun r _ => ?_
      congr 1
      rw [← mulVec_mulVec, Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [mulVec, dotProduct, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp [Function.uncurry]; ring
    · rw [Fintype.sum_prod_type]
      simp only [mul_pow, ← sum_mul_sum]
      rw [div_pow, mul_pow, gm]; ring
  simp only [form]
  rw [← lintegral_finsetSum _ fun r _ => (measurable_inner _ k).lintegral_prod_right']
  calc _ ≤ ∫⁻ v, Fintype.card (J → I → Ω) * ENNReal.ofReal (gm k / 2 ^ k) *
          ENNReal.ofReal (∏ i ∈ range k, ((Fintype.card J : ℝ) + 2 * i)) *
          ENNReal.ofReal ((∑ i, (M *ᵥ v) i ^ 2) ^ k) ∂stdGaussian (EuclideanSpace ℝ D) := by
        refine lintegral_mono fun v => ?_
        simp only
        refine (lintegral_finsetSum _ fun r _ =>
          (measurable_inner _ k).comp (measurable_prodMk_left (x := v))).symm.trans_le ?_
        refine (lintegral_mono fun u : EuclideanSpace ℝ J => pt v u).trans ?_
        rw [lintegral_const_mul' _ _ (by finiteness), mul_right_comm]
        gcongr
        exact lintegral_sq_pow_le k
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ (by finiteness), ENNReal.ofReal_mul hg,
          ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← mul_assoc]
        gcongr
        exact lintegral_mulVec_pow_le M hs hop hF k

theorem binTail_eq (n k : ℕ) (F2 s2 u2 : ℝ) : binTail n k F2 s2 u2 =
    (∏ i ∈ range k, ((n : ℝ) + 2 * i)) * (∏ i ∈ range k, (F2 + 2 * i * s2)) /
      (2 ^ k * gm k * u2 ^ k) := by
  simp only [binTail, gm, prod_div_distrib, prod_mul_distrib, prod_const, card_range]

/-- Pr[s1(R M)² > u2] ≤ binTail, for s1(M)² ≤ s2 and ‖M‖_F² ≤ F2. -/
theorem binMat_tail {Ω : Type*} [Fintype Ω] [Nonempty Ω] {e : Ω → ℤ} (he : IsBin1 e)
    [DecidableEq J] [DecidableEq I] (M : Matrix I D ℝ) {s2 F2 u2 : ℝ} (hs : 0 ≤ s2)
    (hop : ∀ x : D → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ s2 * ∑ j, x j ^ 2)
    (hF : ∑ i, ∑ j, M i j ^ 2 ≤ F2) (hu : 0 < u2) (k : ℕ) :
    Pr (binMat e J I) (fun R => ∃ x : D → ℝ,
        u2 * ∑ j, x j ^ 2 < ∑ j, ((R.map (fun z : ℤ => (z : ℝ)) * M) *ᵥ x) j ^ 2)
      ≤ ENNReal.ofReal (binTail (Fintype.card J) k F2 s2 u2) := by
  classical
  have hg := gm_pos k
  set S : Set (J → I → Ω) := {r | ∃ x : D → ℝ,
    u2 * ∑ j, x j ^ 2 < ∑ j, (((of fun j i => (e (r j i) : ℝ)) * M) *ᵥ x) j ^ 2} with hS
  have hP : Pr (binMat e J I) (fun R => ∃ x : D → ℝ,
        u2 * ∑ j, x j ^ 2 < ∑ j, ((R.map (fun z : ℤ => (z : ℝ)) * M) *ᵥ x) j ^ 2)
      = Fintype.card S / Fintype.card (J → I → Ω) := by
    rw [Pr, binMat, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_uniformOfFintype_apply]
    rfl
  set c := ENNReal.ofReal (gm k * (gm k * u2 ^ k)) with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h1 : (Fintype.card S : ℝ≥0∞) * c
      ≤ ∑ r : J → I → Ω, form ((of fun j i => (e (r j i) : ℝ)) * M) k := by
    rw [Fintype.card_subtype, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun r hr => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
    obtain ⟨x, hx⟩ := (mem_filter.mp hr).2
    exact form_ge _ k hu.le x hx
  have h2 := h1.trans (sum_form_le he M hs hop hF k)
  have hF0 : 0 ≤ F2 := le_trans (by positivity) hF
  have hb : gm k / 2 ^ k *
      ((∏ i ∈ range k, ((Fintype.card J : ℝ) + 2 * i)) * ∏ i ∈ range k, (F2 + 2 * i * s2))
      = binTail (Fintype.card J) k F2 s2 u2 * (gm k * (gm k * u2 ^ k)) := by
    rw [binTail_eq]
    generalize (∏ i ∈ range k, (F2 + 2 * (i : ℝ) * s2)) = A
    field_simp
  rw [hb, ENNReal.ofReal_mul' (by positivity), ← mul_assoc,
    ENNReal.mul_le_mul_iff_left hc0 ENNReal.ofReal_ne_top] at h2
  rw [hP]
  exact ENNReal.div_le_of_le_mul' h2

/-- The same bound for an additive map M on integer vectors. -/
theorem binMat_tail_int {Ω : Type*} [Fintype Ω] [Nonempty Ω] {e : Ω → ℤ} (he : IsBin1 e)
    [DecidableEq J] [DecidableEq I] [DecidableEq D] (M : (D → ℤ) →+ (I → ℤ)) {s2 F2 u2 : ℝ}
    (hs : 0 ≤ s2) (hop : ∀ n, sqNorm (M n) ≤ s2 * sqNorm n)
    (hF : ∑ j, sqNorm (M (Pi.single j 1)) ≤ F2) (hu : 0 < u2) (k : ℕ) :
    Pr (binMat e J I) (fun R => ∃ n, u2 * sqNorm n < sqNorm (R *ᵥ M n))
      ≤ ENNReal.ofReal (binTail (Fintype.card J) k F2 s2 u2) := by
  set A : Matrix I D ℤ := LinearMap.toMatrix' M.toIntLinearMap with hA
  have hAn : ∀ n, A *ᵥ n = M n := fun n => LinearMap.toMatrix'_mulVec _ n
  have cast : ∀ (n : D → ℤ) (i : I),
      (A.map (fun z : ℤ => (z : ℝ)) *ᵥ fun j => (n j : ℝ)) i = M n i := by
    intro n i; rw [← hAn]; simp [mulVec, dotProduct]
  have h := binMat_tail (J := J) (F2 := F2) he (A.map fun z : ℤ => (z : ℝ)) hs
    (real_bound_of_int _ fun n => by simpa only [cast, sqNorm] using hop n)
    (by rw [sum_comm]; simpa [sqNorm, hA] using hF) hu k
  refine le_trans (PMF.toOuterMeasure _ |>.mono ?_) h
  rintro R ⟨n, hn⟩
  refine ⟨fun j => n j, hn.trans_eq ?_⟩
  refine sum_congr rfl fun j _ => ?_
  rw [← hAn, ← mulVec_mulVec]
  simp [mulVec, dotProduct]

theorem binTail_mono (n k : ℕ) {F2 F2' s2 s2' u2 u2' : ℝ} (hF0 : 0 ≤ F2) (hs0 : 0 ≤ s2)
    (hu0 : 0 < u2') (hF : F2 ≤ F2') (hs : s2 ≤ s2') (hu : u2' ≤ u2) :
    binTail n k F2 s2 u2 ≤ binTail n k F2' s2' u2' := by
  have := hu0.trans_le hu
  have := hF0.trans hF
  have := hs0.trans hs
  unfold binTail
  gcongr

theorem rising_cast (a s k : ℕ) :
    (rising a s k : ℝ) = ∏ i ∈ range k, ((a : ℝ) + 2 * i * s) := by
  induction k with
  | zero => simp [rising]
  | succ k ih => rw [rising, prod_range_succ, ← ih]; push_cast; ring

theorem binTail_le_of_nat {n k F2 s2 u2 b : ℕ} (h : tailCheck n k F2 s2 u2 b = true) :
    binTail n k F2 s2 u2 ≤ 1 / 2 ^ b := by
  have h' : ((2 ^ b * (rising n 1 k * rising F2 s2 k) : ℕ) : ℝ)
      ≤ ((2 * u2) ^ k * rising 1 1 k : ℕ) := by exact_mod_cast Nat.le_of_ble_eq_true h
  push_cast [rising_cast] at h'
  simp only [mul_one] at h'
  rw [binTail_eq, gm]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [one_div, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  refine h'.trans_eq ?_
  ring

example : binTail 288 436 (198000 : ℕ) (1000 : ℕ) (711000 : ℕ) ≤ 1 / 2 ^ 100 :=
  binTail_le_of_nat (by decide +kernel)

example : binTail 320 2373 (8000 * 2 ^ 40 : ℕ) (2 ^ 40 : ℕ) (6810 * 2 ^ 40 : ℕ) ≤ 1 / 2 ^ 100 :=
  binTail_le_of_nat (by decide +kernel)

end Sylvanite.Privacy
