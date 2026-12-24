import Common.Tools.LatticeSplit
/-! # Klein's sampler, and distributions that lie in a band around a weight -/
noncomputable section
namespace Common.Lattice
open Finset Matrix Common.Gauss
open scoped ENNReal

theorem cons_apply {n : ℕ} (p : PMF (Fin n → ℤ)) (g : (Fin n → ℤ) → PMF ℤ) (x : ℤ) (y : Fin n → ℤ) :
    (p >>= fun y => g y >>= fun x => pure (Fin.cons x y : Fin (n + 1) → ℤ)) (Fin.cons x y) = p y * g y x := by
  rw [← mean_ind_eq, mean_bind', ← mean_ind_eq p, ← mean_mul_const]
  refine congrArg _ (funext fun y' => ?_)
  rw [mean_bind']
  simp only [mean_pure', Fin.cons_inj, ind_and]
  rw [mean_mul_const, mean_ind_eq, mul_comm]
  by_cases h : y' = y
  · rw [h]
  · rw [ind_neg h, zero_mul, zero_mul]
theorem gauss_band {d s : ℝ} (hd : 0 < d) (hs : d ≤ s) (u : ℝ) (x : ℤ) :
    .ofReal (s * √(2 * Real.pi) * (1 - delta d)) * gauss s u x ≤ .ofReal (rho s (x - u)) ∧
    .ofReal (rho s (x - u)) ≤ .ofReal (s * √(2 * Real.pi) * (1 + delta d)) * gauss s u x := by
  have s0 : s ≠ 0 := (hd.trans_le hs).ne'
  have ht := theta_pos' s0 u
  have e : ENNReal.ofReal (rho s (x - u)) = .ofReal (theta s u) * gauss s u x := by
    rw [gauss_apply s0, ← ENNReal.ofReal_mul ht.le, mul_div_cancel₀ _ ht.ne']
  rw [e]
  exact ⟨mul_le_mul_left (ENNReal.ofReal_le_ofReal (theta_mem hd hs u).1) _,
    mul_le_mul_left (ENNReal.ofReal_le_ofReal (theta_mem hd hs u).2) _⟩
/-- The masses of Klein's sampler follow the Gaussian weights, within the factors `∏ (1 ± delta dᵢ)` of one number. -/
theorem klein_near : ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ), PD P → Below P d → (∀ i, 1 ≤ d i) →
    ∃ K : ℝ, 0 < K ∧ ∀ c z, .ofReal (K * ∏ i, (1 - delta (d i))) * kleinFin n P c z ≤ wt P c z ∧
      wt P c z ≤ .ofReal (K * ∏ i, (1 + delta (d i))) * kleinFin n P c z
  | 0, P, d, _, _, _ => ⟨1, one_pos, fun c z => by
      simp [wt, form, dotProduct, kleinFin, Subsingleton.elim z Fin.elim0, pure, PMF.pure_apply]⟩
  | n + 1, P, d, hP, hB, hd => by
    have he : form P (Fin.cons 1 0) = P 0 0 := by
      simp [form, dotProduct, mulVec, Fin.sum_univ_succ]
    have h0 : 0 < P 0 0 := he ▸ hP.pos _ fun h => one_ne_zero (congrFun h 0)
    have h1 : P 0 0 ≤ 1 / d 0 ^ 2 := by
      have := hB (Fin.cons 1 0)
      rw [he] at this
      simpa [Fin.sum_univ_succ] using this
    have hd0 : 0 < d 0 := lt_of_lt_of_le one_pos (hd 0)
    have hq : 0 < √(P 0 0) := Real.sqrt_pos.mpr h0
    have hrs : d 0 ≤ (√(P 0 0))⁻¹ := by
      rw [le_inv_comm₀ hd0 hq, ← sq_le_sq₀ hq.le (by positivity), Real.sq_sqrt h0.le, inv_pow]
      simpa [one_div] using h1
    obtain ⟨K, hK0, hK⟩ := klein_near n (schur P) (fun i => d i.succ)
      ⟨IsSymm.ext fun i j => by rw [schur, schur, hP.symm.apply i.succ j.succ, hP.symm.apply 0 j.succ,
          hP.symm.apply i.succ 0, mul_comm],
        fun y hy => by
          have := hP.pos (Fin.cons (-((∑ j, P 0 j.succ * y j) / P 0 0)) y)
            fun h => hy (funext fun i => congrFun h i.succ)
          simpa [form_cons hP.symm h0.ne'] using this⟩
      (fun y => by
        have := hB (Fin.cons 0 y)
        rw [form_cons hP.symm h0.ne'] at this
        have h3 : 0 ≤ P 0 0 * (0 + (∑ j, P 0 j.succ * y j) / P 0 0) ^ 2 := by positivity
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
        have h4 : (0 : ℝ) ^ 2 / d 0 ^ 2 = 0 := by simp
        linarith)
      (fun i => hd i.succ)
    have hdl : 0 ≤ 1 - delta (d 0) := by linarith [delta_lt_one (hd 0)]
    refine ⟨(√(P 0 0))⁻¹ * √(2 * Real.pi) * K, by positivity, fun c z => ?_⟩
    obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.cons x y := ⟨z 0, Fin.tail z, (Fin.cons_self_tail z).symm⟩
    have key : ∀ (e : ℝ) (E : ℝ), 0 ≤ e →
        ENNReal.ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi) * K * (e * E)) =
          .ofReal ((√(P 0 0))⁻¹ * √(2 * Real.pi) * e) * .ofReal (K * E) := fun e E he => by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hw : wt P c (Fin.cons x y) = .ofReal (rho (√(P 0 0))⁻¹ (x - (c 0 - (∑ j, P 0 j.succ * (y j - c j.succ)) / P 0 0))) *
        wt (schur P) (fun i => c i.succ) y := by
      have he : (fun i => (((Fin.cons x y : Fin (n + 1) → ℤ) i : ℤ) : ℝ) - c i) =
          (Fin.cons (x - c 0) fun i => y i - c i.succ : Fin (n + 1) → ℝ) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [wt, wt, he, form_cons hP.symm h0.ne', rho, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, inv_pow,
        Real.sq_sqrt h0.le]
      congr 2
      field_simp
      ring
    have hg := gauss_band hd0 hrs (c 0 - (∑ j, P 0 j.succ * (y j - c j.succ)) / P 0 0) x
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, key _ _ hdl, key _ _ (by linarith [delta_nonneg (d 0)]), hw, kleinFin,
      cons_apply]
    exact ⟨le_of_eq_of_le (by ring) (mul_le_mul' hg.1 (hK _ y).1), (mul_le_mul' hg.2 (hK _ y).2).trans_eq (by ring)⟩

/-- `lo · p ≤ w ≤ k · lo · p`. -/
def Band {α β : Type} (k : ℝ≥0∞) (p w : α → β → ℝ≥0∞) : Prop :=
  ∃ lo : ℝ≥0∞, lo ≠ 0 ∧ lo ≠ ⊤ ∧ ∀ c z, lo * p c z ≤ w c z ∧ w c z ≤ k * lo * p c z
theorem band_of_near {α β ι : Type} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, 1 ≤ d i) {p w : α → β → ℝ≥0∞} {K : ℝ} (hK : 0 < K)
    (h : ∀ c z, .ofReal (K * ∏ i, (1 - delta (d i))) * p c z ≤ w c z ∧ w c z ≤ .ofReal (K * ∏ i, (1 + delta (d i))) * p c z) :
    Band (.ofReal (loss d)) p w := by
  refine ⟨_, (ENNReal.ofReal_pos.mpr (mul_pos hK (prod_pos fun i _ => one_sub_delta_pos (hd i)))).ne', ENNReal.ofReal_ne_top,
    fun c z => ⟨(h c z).1, (h c z).2.trans_eq ?_⟩⟩
  rw [← ENNReal.ofReal_mul (loss_pos hd).le, loss, mul_left_comm, ← prod_mul_distrib]
  congr 3
  exact prod_congr rfl fun i _ => (div_mul_cancel₀ _ (one_sub_delta_pos (hd i)).ne').symm
theorem klein_band {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ} (hG : Good P d) :
    Band (.ofReal (loss d)) (fun c z => kleinFin n P c z) (wt P) :=
  let ⟨_, hK, h⟩ := klein_near n P d hG.pd hG.below hG.one
  band_of_near hG.one hK h
theorem each_band (n : ℕ) {d a : ℝ} (hd : 1 ≤ d) (ha : d ≤ a) :
    Band (.ofReal (loss fun _ : Fin n => d)) (fun (u : Fin n → ℝ) z => (each n fun i => gauss a (u i)) z) (wt (diagP fun _ => a)) := by
  have d0 : 0 < d := one_pos.trans_le hd
  have a0 : 0 < a := d0.trans_le ha
  refine band_of_near (fun _ => hd) (K := ∏ _i : Fin n, a * √(2 * Real.pi)) (prod_pos fun _ _ => by positivity) fun u z => ?_
  have hw : wt (diagP fun _ => a) u z = ∏ i, .ofReal (rho a (z i - u i)) := by
    rw [wt, form_diagP, ← ENNReal.ofReal_prod_of_nonneg fun i _ => (rho_pos _ _).le]
    simp only [rho, ← Real.exp_sum]
    congr 2
    rw [← sum_neg_distrib, sum_div]
    exact sum_congr rfl fun i _ => by ring
  have h1 : 0 ≤ 1 - delta d := (one_sub_delta_pos hd).le
  have h2 : 0 ≤ 1 + delta d := (one_add_delta_pos d).le
  rw [hw, each_apply, ← prod_mul_distrib, ← prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity,
    ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, ← prod_mul_distrib, ← prod_mul_distrib]
  exact ⟨prod_le_prod' fun i _ => (gauss_band d0 ha _ _).1, prod_le_prod' fun i _ => (gauss_band d0 ha _ _).2⟩
/-- A distribution in a band around a weight is near the normalized weight. -/
theorem ratio_of_band {β : Type} {p p' : PMF β} {w : β → ℝ≥0∞} {L k lo : ℝ≥0∞} (hp : ∀ z, p z = w z / L) (hL : L = ∑' z, w z)
    (h0 : lo ≠ 0) (ht : lo ≠ ⊤) (h : ∀ z, lo * p' z ≤ w z ∧ w z ≤ k * lo * p' z) : RatioLe k p p' := fun z => by
  have : lo ≤ L := by
    rw [hL, ← mul_one lo, ← p'.tsum_coe, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum fun z => (h z).1
  rw [hp]
  refine (ENNReal.div_le_div (h z).2 this).trans_eq ?_
  rw [mul_right_comm, mul_div_assoc, ENNReal.div_self h0 ht, mul_one]
end Common.Lattice
