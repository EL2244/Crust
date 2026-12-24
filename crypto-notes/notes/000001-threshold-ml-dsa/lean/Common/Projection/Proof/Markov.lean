import Common.Projection.Statement
import Common.Projection.Proof.RowBound
import Common.Projection.Proof.Wide
/-! # The projection lemma: Markov's bound over independent rows

A row of the matrix has a mean of Theta at most rho = 0.54109. Markov's bound on the product of Theta over k independent
rows gives exp(2.5 c) rho^k. -/
open scoped BigOperators Real ENNReal

namespace Common.Projection
open Classical

theorem cm_eq_valMinAbs {M : ℕ} (hM : 0 < M) (x : ℤ) : cm M x = (x : ZMod M).valMinAbs := by
  have : NeZero M := ⟨by omega⟩
  have h := ZMod.val_intCast (n := M) x
  rw [ZMod.valMinAbs_def_pos, cm]
  have h2 : 2 * (x % (M : ℤ)) ≤ M ↔ (x : ZMod M).val ≤ M / 2 := by omega
  split_ifs <;> omega

theorem exp_le_prod_theta {a : ℝ} (ha : 0 < a) (Q : ℕ) (hQ : 0 < Q) {κ : Type} [Fintype κ] (w : κ → ℤ) :
    Real.exp (-a * nsq Q w) ≤ ∏ r, theta a Q (w r : ℝ) := by
  unfold nsq
  rw [Finset.mul_sum, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun r _ => (Real.exp_pos _).le) (fun r _ => theta_ge_cm ha Q hQ (w r))

/-- One row, over any finite index. -/
theorem row_le {ι : Type} [Fintype ι] (M : ℕ) {b : ℝ} (hb : 0 < b) (h4 : 4 * b ≤ M) (v : ι → ℤ) (y : ℤ)
    (hv : b ^ 2 ≤ nsq M v) :
    ∑ r : ι → Fin 4, theta (sc b) M ((∑ i, tdec (r i) * v i + y : ℤ) : ℝ) ≤ 4 ^ Fintype.card ι * rho := by
  let e := Fintype.equivFin ι
  have h := rowBound_of caseC_holds (Fintype.card ι) M b hb h4 (v ∘ e.symm) y (by
    unfold nsq at hv ⊢
    rwa [show ∑ i, ((cm M ((v ∘ e.symm) i) : ℤ) : ℝ) ^ 2 = ∑ i, ((cm M (v i) : ℤ) : ℝ) ^ 2 from
      e.symm.sum_comp (fun i => ((cm M (v i) : ℤ) : ℝ) ^ 2)])
  rw [div_le_iff₀ (by positivity)] at h
  calc _ = ∑ r : Fin (Fintype.card ι) → Fin 4,
        theta (sc b) M ((∑ i, tdec (r i) * (v ∘ e.symm) i + y : ℤ) : ℝ) := by
        refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ (fun r => ?_)
        simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
        rw [e.symm.sum_comp (fun i => tdec (r i) * v i)]
    _ ≤ _ := by linarith


theorem claimAt_of (r : ℝ) (hrow : ∀ {ι : Type} [Fintype ι] (M : ℕ) {b : ℝ}, 0 < b → 4 * b ≤ M →
    ∀ (v : ι → ℤ) (y : ℤ), b ^ 2 ≤ nsq M v →
    ∑ u : ι → Fin 4, theta (sc b) M ((∑ i, tdec (u i) * v i + y : ℤ) : ℝ) ≤ 4 ^ Fintype.card ι * r) :
    ClaimAt r := by
  intro k c b ι _ M v o hb hc h4 hv
  have hMr : (0 : ℝ) < M := by linarith
  have hM : 0 < M := by exact_mod_cast hMr
  have hcm : ∀ x : ℤ, ((x : ZMod M).valMinAbs : ℝ) = ((cm M x : ℤ) : ℝ) := fun x => by
    rw [cm_eq_valMinAbs hM]
  have hns : ∀ {κ : Type} [Fintype κ] (z : κ → ℤ), ((normSq M z : ℤ) : ℝ) = nsq M z := fun z => by
    unfold normSq nsq; rw [Int.cast_sum]; simp only [Int.cast_pow, hcm]
  have ha : 0 < sc b := sc_pos hb
  set K := Real.exp (5 / 2 * c) with hK
  let w : (Fin k → ι → Fin 4) → Fin k → ℤ := fun u r => ∑ i, tdec (u r i) * v i + o r
  let f : (Fin k → ι → Fin 4) → ℝ := fun u => ∏ r, theta (sc b) M (w u r : ℝ)
  have hf0 : ∀ u, 0 ≤ f u := fun u => Finset.prod_nonneg fun r _ => theta_nonneg _ _ _
  have hv' : b ^ 2 ≤ nsq M v := by rw [← hns]; exact hv
  have himg : ∀ u, image u v o = w u := fun u => rfl
  have hpt : ∀ u : Fin k → ι → Fin 4,
      (if ((normSq M (image u v o) : ℤ) : ℝ) ≤ c * b ^ 2 then (1 : ℝ≥0∞) else 0) ≤ ENNReal.ofReal (K * f u) := by
    intro u
    split_ifs with hE
    · rw [ENNReal.one_le_ofReal]
      have h1 := exp_le_prod_theta ha M hM (w u)
      have hn : nsq M (w u) ≤ c * b ^ 2 := by rw [← hns, ← himg]; exact hE
      have h2 : Real.exp (-(sc b * (c * b ^ 2))) ≤ Real.exp (-sc b * nsq M (w u)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hc' : sc b * (c * b ^ 2) = 5 / 2 * c := by unfold sc; field_simp
      rw [hc'] at h2
      have h3 : Real.exp (-(5 / 2 * c)) * K = 1 := by rw [hK, ← Real.exp_add]; simp
      nlinarith [Real.exp_pos (5 / 2 * c), hf0 u]
    · positivity
  have hrow' : ∀ j : Fin k, ∑ row : ι → Fin 4, theta (sc b) M ((∑ i, tdec (row i) * v i + o j : ℤ) : ℝ) ≤
      4 ^ Fintype.card ι * r := fun j => hrow M hb h4 v (o j) hv'
  have hsum : ∑ u, f u =
      ∏ r : Fin k, ∑ row : ι → Fin 4, theta (sc b) M ((∑ i, tdec (row i) * v i + o r : ℤ) : ℝ) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hbound : ∑ u, f u ≤ (4 ^ Fintype.card ι * r) ^ k := by
    rw [hsum, show (4 ^ Fintype.card ι * r) ^ k = ∏ _r : Fin k, (4 ^ Fintype.card ι * r : ℝ) by simp]
    exact Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun _ _ => theta_nonneg _ _ _) (fun j _ => hrow' j)
  have hcard : (Fintype.card (Fin k → ι → Fin 4) : ℝ≥0∞) =
      ENNReal.ofReal (((4 : ℝ) ^ Fintype.card ι) ^ k) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp
  unfold shrinks mean
  rw [tsum_fintype]
  calc ∑ u, PMF.uniformOfFintype (Fin k → ι → Fin 4) u * _
      ≤ ∑ u, (Fintype.card (Fin k → ι → Fin 4) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (K * f u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [PMF.uniformOfFintype_apply]
        gcongr
        exact hpt u
    _ = (Fintype.card (Fin k → ι → Fin 4) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (K * ∑ u, f u) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun u _ => mul_nonneg (Real.exp_pos _).le (hf0 u)]
    _ ≤ (Fintype.card (Fin k → ι → Fin 4) : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal (((4 : ℝ) ^ Fintype.card ι) ^ k * (K * r ^ k)) := by
        gcongr _ * ENNReal.ofReal ?_
        calc K * ∑ u, f u ≤ K * (4 ^ Fintype.card ι * r) ^ k :=
              mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
          _ = ((4 : ℝ) ^ Fintype.card ι) ^ k * (K * r ^ k) := by ring
    _ = ENNReal.ofReal (K * r ^ k) := by
        rw [ENNReal.ofReal_mul (by positivity), hcard, ← mul_assoc, ENNReal.inv_mul_cancel
          (by simp) (by simp), one_mul]

theorem use_of {k : ℕ} {c r e : ℝ} (h : ClaimAt r) (hc : 0 ≤ c) (he : Real.exp (5 / 2 * c) * r ^ k ≤ (2 : ℝ) ^ e) :
    Use k c (2 ^ e) := fun b ι _ M v o hb h4 hv => by
  refine (h k c b ι M v o hb hc h4 hv).trans ((ENNReal.ofReal_le_ofReal he).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]; simp

end Common.Projection
