import ExactTest.RingForms

/-! The mean square of the shadow errors' part of ξ, and the Markov radius. -/
open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Classical
namespace ExactLinearTest

/-- Squared Euclidean norm. -/
def sq2 {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2

theorem shi_sq {n : ℕ} (v : Fin n → ℝ) (y : Fin n) :
    ∑ j : Fin n, ((sh (-1))^[j] v y) ^ 2 = sq2 v := by
  cases n with
  | zero => exact y.elim0
  | succ n =>
    have h1 : ∀ (u : Fin (n + 1) → ℝ) (x : Fin (n + 1)), sh (-1) u (x + 1) ^ 2 = u x ^ 2 :=
      fun u x => by
        cases x using Fin.lastCases with
        | last => simp [sh]
        | cast i => rw [Fin.coeSucc_eq_succ]; simp [sh, Fin.init]
    have h2 : ∀ j x : Fin (n + 1), (sh (-1))^[j] v (x + j) ^ 2 = v x ^ 2 := fun j => by
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        intro x
        rw [Fin.val_succ, Function.iterate_succ_apply', ← Fin.coeSucc_eq_succ, ← add_assoc, h1]
        exact ih x
    rw [sq2, ← Equiv.sum_comp (Equiv.subLeft y) fun x => v x ^ 2]
    exact sum_congr rfl fun j _ => by rw [Equiv.subLeft_apply, ← h2 j, sub_add_cancel]

section Coef
variable {A : Type*} [CommRing A] [Nontrivial A] {k m : ℕ}

theorem coef_parts (s : ℕ) (hk : 0 < k) (hn : 0 < k * (s + 1)) (w : Rk A (k * (s + 1)))
    (j : Fin (s + 1)) (i : Fin k) : coef hk (parts s hk w j) i = coef hn w (finProdFinEquiv (i, j)) := by
  obtain ⟨c, rfl⟩ := (vec_bij hn).2 w
  have : parts s hk (vec _ c) = fun j => vec k fun i => c (finProdFinEquiv (i, j)) := by
    rw [← AddEquiv.eq_symm_apply]
    show _ = asm (emb (s + 1) k) (Zr A _) _
    simp only [vec, asm, map_sum, map_mul, map_pow, emb_Z, sum_mul]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [finProdFinEquiv_apply_val, emb, AdjoinRoot.lift_of]; ring
  rw [this, coef_vec, coef_vec]

theorem coef_mul_vec {n : ℕ} (hn : 0 < n) (a : Rk A n) (e : Fin n → A) (y : Fin n) :
    coef hn (a * vec n e) y = ∑ j : Fin n, (sh (-1))^[j] (coef hn a) y * e j := by
  have h := vec_Mv (coef hn a, 0) (e, 0)
  have z : vec n (0 : Fin n → A) = 0 := by simp [vec, asm]
  simp only [z, vec_coef, mul_zero, add_zero] at h
  rw [mul_comm, ← h, coef_vec]
  simp [Mv, mul_comm]
end Coef

theorem sq2_one {n : ℕ} (hn : 0 < n) : sq2 (coef hn (1 : Rk ℝ n)) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have : (1 : Rk ℝ (n + 1)) = vec (n + 1) (Fin.cons 1 0 : Fin (n + 1) → ℝ) := by
    simp [vec, asm, Fin.sum_univ_succ]
  rw [this, coef_vec]; simp [sq2, Fin.sum_univ_succ]

theorem sq2_hR {k m : ℕ} (s : ℕ) (hs : 0 < s) (hk : 0 < k) (hn : 0 < k * (s + 1)) (hkm : k = m + m)
    (h : Pair ℝ m) : sq2 (coef hn (hR s k h)) = sq2 h.1 + sq2 h.2 := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  subst hkm
  have pad : ∀ v : Fin m → ℝ, ∑ i, coef hk (vec (m + m) v) i ^ 2 = sq2 v := fun v => by
    have : vec (m + m) v = vec (m + m) (Fin.append v (0 : Fin m → ℝ)) := by
      simp only [vec, asm, Fin.sum_univ_add, Fin.append_left, Fin.append_right]; simp
    rw [this, coef_vec]
    simp only [sq2, Fin.sum_univ_add, Fin.append_left, Fin.append_right]; simp
  have e : parts (s + 1) hk (hR (s + 1) (m + m) h)
      = Fin.cons (vec _ h.1) (Fin.cons (vec _ h.2) 0) := by
    rw [← AddEquiv.eq_symm_apply]
    show _ = asm (emb (s + 1 + 1) (m + m)) (Zr ℝ _) _
    simp [asm, hR, Fin.sum_univ_succ, mul_comm]
  rw [sq2, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
  simp only [← coef_parts (s + 1) hk hn, e]
  simp [Fin.sum_univ_succ, pad]

theorem sq2_le {p m : ℕ} (v : Fin m → ℤ) (hv : ∀ j, 2 * |v j| < p) :
    sq2 (Int.castRingHom ℝ ∘ v) ≤ m * ((p - 1) / 2) ^ 2 := by
  refine (sum_le_card_nsmul _ _ (((p - 1) / 2) ^ 2 : ℝ) fun j _ => ?_).trans (by simp)
  have : ((2 * |v j| + 1 : ℤ) : ℝ) ≤ ((p : ℤ) : ℝ) := by exact_mod_cast hv j
  push_cast at this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simp only [Function.comp_apply, eq_intCast]; linarith) 2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Square integrable, pairwise independent, centred, of variance at most σ². -/
structure Noise {J : Type*} (μ : Measure Ω) (σ : ℝ) (e : J → Ω → ℝ) : Prop where
  l2 : ∀ j, MemLp (e j) 2 μ
  ind : Pairwise fun j j' => IndepFun (e j) (e j') μ
  mean : ∀ j, ∫ ω, e j ω ∂μ = 0
  var : ∀ j, variance (e j) μ ≤ σ ^ 2

theorem mean_sq {J : Type*} [Fintype J] {σ : ℝ} {e : J → Ω → ℝ} (N : Noise μ σ e) (a : J → ℝ) :
    Integrable (fun ω => (∑ j, a j * e j ω) ^ 2) μ ∧
      ∫ ω, (∑ j, a j * e j ω) ^ 2 ∂μ ≤ σ ^ 2 * ∑ j, a j ^ 2 := by
  have h2 := fun j => (N.l2 j).const_mul (a j)
  have hs := memLp_finsetSum univ fun j _ => h2 j
  refine ⟨hs.integrable_sq, ?_⟩
  have h0 : ∫ ω, ∑ j, a j * e j ω ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ => (h2 j).integrable (by norm_num)]
    simp [integral_const_mul, N.mean]
  have hv := IndepFun.variance_sum (s := univ) (fun j _ => h2 j) fun j _ j' _ hne =>
    (N.ind hne).comp (measurable_const_mul (a j)) (measurable_const_mul (a j'))
  rw [← variance_of_integral_eq_zero hs.aemeasurable h0,
    show (fun ω => ∑ j, a j * e j ω) = ∑ j, fun ω => a j * e j ω from by funext ω; simp, hv, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [variance_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (N.var j) (sq_nonneg _)

/-- **Mean square and Markov radius.** Row c (a0, a1, the rows of A) has shadow error E c, a sum of
at most M + 1 errors of its own pool (none, if the point is issued); h', r, the subsets are fixed. -/
theorem shadow_markov {p k m M : ℕ} {ι L : Type*} [Fintype ι] [Fintype L] (s : ℕ) (hs : 0 < s)
    (hk : 0 < k) (hn : 0 < k * (s + 1)) (hkm : k = m + m) {σ Br : ℝ} (hσ : 0 < σ)
    {e : (Fin 2 ⊕ ι) × L × Fin (k * (s + 1)) → Ω → ℝ} (N : Noise μ σ e)
    (S : Fin 2 ⊕ ι → Finset L) (hS : ∀ c, #(S c) ≤ M + 1) (h' : Pair ℤ m) (hH : InH p h')
    (r : ι → Rk ℝ (k * (s + 1))) (hr : ∑ c, sq2 (coef hn (r c)) ≤ Br ^ 2)
    (E : Fin 2 ⊕ ι → Ω → Rk ℝ (k * (s + 1)))
    (hE : ∀ c ω, E c ω = ∑ l ∈ S c, vec _ fun x => e (c, l, x) ω) (ξ : Ω → Fin k → ℝ)
    (hξ : ∀ ω, ξ ω = coef hk (br s hk (E (.inl 0) ω) + br s hk (hR s k (red ℝ h') * E (.inl 1) ω)
      + br s hk (r ⬝ᵥ fun c => E (.inr c) ω))) (Bh : ℝ) (hB : Bh = √k * (p - 1) / 2) :
    ∫ ω, sq2 (ξ ω) ∂μ ≤ k * σ ^ 2 * (M + 1) * (1 + Bh ^ 2 + Br ^ 2) ∧
      μ.real {ω | σ * √(2 * k * (M + 1) * (1 + Bh ^ 2 + Br ^ 2)) ≤ nrm (ξ ω)} ≤ 1 / 2 := by
  let a : Fin 2 ⊕ ι → Rk ℝ (k * (s + 1)) := Sum.elim ![1, hR s k (red ℝ h')] r
  let α : Fin k → (Fin 2 ⊕ ι) × L × Fin (k * (s + 1)) → ℝ := fun i j =>
    if j.2.1 ∈ S j.1 then (sh (-1))^[j.2.2] (coef hn (a j.1)) (finProdFinEquiv (i, 0)) else 0
  have e1 : ∀ ω i, ξ ω i = ∑ j, α i j * e j ω := fun ω i => by
    have : ξ ω = coef hk (parts s hk (∑ c, a c * E c ω) 0) := by
      rw [hξ, ← map_add, ← map_add]
      simp only [a, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, cons_val_zero,
        cons_val_one, one_mul]
      rfl
    rw [this, coef_parts s hk hn]
    simp only [hE, mul_sum, map_sum, Finset.sum_apply, coef_mul_vec, Fintype.sum_prod_type, α,
      ite_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
  have hBh : Bh ^ 2 = (m + m) * ((p - 1) / 2) ^ 2 := by
    rw [hB, mul_div_assoc, mul_pow, Real.sq_sqrt (by positivity), hkm]; push_cast; ring
  have ha : ∑ c, sq2 (coef hn (a c)) ≤ 1 + Bh ^ 2 + Br ^ 2 := by
    simp only [a, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, cons_val_zero,
      cons_val_one, sq2_one, sq2_hR s hs hk hn hkm, Pair.map]
    linarith [sq2_le _ hH.1, sq2_le _ hH.2]
  have e2 : ∀ i, ∑ j, α i j ^ 2 ≤ (M + 1) * (1 + Bh ^ 2 + Br ^ 2) := fun i => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
    simp only [Fintype.sum_prod_type, α, ite_pow, sum_ite_irrel, shi_sq, mul_sum, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul]
    exact sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hS c)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hint : Integrable (fun ω => sq2 (ξ ω)) μ := by
    simp only [sq2, e1]; exact integrable_finsetSum _ fun i _ => (mean_sq N (α i)).1
  have hms : ∫ ω, sq2 (ξ ω) ∂μ ≤ k * σ ^ 2 * (M + 1) * (1 + Bh ^ 2 + Br ^ 2) := by
    simp only [sq2, e1]
    rw [integral_finsetSum _ fun i _ => (mean_sq N (α i)).1]
    refine (sum_le_card_nsmul _ _ _ fun i _ => (mean_sq N (α i)).2.trans
      (mul_le_mul_of_nonneg_left (e2 i) (sq_nonneg σ))).trans (le_of_eq ?_)
    simp; ring
  refine ⟨hms, ?_⟩
  set T : ℝ := k * σ ^ 2 * (M + 1) * (1 + Bh ^ 2 + Br ^ 2) with hT
  have hT0 : 0 < T := by positivity
  have mk := (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω =>
    sum_nonneg fun _ _ => sq_nonneg _) hint (2 * T)).trans hms
  have sub : {ω | σ * √(2 * k * (M + 1) * (1 + Bh ^ 2 + Br ^ 2)) ≤ nrm (ξ ω)}
      ⊆ {ω | 2 * T ≤ sq2 (ξ ω)} := fun ω hω => by
    have h1 := pow_le_pow_left₀ (by positivity) (show _ ≤ nrm (ξ ω) from hω) 2
    rw [nrm, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
    show 2 * T ≤ ∑ i, ξ ω i ^ 2
    rw [hT]; linarith
  refine (measureReal_mono sub).trans (le_of_mul_le_mul_left (mk.trans (le_of_eq ?_)) (by positivity))
  ring

/-- Instance of Noise: independent standard Gaussians on any finite index set. -/
theorem noise_instance (J : Type*) [Fintype J] :
    Noise (Measure.pi fun _ : J => gaussianReal 0 1) 1 fun j ω => ω j := by
  have mp := fun j : J => measurePreserving_eval (fun _ : J => gaussianReal 0 1) j
  refine ⟨fun j => (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (mp j),
    fun j j' h => (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id).indepFun h,
    fun j => ?_, fun j => ?_⟩
  · have := integral_map (μ := Measure.pi fun _ : J => gaussianReal 0 1) (f := fun x : ℝ => x)
      (mp j).measurable.aemeasurable aestronglyMeasurable_id
    rw [(mp j).map_eq, integral_id_gaussianReal] at this
    exact this.symm
  · have := (mp j).variance_fun_comp (f := fun x : ℝ => x) aemeasurable_id
    simp only [variance_fun_id_gaussianReal] at this
    exact this.le.trans (by simp)

end ExactLinearTest
