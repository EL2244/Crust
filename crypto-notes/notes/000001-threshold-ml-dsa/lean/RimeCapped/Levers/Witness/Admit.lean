import RimeCapped.Levers.Witness.Claims
import RimeCapped.Witness.RowsAdmit
/-! # A bound on Ω for the vector flat, with a lighter row 0 -/
noncomputable section
namespace RimeCapped.Levers.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Real Matrix Common Negacyclic
open RimeCapped.Wit hiding flat auto bit term terms
variable {n m N : ℕ}

/-- The exponent of the bound, for weights that sum to D and lie under k, or k + δ at i of the n places. -/
def expo (k δ τ w s1 s2 q1 q2 n i D : ℝ) : ℝ := w * D - τ * n +
  (k ^ 2 * n * s2 + 2 * k * δ * i * s2 + δ ^ 2 * i * q2 - 2 * τ * w * D + τ ^ 2 * n) / (1 - 2 * (k * s1 + δ * q1 - τ))
theorem part (C : Matrix (Fin N) (Fin N) ℝ) (J : Finset (Fin N)) {d : Fin N → ℝ} {k δ τ w s1 s2 q1 q2 : ℝ} (hk : 0 ≤ k) (hδ : 0 ≤ δ) (hq : 0 ≤ q1)
    (hd : ∀ p, 0 ≤ d p ∧ d p ≤ k + if p ∈ J then δ else 0) (diag : ∀ p, (C * Cᵀ) p p = w)
    (peak : ∀ x, ∑ p, (C *ᵥ x) p ^ 2 ≤ s1 * (x ⬝ᵥ x)) (r2 : ∀ p, ∑ p', (C * Cᵀ) p p' ^ 2 ≤ s2) (j1 : ∀ p ∈ J, ∑ p' ∈ J, |(C * Cᵀ) p p'| ≤ q1)
    (j2 : ∀ p ∈ J, ∑ p' ∈ J, (C * Cᵀ) p p' ^ 2 ≤ q2) (L0 : 0 ≤ k * s1 + δ * q1 - τ) (L1 : 2 * (k * s1 + δ * q1 - τ) < 1) :
    ∫⁻ x, .ofReal (exp (∑ p, d p * (C *ᵥ x) p ^ 2 - τ * (x ⬝ᵥ x))) ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) ≤
      .ofReal (exp (expo k δ τ w s1 s2 q1 q2 N #J (∑ p, d p))) := by
  set G := C * Cᵀ with hG
  let u : Fin N → ℝ := fun p => k + if p ∈ J then δ else 0
  let W := Cᵀ * diagonal d * C
  have sym (p p') : G p' p = G p p' := by simp only [hG, mul_apply, transpose_apply, mul_comm]
  have form (x) : x ⬝ᵥ (W - τ • 1) *ᵥ x = ∑ p, d p * (C *ᵥ x) p ^ 2 - τ * (x ⬝ᵥ x) := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]
    simp only [dotProduct, mulVec_diagonal, sq]
    congr 1; exact sum_congr rfl fun _ _ => by ring
  have split (f : Fin N → ℝ) : ∑ p, u p * f p = k * ∑ p, f p + δ * ∑ p ∈ J, f p := by
    simp only [u, add_mul, sum_add_distrib, ite_mul, zero_mul, mul_sum, sum_ite_mem, univ_inter]
  have up (f : Fin N → ℝ) (h : ∀ p, 0 ≤ f p) : ∑ p, d p * f p ≤ ∑ p, u p * f p := sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hd p).2 (h p)
  have t1 : W.trace = w * ∑ p, d p := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← hG, trace, mul_sum]
    simp only [Matrix.diag_apply, mul_diagonal, diag]
  have t2 : (W * W).trace ≤ k ^ 2 * N * s2 + 2 * k * δ * #J * s2 + δ ^ 2 * #J * q2 := by
    have : (W * W).trace = ∑ p, d p * ∑ p', d p' * G p p' ^ 2 := by
      rw [show W * W = Cᵀ * (diagonal d * G * diagonal d * C) by simp only [W, hG, Matrix.mul_assoc], trace_mul_comm, Matrix.mul_assoc, ← hG, trace]
      refine sum_congr rfl fun p _ => ?_
      simp only [Matrix.diag_apply, mul_apply (M := diagonal d * G * diagonal d), mul_diagonal, diagonal_mul, mul_sum, sym p]
      exact sum_congr rfl fun _ _ => by ring
    have le : ∑ p, d p * ∑ p', d p' * G p p' ^ 2 ≤ ∑ p, u p * ∑ p', u p' * G p p' ^ 2 :=
      (up _ fun p => sum_nonneg fun p' _ => mul_nonneg (hd p').1 (sq_nonneg _)).trans
        (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (up _ fun _ => sq_nonneg _) ((hd p).1.trans (hd p).2))
    have a : ∑ p, ∑ p', G p p' ^ 2 ≤ N * s2 := (sum_le_sum fun p _ => r2 p).trans_eq (by simp)
    have b : ∑ p ∈ J, ∑ p', G p p' ^ 2 ≤ #J * s2 := (sum_le_sum fun p _ => r2 p).trans_eq (by simp)
    have b' : ∑ p, ∑ p' ∈ J, G p p' ^ 2 ≤ #J * s2 := by rw [sum_comm]; simpa only [sym] using b
    have c : ∑ p ∈ J, ∑ p' ∈ J, G p p' ^ 2 ≤ #J * q2 := (sum_le_sum j2).trans_eq (by simp)
    refine this.trans_le (le.trans ?_)
    simp only [split, sum_add_distrib, ← mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg hk hk), mul_le_mul_of_nonneg_left b (mul_nonneg hk hδ),
      mul_le_mul_of_nonneg_left b' (mul_nonneg hk hδ), mul_le_mul_of_nonneg_left c (mul_nonneg hδ hδ)]
  have := quadratic N (W - τ • 1) _ (by simp [W, transpose_mul, Matrix.mul_assoc]) (fun x => ?_) L0 L1
  · simp only [form] at this
    refine this.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_))
    simp only [expo, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, trace_sub, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul, t1]
    gcongr
    linarith
  · have := up _ fun p => sq_nonneg ((C *ᵥ x) p)
    rw [split] at this
    rw [form]
    nlinarith [mul_le_mul_of_nonneg_left (peak x) hk, mul_le_mul_of_nonneg_left (gersh C J hq j1 x) hδ]

/-- The coefficients of flat times its conjugate. -/
def shifts (k : Fin 256) : ℤ := [48, -1, 1, 0, 0, -1, 0, 0, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, -1, 1, -1, -1, -1, -2, 1, 0, -1, 1, 0, 2, 1, 2, -3, -2, 1, 0, 0, -1, 0, 0, -1, 3, 2, -1, 2, -4, 2, 0, 2, 4, 0, -2, 0, -2, 0, -1, -2, -1, 1, 1, -2, 2, 0, 0, -1, -1, -1, -1, -1, 0, 1, -1, 1, 0, 1, -2, -2, 2, 0, -1, 2, 2, 2, 0, 0, -1, 0, 1, 0, 0, -1, 0, -1, -1, -2, -1, 1, -1, 1, 1, 1, 0, 2, 2, 0, -2, 0, 1, -2, 1, -1, -2, 2, -2, -1, -1, 3, 3, 1, 0, -1, -3, -3, 1, 1, 2, -2, 2, 1, -1, 2, -1, 0, 2, 0, -2, -2, 0, -1, -1, -1, 1, -1, 1, 2, 1, 1, 0, 1, 0, 0, -1, 0, 1, 0, 0, -2, -2, -2, 1, 0, -2, 2, 2, -1, 0, -1, 1, -1, 0, 1, 1, 1, 1, 1, 0, 0, -2, 2, -1, -1, 1, 2, 1, 0, 2, 0, 2, 0, -4, -2, 0, -2, 4, -2, 1, -2, -3, 1, 0, 0, 1, 0, 0, -1, 2, 3, -2, -1, -2, 0, -1, 1, 0, -1, 2, 1, 1, 1, -1, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 0, 0, 1, 0, 0, -1, 1].getD k 0
/-- The coefficients of flat from two masks of bits. -/
def bit (k : ℕ) : ℤ := ((14474042428215825624416963564802818351602418114084776112128656775177228649496 >>> k % 2 : ℕ) : ℤ) -
  (904634334571340775897973821512701193673892719981412654904197189663497125890 >>> k % 2 : ℕ)
def term (k e : ℕ) : ℤ := (if e ≤ k then bit (k - e) else -bit (k + 256 - e)) * if e = 0 then bit 0 else -bit (256 - e)
def terms (k : ℕ) : ℕ → ℤ | 0 => 0 | e + 1 => terms k e + term k e
theorem flat_bit : ∀ k, flat k = bit k := by decide +kernel
theorem terms_shifts : ∀ k : Fin 256, terms k 256 = shifts k := by decide +kernel
theorem flat_shifts : mul flat (conj flat) = shifts := funext fun k => by
  have t (e) : terms k e = ∑ i ∈ range e, term k i := by induction e <;> simp [terms, sum_range_succ, *]
  rw [← terms_shifts, t, mul, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun e _ => ?_
  have := k.2; have := e.2
  simp only [term, conj, flat_bit, Fin.le_def, Fin.ext_iff, Fin.val_zero, Fin.sub_def, Fin.neg_def]
  congr 1 <;> split_ifs <;> first | rfl | (congr 1; omega) | (congr 2; omega)
theorem shifts_sums : ∑ k, |shifts k| = 304 ∧ ∑ k, |shifts k| ^ 2 = 2764 := by decide +kernel
theorem shifts_near : ∀ i : Fin 256, i.val < 34 → ∑ j with j.val < 34, |shifts (i - j)| ≤ 66 ∧ ∑ j with j.val < 34, |shifts (i - j)| ^ 2 ≤ 2324 := by
  decide +kernel
theorem gram_diag (p : Fin (n * 256)) : (times n flat * (times n flat)ᵀ) p p = 48 := by
  obtain ⟨⟨r, i⟩, rfl⟩ := finProdFinEquiv.surjective p
  rw [gram_apply, if_pos rfl, flat_shifts, ent, if_pos le_rfl, sub_self, show shifts 0 = 48 by decide +kernel]; norm_num
theorem gram_all (p : Fin (n * 256)) : ∑ p', |(times n flat * (times n flat)ᵀ) p p'| ≤ 304 ∧ ∑ p', (times n flat * (times n flat)ᵀ) p p' ^ 2 ≤ 2764 := by
  have a := gram_sum flat (|·|) abs_zero (fun _ => True) p
  have b := gram_sum flat (|·| ^ 2) (by simp) (fun _ => True) p
  simp only [filter_true, flat_shifts, ← Int.cast_abs, abs_ent, sq_abs] at a b
  rw [a, b]
  exact ⟨((Equiv.subLeft p.modNat).sum_comp fun k => ((|shifts k| : ℤ) : ℝ)).trans_le (by exact_mod_cast shifts_sums.1.le),
    ((Equiv.subLeft p.modNat).sum_comp fun k => ((|shifts k| : ℤ) : ℝ) ^ 2).trans_le (by exact_mod_cast shifts_sums.2.le)⟩
theorem gram_near {J : Finset (Fin (n * 256))} (hJ : ∀ p ∈ J, p.modNat.val < 34) (p : Fin (n * 256)) (hp : p ∈ J) :
    ∑ p' ∈ J, |(times n flat * (times n flat)ᵀ) p p'| ≤ 66 ∧ ∑ p' ∈ J, (times n flat * (times n flat)ᵀ) p p' ^ 2 ≤ 2324 := by
  have a := gram_sum flat (|·|) abs_zero (·.val < 34) p
  have b := gram_sum flat (|·| ^ 2) (by simp) (·.val < 34) p
  simp only [flat_shifts, ← Int.cast_abs, abs_ent, sq_abs] at a b
  have s : J ⊆ ({p' | p'.modNat.val < 34} : Finset (Fin (n * 256))) := fun j h => mem_filter.2 ⟨mem_univ _, hJ j h⟩
  obtain ⟨u, v⟩ := shifts_near _ (hJ p hp)
  exact ⟨(sum_le_sum_of_subset_of_nonneg s fun _ _ _ => abs_nonneg _).trans (a.trans_le (by exact_mod_cast u)),
    (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _).trans (b.trans_le (by exact_mod_cast v))⟩
/-- The product by flat stretches squared lengths by at most s. -/
def Under (s : ℝ) : Prop := ∀ n (x : Fin (n * 256) → ℝ), ∑ p, (times n flat *ᵥ x) p ^ 2 ≤ s * (x ⬝ᵥ x)
theorem under_sums : Under 304 := fun _ => gersh _ univ (by norm_num) fun p _ => (gram_all p).1
theorem flat_peak : Peak 490 flat := fun v => by
  have := under_sums 1 v
  rw [times_mulVec, ← energy_eq_dot] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by norm_num) (energy_nonneg v))
theorem measurable_form (d : Fin (n * 256) → ℝ) (t : ℝ) :
    Measurable fun x : Vec n ℝ => ENNReal.ofReal (exp (∑ p, d p * scale flat x p ^ 2 - t * energy x)) := by
  simp only [← times_mulVec, mulVec, dotProduct, energy]; fun_prop
/-- One part of the piece, of variance v, with the weights d. -/
theorem flat_part {s : ℝ} (hs : Under s) {J : Finset (Fin (n * 256))} (hJ : ∀ p ∈ J, p.modNat.val < 34) {d : Fin (n * 256) → ℝ} {v k δ t : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hd : ∀ p, 0 ≤ d p ∧ d p ≤ k + if p ∈ J then δ else 0) (L0 : 0 ≤ v * k * s + v * δ * 66 - v * t) (L1 : 2 * (v * k * s + v * δ * 66 - v * t) < 1) :
    ∫⁻ x, .ofReal (exp (∑ p, d p * scale flat x p ^ 2 - t * energy x)) ∂normal n √v ≤
      .ofReal (exp (expo (v * k) (v * δ) (v * t) 48 s 2764 66 2324 (n * 256 : ℕ) #J (v * ∑ p, d p))) := by
  have := part (times n flat) J (d := fun p => v * d p) (mul_nonneg hv hk) (mul_nonneg hv hδ) (by norm_num)
    (fun p => ⟨mul_nonneg hv (hd p).1, (mul_le_mul_of_nonneg_left (hd p).2 hv).trans_eq (by split_ifs <;> ring)⟩) gram_diag
    (hs n) (fun p => (gram_all p).2) (fun p hp => (gram_near hJ p hp).1) (fun p hp => (gram_near hJ p hp).2) L0 L1
  rw [← mul_sum] at this
  rw [normal_scale (measurable_form _ t)]
  refine le_of_eq_of_le (lintegral_congr fun y => ?_) this
  simp only [← times_mulVec, mulVec_smul, energy_eq_dot, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt hv]
  congr 3
  · exact sum_congr rfl fun p _ => by ring
  · rw [← mul_assoc √v, mul_self_sqrt hv]; ring
end RimeCapped.Levers.Wit
