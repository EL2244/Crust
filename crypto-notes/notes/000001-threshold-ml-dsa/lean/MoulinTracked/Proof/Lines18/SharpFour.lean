import MoulinTracked.Proof.Lines18.SharpMix
import MoulinTracked.Proof.Lines18.SharpT

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines18.Sharp

open Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def MJ (U : Matrix ι ι ℝ) : ℕ → MP ι →ₗ[ℝ] MP ι →ₗ[ℝ] ℝ
  | 0 => (LinearMap.mul ℝ ℝ).compl₁₂ (lcoeff ℝ 0) (lcoeff ℝ 0)
  | J + 1 => ∑ i, (MJ U J).compl₁₂ (dv (U i) ∘ₗ dv (U i)) (dv (U i) ∘ₗ dv (U i))

lemma ev_le_MJ {U : Matrix ι ι ℝ} (hU : Flat U) : ∀ (J : ℕ) (f : MP ι), f.IsHomogeneous (2 * J) →
    (J ! * 2 ^ J : ℝ) * ev (lin Uᵀ f) ≤ MJ U J f f
  | 0, f, hf => by
    have h := ev_le hU univ 0 f (fun _ _ i hi => absurd (mem_univ i) hi) hf
    rw [alg.eq_sum f f {0} fun m hm => mem_singleton.2 (by
      have := hf (mem_support_iff.1 hm)
      exact (Finsupp.degree_eq_zero_iff m).1 (by rw [Finsupp.degree_eq_weight_one]; exact this))] at h
    simpa [MJ, mfac] using h
  | J + 1, f, hf => by
    have h1 := ev_step (alg.lin_hom Uᵀ _ f hf)
    have h2 : ∀ i, (J ! * 2 ^ J : ℝ) * ev (pderiv i (pderiv i (lin Uᵀ f))) ≤
        MJ U J (dv (U i) (dv (U i) f)) (dv (U i) (dv (U i) f)) := fun i => by
      rw [dd_lin]
      exact ev_le_MJ hU J _ (alg.dv_hom _ _ _ (show (dv (U i) f).IsHomogeneous (2 * J + 1) from alg.dv_hom _ _ f hf))
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
    rw [← mul_sum] at h3
    have h4 := (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ J ! * 2 ^ J by positivity)).trans h3
    simp only [MJ, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply]
    refine le_trans (le_of_eq ?_) h4
    rw [Nat.factorial_succ]; push_cast; ring

variable {e : Fin 4 → ι}

noncomputable def emb (e : Fin 4 → ι) (a : Fin 4 → ℕ) : ι →₀ ℕ := ∑ j, Finsupp.single (e j) (a j)

lemma emb_at (he : Function.Injective e) (a : Fin 4 → ℕ) (j : Fin 4) : emb e a (e j) = a j := by
  simp [emb, Finsupp.finsetSum_apply, Finsupp.single_apply, he.eq_iff]

lemma emb_off (a : Fin 4 → ℕ) {i : ι} (hi : ∀ j, e j ≠ i) : emb e a i = 0 := by
  simp [emb, Finsupp.finsetSum_apply, hi]

lemma emb_dec (he : Function.Injective e) (a : Fin 4 → ℕ) (j : Fin 4) :
    emb e a - Finsupp.single (e j) 1 = emb e (dec a j) := by
  ext i
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, rfl⟩ := h
    simp only [Finsupp.coe_tsub, Pi.sub_apply, emb_at he, dec, Finsupp.single_apply, he.eq_iff, eq_comm (a := j)]
    split_ifs <;> simp
  · have h' : ∀ k, e k ≠ i := fun k hk => h ⟨k, hk⟩
    simp [emb_off _ h']

noncomputable def mon (e : Fin 4 → ι) (a : Fin 4 → ℕ) : MP ι := monomial (emb e a) 1

lemma dv_mon (he : Function.Injective e) (u : ι → ℝ) (a : Fin 4 → ℕ) :
    dv u (mon e a) = ∑ j, (u (e j) * a j) • mon e (dec a j) := by
  rw [AlgP.dv_apply, ← sum_subset (subset_univ (univ.image e)) fun i _ hi => by
    rw [mon, pderiv_monomial, emb_off a fun j h => hi (mem_image.2 ⟨j, mem_univ _, h⟩)]; simp,
    sum_image fun _ _ _ _ h => he h]
  refine sum_congr rfl fun j _ => ?_
  rw [mon, mon, pderiv_monomial, emb_dec he, emb_at he, smul_monomial, smul_monomial]
  simp

lemma dd_mon (he : Function.Injective e) (u : ι → ℝ) (a : Fin 4 → ℕ) :
    dv u (dv u (mon e a)) = ∑ j, ∑ k, (u (e j) * u (e k) * (a j * dec a j k)) • mon e (dec (dec a j) k) := by
  rw [dv_mon he, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, dv_mon he, smul_sum]
  exact sum_congr rfl fun k _ => by rw [smul_smul]; congr 1; ring

lemma bil (B : MP ι →ₗ[ℝ] MP ι →ₗ[ℝ] ℝ) (c c' : Fin 4 → Fin 4 → ℝ) (p q : Fin 4 → Fin 4 → MP ι) :
    B (∑ j, ∑ k, c j k • p j k) (∑ l, ∑ m, c' l m • q l m) = ∑ j, ∑ k, ∑ l, ∑ m, c j k * c' l m * B (p j k) (q l m) := by
  rw [map_sum B, LinearMap.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum B, LinearMap.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring

lemma four_le {U : Matrix ι ι ℝ} (hU : Flat U) (he : Function.Injective e) (j k l m : Fin 4) :
    |∑ i, U i (e j) * U i (e k) * (U i (e l) * U i (e m))| ≤ if orth j k l m then (0 : ℝ) else 1 / (Fintype.card ι : ℝ) := by
  have z : ∀ (a b c : Fin 4), b ≠ c → ∑ i, U i (e a) * U i (e a) * (U i (e b) * U i (e c)) = 0 := fun a b c h => by
    have h1 := congrFun (congrFun hU.orth (e b)) (e c)
    rw [Matrix.mul_apply, Matrix.one_apply_ne fun e' => h (he e')] at h1
    simp only [← pow_two, hU.flat, ← mul_sum]
    rw [show ∑ i, U i (e b) * U i (e c) = 0 from h1, mul_zero]
  split_ifs with h
  · simp only [orth, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rw [abs_nonpos_iff]
    rcases h with ((((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨rfl, h⟩
    exacts [z j _ _ h, (sum_congr rfl fun i _ => by ring).trans (z l _ _ h),
      (sum_congr rfl fun i _ => by ring).trans (z j _ _ h), (sum_congr rfl fun i _ => by ring).trans (z k _ _ h),
      (sum_congr rfl fun i _ => by ring).trans (z j _ _ h), (sum_congr rfl fun i _ => by ring).trans (z k _ _ h)]
  · have hH : (0 : ℝ) < Fintype.card ι := by
      have : Nonempty ι := ⟨e 0⟩
      exact_mod_cast Fintype.card_pos
    have two : ∀ i a b, |U i a * U i b| = 1 / Fintype.card ι := fun i a b => by
      rw [← Real.sqrt_sq_eq_abs, mul_pow, hU.flat, hU.flat, Real.sqrt_mul_self (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp only [abs_mul (U _ _ * U _ _), two, sum_const, card_univ, nsmul_eq_mul]
    field_simp

theorem MJ_le {U : Matrix ι ι ℝ} (hU : Flat U) (he : Function.Injective e) : ∀ (J : ℕ) (a b : Fin 4 → ℕ),
    |MJ U J (mon e a) (mon e b)| ≤ T J a b * (1 / Fintype.card ι) ^ J
  | 0, a, b => by
    simp only [MJ, LinearMap.compl₁₂_apply, lcoeff_apply, LinearMap.mul_apply', mon, coeff_monomial, T]
    split_ifs <;> simp
  | J + 1, a, b => by
    have e1 : MJ U (J + 1) (mon e a) (mon e b) = ∑ j, ∑ k, ∑ l, ∑ m,
        (∑ i, U i (e j) * U i (e k) * (U i (e l) * U i (e m))) * ((a j * dec a j k * (b l * dec b l m) : ℕ) *
          MJ U J (mon e (dec (dec a j) k)) (mon e (dec (dec b l) m))) := by
      simp only [MJ, LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply, dd_mon he, bil, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by push_cast; ring
    have e2 : (T (J + 1) a b : ℝ) = ∑ j, ∑ k, ∑ l, ∑ m, if orth j k l m then 0 else
        ((a j * dec a j k * (b l * dec b l m) : ℕ) : ℝ) * T J (dec (dec a j) k) (dec (dec b l) m) := by
      have s : ∀ f, s4 f = ∑ j, f j := fun f => (Fin.sum_univ_four f).symm
      simp only [T, s]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h1
      · simp [h1]
      refine sum_congr rfl fun k _ => ?_
      split_ifs with h2
      · simp [h2]
      refine sum_congr rfl fun l _ => ?_
      split_ifs with h3
      · simp [h3]
      refine sum_congr rfl fun m _ => ?_
      split_ifs with h4 h5
      · rfl
      · simp [h5]
      · rfl
    rw [e1, e2]
    simp only [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_))))
    rw [← sum_mul, abs_mul, abs_mul, Nat.abs_cast]
    refine (mul_le_mul (four_le hU he j k l m) (mul_le_mul_of_nonneg_left (MJ_le hU he J _ _) (Nat.cast_nonneg _))
      (by positivity) (by split_ifs <;> positivity)).trans (le_of_eq ?_)
    split_ifs <;> ring

theorem ev_mon {U : Matrix ι ι ℝ} (hU : Flat U) (he : Function.Injective e) (J : ℕ) (a : Fin 4 → ℕ)
    (ha : ∑ j, a j = 2 * J) :
    ev (lin Uᵀ (mon e a)) ≤ T J a a * (1 / Fintype.card ι) ^ J / (J ! * 2 ^ J) := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (ev_le_MJ hU J _ (isHomogeneous_monomial _ ?_)).trans ((le_abs_self _).trans (MJ_le hU he J a a))
  simp [emb, map_sum, ha]

end MoulinTracked.Proof.Lines18.Sharp
