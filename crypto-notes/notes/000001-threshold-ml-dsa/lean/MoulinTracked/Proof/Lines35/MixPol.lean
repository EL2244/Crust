import MoulinTracked.Proof.Lines35.LibNamesL2A
import MoulinTracked.Proof.Lines35.LibNamesYC
import MoulinTracked.Proof.Lines35.MixQuart

open MeasureTheory Matrix Finset MvPolynomial
open scoped BigOperators Classical Nat NNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Mix

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names

variable {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℝ}

lemma sum_sign {I : Type} [Fintype I] [DecidableEq I] (k : I → ℕ) :
    ∑ ε : I → Bool, ∏ i, sgn ε i ^ (k i + 1) = ∏ i, if Odd (k i) then (2 : ℝ) else 0 := by
  have := prod_univ_sum (fun _ : I => (univ : Finset Bool)) fun i b => (if b then (1 : ℝ) else -1) ^ (k i + 1)
  rw [Fintype.piFinset_univ] at this
  refine this.symm.trans (prod_congr rfl fun i _ => ?_)
  rcases Nat.even_or_odd (k i) with h | h
  · simp [h.add_one.neg_one_pow, Nat.not_odd_iff_even.2 h]
  · simp [h.add_one.neg_one_pow, h]

theorem polar {I : Type} [Fintype I] [DecidableEq I] (x : I → MP ι) :
    ∑ ε : I → Bool, (∏ i, sgn ε i) • (∑ i, sgn ε i • x i) ^ Fintype.card I =
      ((2 : ℝ) ^ Fintype.card I * (Fintype.card I)!) • ∏ i, x i := by
  have e : ∀ ε : I → Bool, (∏ i, sgn ε i) • (∑ i, sgn ε i • x i) ^ Fintype.card I =
      ∑ k ∈ piAntidiag univ (Fintype.card I), ((∏ i, sgn ε i ^ (k i + 1)) * Nat.multinomial univ k) • ∏ i, x i ^ k i := by
    intro ε
    rw [sum_pow_eq_sum_piAntidiag, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [smul_eq_C_mul, mul_pow, prod_mul_distrib, map_mul, map_prod, map_pow, map_natCast, pow_succ]
    ring
  simp only [e]
  rw [sum_comm]
  simp only [← sum_smul, ← sum_mul, sum_sign]
  rw [sum_eq_single (fun _ => 1)]
  · simp [Nat.multinomial]
  · intro k hk hne
    obtain ⟨i, hi⟩ : ∃ i, ¬ Odd (k i) := by
      by_contra hc
      have h1 : ∀ i ∈ univ, 1 ≤ k i := fun i _ => (by_contra fun h => hc ⟨i, h⟩ : Odd (k i)).pos
      have h2 : ∑ _i : I, 1 = ∑ i, k i := by rw [show ∑ i, k i = _ from (mem_piAntidiag.1 hk).1]; simp
      exact hne (funext fun i => ((sum_eq_sum_iff_of_le h1).1 h2 i (mem_univ i)).symm)
    rw [prod_eq_zero (mem_univ i) (if_neg hi), zero_mul, zero_smul]
  · intro h; exact absurd (mem_piAntidiag.2 ⟨by simp, fun _ _ => mem_univ _⟩) h

noncomputable def ss {k : ℕ} (e : Fin k → Bool) : ℝ := ∑ j, sgn e j

def PsiOK (z : ℝ) (t ψ : ℕ → ℝ) (k : ℕ) : Prop := 0 < t k ∧
  ∑ e : Fin k → Bool, Real.exp ((t k * ss e) ^ 2) * (if ss e = 0 then 1 else z) ≤ 2 ^ k * (ψ k * t k ^ k)

lemma lin_lf (U : Matrix ι ι ℝ) (θ : ι → ℝ) : lin Uᵀ (lf θ) = lf (U *ᵥ θ) := by
  simp only [lf, lin, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, transpose_apply, mulVec, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring

theorem mono_le (hU : Flat U) {h z Lam : ℝ} (h0 : 0 ≤ h) (h4 : Four U h) {J p : ℕ} (hJ : 1 ≤ J) (hp : Even p)
    (hp0 : p ≠ 0) (hL : PolOK (Fintype.card ι) J p h z Lam) {t ψ : ℕ → ℝ} (hψ : ∀ k ≤ 2 * J, PsiOK z t ψ k)
    (m : ι → ℕ) (hm : ∑ a, m a = 2 * J) :
    nrm (γ ι) p (Pi (rot U (Hm m))) ≤ Lam * ∏ a, ψ (m a) / √((m a)! : ℝ) := by
  have mle : ∀ a, m a ≤ 2 * J := fun a => hm ▸ single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ a)
  have t0 : ∀ a, 0 < t (m a) := fun a => (hψ _ (mle a)).1
  let I := Σ a : ι, Fin (m a)
  have hI : Fintype.card I = 2 * J := by simp [I, hm]
  let θ : (I → Bool) → ι → ℝ := fun ε a => t (m a) * ss fun j => ε ⟨a, j⟩
  set c : ℝ := 2 ^ (2 * J) * (2 * J)! * ((∏ a, t (m a) ^ m a) * ∏ a, √((m a)! : ℝ)) with hc
  have c1 : 0 < ∏ a, t (m a) ^ m a := prod_pos fun a _ => pow_pos (t0 a) _
  have c2 : 0 < ∏ a, √((m a)! : ℝ) := prod_pos fun a _ => by positivity
  have c0 : 0 < c := by positivity
  have e1 : ∑ ε : I → Bool, (∏ i, sgn ε i) • lf (θ ε) ^ (2 * J) =
      (2 ^ (2 * J) * (2 * J)! * ∏ a, t (m a) ^ m a : ℝ) • monomial (Finsupp.equivFunOnFinite.symm m) (1 : ℝ) := by
    have := polar (fun i : I => t (m i.1) • (X i.1 : MP ι))
    rw [hI] at this
    rw [mul_smul _ (∏ a, t (m a) ^ m a)]
    convert this using 2
    · rename_i ε _
      congr 2
      rw [lf, Fintype.sum_sigma]
      refine sum_congr rfl fun a _ => ?_
      simp only [θ, ss, sgn, smul_eq_C_mul, map_mul, map_sum, mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by ring
    · rw [Fintype.prod_sigma, ← mono_eq]
      simp only [smul_eq_C_mul, prod_const, card_univ, Fintype.card_fin, mul_pow, prod_mul_distrib, map_prod, map_pow]
  have e2 : Hm m = fun x => ∑ ε : I → Bool, (c⁻¹ * ∏ i, sgn ε i) * wick (lf (θ ε) ^ (2 * J)) x := by
    funext x
    have := congrArg (fun q => wick q x) e1
    simp only [(wickS0 ι).sum, (wickS0 ι).smul, wick_monomial, Finsupp.equivFunOnFinite_symm_apply_apply] at this
    simp only [mul_assoc, ← mul_sum, this, Hm, Moulin.Proof.Renyi.h, prod_div_distrib, hc]
    field_simp
  have e3 : Pi (rot U (Hm m)) = fun y => ∑ ε : I → Bool,
      (c⁻¹ * ∏ i, sgn ε i) * wick (piP (lf (U *ᵥ θ ε) ^ (2 * J))) y := by
    funext y
    rw [e2, pi_rot_sum]
    exact sum_congr rfl fun ε _ => by rw [(wickS0 ι).pi_rot U _ hU.orth, map_pow, lin_lf]
  have hcard : ∀ ε, (univ.filter fun a => θ ε a ≠ 0).card ≤ 2 * J := fun ε => by
    rw [← hm, card_eq_sum_ones, sum_filter]
    refine sum_le_sum fun a _ => ?_
    split_ifs with h
    · refine Nat.one_le_iff_ne_zero.2 fun h0 => h ?_
      have : IsEmpty (Fin (m a)) := by rw [h0]; infer_instance
      simp [θ, ss]
    · exact Nat.zero_le _
  have e4 : ∑ ε : I → Bool, Real.exp (∑ a, θ ε a ^ 2) * z ^ (univ.filter fun a => θ ε a ≠ 0).card =
      ∏ a, ∑ e : Fin (m a) → Bool, Real.exp ((t (m a) * ss e) ^ 2) * (if ss e = 0 then 1 else z) := by
    rw [prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.piCurry fun (a : ι) (_ : Fin (m a)) => Bool).sum_comp]
    refine sum_congr rfl fun ε _ => ?_
    rw [prod_mul_distrib, Real.exp_sum, ← prod_const, prod_filter]
    refine congrArg₂ (· * ·) rfl (prod_congr rfl fun a _ => ?_)
    show (if t (m a) * ss (fun j => ε ⟨a, j⟩) ≠ 0 then z else 1) = if ss (fun j => ε ⟨a, j⟩) = 0 then 1 else z
    simp [(t0 a).ne']
  have hs : ∀ ε : I → Bool, |c⁻¹ * ∏ i, sgn ε i| = c⁻¹ := fun ε => by
    rw [abs_mul, abs_prod, prod_eq_one fun i _ => by unfold sgn; split_ifs <;> simp, mul_one, abs_of_pos (inv_pos.2 c0)]
  rw [e3]
  refine (L4P.nrm_sum_le (γ ι) p (by omega) univ _ fun ε _ => ((wickS0 ι).memLp _ _).const_mul _).trans ?_
  have pp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  calc _ ≤ ∑ ε : I → Bool, c⁻¹ * ((2 * J)! * (Lam * (Real.exp (∑ a, θ ε a ^ 2) *
        z ^ (univ.filter fun a => θ ε a ≠ 0).card))) := sum_le_sum fun ε _ => by
        rw [nrm_const_mul pp _ ((wickS0 ι).cont _).aestronglyMeasurable, hs]
        exact mul_le_mul_of_nonneg_left (vec_le hU h0 h4 hJ hp hp0 hL _ (hcard ε)) (inv_pos.2 c0).le
    _ ≤ c⁻¹ * ((2 * J)! * (Lam * ∏ a, 2 ^ m a * (ψ (m a) * t (m a) ^ m a))) := by
        rw [← mul_sum, ← mul_sum, ← mul_sum, e4]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (prod_le_prod₀
          (fun a _ => sum_nonneg fun e _ => mul_nonneg (Real.exp_pos _).le ?_) fun a _ => (hψ _ (mle a)).2) hL.1)
          (by positivity)) (inv_pos.2 c0).le
        split_ifs
        exacts [zero_le_one, hL.2.1]
    _ = _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, hm, prod_div_distrib, hc]
        field_simp

noncomputable def l1w (ψ : ℕ → ℝ) (K : ℕ) (a : (ι → ℕ) → ℝ) : ℝ :=
  ∑ m ∈ piAntidiag (univ : Finset ι) K, |a m| * ∏ i, ψ (m i) / √((m i)! : ℝ)

def ChaosLe (U : Matrix ι ι ℝ) (p K : ℕ) (ψ : ℕ → ℝ) (Lam : ℝ) : Prop :=
  0 ≤ Lam ∧ ∀ a, nrm (γ ι) p (Pi (rot U (chaos univ K a))) ≤ Lam * l1w ψ K a

theorem chaos_polar (hU : Flat U) {h z Lam : ℝ} (h0 : 0 ≤ h) (h4 : Four U h) {J p : ℕ} (hJ : 1 ≤ J) (hp : Even p)
    (hp0 : p ≠ 0) (hL : PolOK (Fintype.card ι) J p h z Lam) {t ψ : ℕ → ℝ} (hψ : ∀ k ≤ 2 * J, PsiOK z t ψ k) :
    ChaosLe U p (2 * J) ψ Lam := by
  refine ⟨hL.1, fun a => ?_⟩
  have pp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
  have mem : ∀ m ∈ piAntidiag (univ : Finset ι) (2 * J), MemLp (Pi (rot U (Hm m))) (p : ℝ≥0) (γ ι) := fun m hm => by
    have := mem_chaos hU.orth univ (2 * J) (fun m' => if m' = m then 1 else 0) p
    rwa [show (chaos univ (2 * J) fun m' => if m' = m then 1 else 0) = Hm m from funext fun x => by
      simp [chaos, hm]] at this
  rw [show Pi (rot U (chaos univ (2 * J) a)) = fun y => ∑ m ∈ piAntidiag univ (2 * J), a m * Pi (rot U (Hm m)) y from
    funext fun y => pi_rot_sum _ a (fun m => Hm m) U y, l1w, mul_sum]
  refine (L4P.nrm_sum_le (γ ι) p (by omega) _ _ fun m hm => (mem m hm).const_mul _).trans (sum_le_sum fun m hm => ?_)
  rw [nrm_const_mul pp _ (mem m hm).aestronglyMeasurable, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mono_le hU h0 h4 hJ hp hp0 hL hψ m (mem_piAntidiag.1 hm).1) (abs_nonneg _)

theorem chaos_l1 (hU : Flat U) {J p : ℕ} (hp : Even p) (hp0 : p ≠ 0) {Lam : ℝ} (hL : LamOK (Fintype.card ι) J p Lam) :
    ChaosLe U p (2 * J) (fun _ => 1) Lam := by
  refine ⟨hL.1, fun a => (one_l1 hU hp hp0 hL univ a).trans_eq ?_⟩
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [prod_div_distrib, prod_const_one, Real.sqrt_prod _ fun i _ => Nat.cast_nonneg _, mul_one_div]

end MoulinTracked.Proof.Lines35.Mix
