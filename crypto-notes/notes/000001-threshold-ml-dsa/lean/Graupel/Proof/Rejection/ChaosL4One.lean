import Graupel.Proof.Rejection.ChaosL4Pat
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mldsa.LawG.L4P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mfac_pos (m : ι →₀ ℕ) : 0 < mfac m :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _

lemma deg_eq (m : ι →₀ ℕ) : Finsupp.weight (1 : ι → ℕ) m = ∑ i, m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp

lemma betaS_nonneg (U : Matrix ι ι ℝ) (S : Finset ι) (K : ℕ) : 0 ≤ betaS U S K := by
  unfold betaS Graupel.Rejection.Abstract.average opn
  exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _) (by positivity)

def hiH (m : ι →₀ ℕ) : ι → ℕ := fun i => if 4 ≤ m i then m i / 2 else 0

theorem sig_le (hA : Alg ι) (hL : L2S ι) (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (S : Finset ι)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ∀ a, ∑ i ∈ S, U a i ^ 2 = ρ) (k2 β E : ℕ → ℝ) (hk0 : k2 0 = 1)
    (hk : ∀ m, 0 ≤ k2 m) (J : ℕ) (hβ : ∀ j, j ≤ J → betaS U S (2 * j) ≤ β (2 * j))
    (hE : ExpDom ρ⁻¹ k2 E J) (q : MP ι) (hqS : On S q) (hq : q.IsHomogeneous (2 * J)) :
    ∑ m ∈ (piP (lin Uᵀ q)).support,
        (piP (lin Uᵀ q)).coeff m ^ 2 * mfac m * ∏ i, k2 (m i / 2) ≤
      fis q q * B4 ρ k2 β E J := by
  set P := piP (lin Uᵀ q) with hP
  have hPh : P.IsHomogeneous (2 * J) := hA.piP_hom _ _ (hA.lin_hom _ _ _ hq)
  have hev : ∀ m ∈ P.support, ∀ i, Even (m i) := by
    intro m hm
    have := mem_support_iff.mp hm
    rw [hP, hA.coeff_piP] at this
    by_contra h
    exact this (if_neg h)
  have hsum : ∀ m ∈ P.support, ∑ i, m i = 2 * J := fun m hm => by
    rw [← deg_eq]; exact hPh (mem_support_iff.mp hm)
  have hhalf : ∀ m ∈ P.support, ∑ i, m i / 2 = J := fun m hm => by
    have h2 : ∑ i, 2 * (m i / 2) = 2 * J := by
      rw [← hsum m hm]
      exact Finset.sum_congr rfl fun i _ => Nat.two_mul_div_two_of_even (hev m hm i)
    rw [← Finset.mul_sum] at h2; omega
  set Dm : (ι →₀ ℕ) → ℕ := fun m => ∑ i, hiH m i with hDm
  have hpat : ∀ m ∈ P.support, hiH m ∈ Pat ι (Dm m) := fun m _ =>
    mem_Pat.mpr ⟨rfl, fun i => by unfold hiH; split_ifs with h <;> omega⟩
  have hcnt : ∀ m ∈ P.support, ∀ i, m i / 2 = (if m i = 2 then 1 else 0) + hiH m i := by
    intro m hm i
    have := hev m hm i
    unfold hiH
    obtain ⟨r, hr⟩ := this
    split_ifs <;> omega
  have hDJ : ∀ m ∈ P.support, Dm m ≤ J := fun m hm => by
    rw [← hhalf m hm]
    exact Finset.sum_le_sum fun i _ => by rw [hcnt m hm i]; omega
  have hF2 : ∀ m ∈ P.support, ∏ i, k2 (m i / 2) = k2 1 ^ (J - Dm m) * kp k2 (hiH m) := by
    intro m hm
    have h1 : ∀ i, k2 (m i / 2) = k2 1 ^ (if m i = 2 then 1 else 0) * k2 (hiH m i) := by
      intro i
      have := hev m hm i
      unfold hiH
      obtain ⟨r, hr⟩ := this
      by_cases h2 : m i = 2
      · rw [if_pos h2, if_neg (by omega), h2, hk0]; simp
      · rw [if_neg h2, pow_zero, one_mul]
        split_ifs with h4
        · rfl
        · have : m i = 0 := by omega
          rw [this]
    have h3 : ∑ i, (if m i = 2 then 1 else 0) = J - Dm m := by
      have := hhalf m hm
      rw [Finset.sum_congr rfl fun i _ => hcnt m hm i, Finset.sum_add_distrib] at this
      simp only [hDm]; omega
    rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      h3]
    rfl
  have hF3 : ∀ m ∈ P.support, ∏ b, ((m b).descFactorial (2 * hiH m b) : ℝ) = dfac (hiH m) := by
    intro m hm
    unfold dfac
    refine Finset.prod_congr rfl fun b _ => ?_
    unfold hiH
    split_ifs with h
    · rw [Nat.two_mul_div_two_of_even (hev m hm b), Nat.descFactorial_self]
    · simp
  set w : (ι → ℕ) → (ι →₀ ℕ) → ℝ := fun e m =>
    P.coeff m ^ 2 * mfac m * ∏ b, ((m b).descFactorial (2 * e b) : ℝ) with hw
  have hw0 : ∀ e m, 0 ≤ w e m := fun e m => by
    have := mfac_pos m
    simp only [hw]; positivity
  set u : ℕ → (ι → ℕ) → (ι →₀ ℕ) → ℝ := fun D e m => k2 1 ^ (J - D) * (kp k2 e / dfac e) * w e m
    with hu
  have hu0 : ∀ D e m, 0 ≤ u D e m := fun D e m => by
    have := kp_nonneg k2 hk e
    have := dfac_pos e
    have := hw0 e m
    have := hk 1
    simp only [hu]; positivity
  have step1 : ∀ m ∈ P.support, P.coeff m ^ 2 * mfac m * ∏ i, k2 (m i / 2) =
      u (Dm m) (hiH m) m := by
    intro m hm
    simp only [hu, hw]
    rw [hF2 m hm, hF3 m hm]
    have := dfac_pos (hiH m)
    field_simp
  have step2 : ∀ m ∈ P.support, u (Dm m) (hiH m) m ≤ ∑ D ∈ range (J + 1), ∑ e ∈ Pat ι D, u D e m := by
    intro m hm
    calc u (Dm m) (hiH m) m ≤ ∑ e ∈ Pat ι (Dm m), u (Dm m) e m :=
          Finset.single_le_sum (fun e _ => hu0 _ e m) (hpat m hm)
      _ ≤ _ := Finset.single_le_sum (f := fun D => ∑ e ∈ Pat ι D, u D e m)
          (fun D _ => Finset.sum_nonneg fun e _ => hu0 D e m)
          (Finset.mem_range.mpr (by have := hDJ m hm; omega))
  have step3 : ∀ e : ι → ℕ, ∑ m ∈ P.support, w e m =
      fis (piP (lin Uᵀ (Qe U e q))) (piP (lin Uᵀ (Qe U e q))) := by
    intro e
    have h1 := fis_dl_single hA e (univ : Finset ι).toList (Finset.nodup_toList _) P
    rw [Finset.toList_toFinset, hP, dl_piP_lin hA] at h1
    rw [show Qe U e q = dl (fun a => U a) e (univ : Finset ι).toList q from rfl, h1]
    rfl
  have step4 : ∀ D ∈ range (J + 1), ∀ e ∈ Pat ι D,
      fis (piP (lin Uᵀ (Qe U e q))) (piP (lin Uᵀ (Qe U e q))) ≤
        fis (Qe U e q) (Qe U e q) * β (2 * (J - D)) := by
    intro D hD e he
    have hDJ' : D ≤ J := by have := Finset.mem_range.mp hD; omega
    have hh := Qe_hom hA U e (2 * J) q hq
    rw [(mem_Pat.mp he).1, show 2 * J - 2 * D = 2 * (J - D) by omega] at hh
    calc _ ≤ fis (Qe U e q) (Qe U e q) * betaS U S (2 * (J - D)) :=
          hL.poly U S _ _ hU (Qe_on hA U e S q hqS) hh
      _ ≤ _ := mul_le_mul_of_nonneg_left (hβ (J - D) (by omega)) (hA.nonneg _)
  calc ∑ m ∈ P.support, P.coeff m ^ 2 * mfac m * ∏ i, k2 (m i / 2)
      = ∑ m ∈ P.support, u (Dm m) (hiH m) m := Finset.sum_congr rfl step1
    _ ≤ ∑ m ∈ P.support, ∑ D ∈ range (J + 1), ∑ e ∈ Pat ι D, u D e m := Finset.sum_le_sum step2
    _ = ∑ D ∈ range (J + 1), k2 1 ^ (J - D) * ∑ e ∈ Pat ι D, kp k2 e / dfac e *
          ∑ m ∈ P.support, w e m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [hu]; ring
    _ ≤ ∑ D ∈ range (J + 1), k2 1 ^ (J - D) * ∑ e ∈ Pat ι D, kp k2 e / dfac e *
          (fis (Qe U e q) (Qe U e q) * β (2 * (J - D))) := by
        refine Finset.sum_le_sum fun D hD => ?_
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hk 1) _)
        refine Finset.sum_le_sum fun e he => ?_
        rw [step3 e]
        have := kp_nonneg k2 hk e
        have := dfac_pos e
        exact mul_le_mul_of_nonneg_left (step4 D hD e he) (by positivity)
    _ = ∑ D ∈ range (J + 1), k2 1 ^ (J - D) * β (2 * (J - D)) * TT U k2 q D := by
        refine Finset.sum_congr rfl fun D _ => ?_
        simp only [TT, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ ≤ ∑ D ∈ range (J + 1), k2 1 ^ (J - D) * β (2 * (J - D)) *
          (((2 * J).descFactorial (2 * D) : ℝ) * ρ ^ (2 * D) * E D * fis q q) := by
        refine Finset.sum_le_sum fun D hD => ?_
        have hb : 0 ≤ β (2 * (J - D)) :=
          (betaS_nonneg U S _).trans (hβ (J - D) (Nat.sub_le _ _))
        exact mul_le_mul_of_nonneg_left
          (TT_le hA U hU S ρ hρ0 hρ k2 E hk0 hk J hE q hqS hq D (by
            have := Finset.mem_range.mp hD; omega))
          (mul_nonneg (pow_nonneg (hk 1) _) hb)
    _ = fis q q * B4 ρ k2 β E J := by
        rw [B4, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        ring

noncomputable def cA (P : MP ι) (n : ι → ℕ) : ℝ :=
  P.coeff (Finsupp.equivFunOnFinite.symm fun i => 2 * n i) * ∏ i, √((2 * n i)! : ℝ)

lemma half_inj (P : MP ι) (hev : ∀ m ∈ P.support, ∀ i, Even (m i)) :
    Set.InjOn (fun m : ι →₀ ℕ => fun i => m i / 2) (P.support : Set (ι →₀ ℕ)) := by
  intro m hm m' hm' h
  ext i
  have := congrFun h i
  simp only at this
  rw [← Nat.two_mul_div_two_of_even (hev m hm i), ← Nat.two_mul_div_two_of_even (hev m' hm' i),
    this]

lemma symm_half (P : MP ι) (hev : ∀ m ∈ P.support, ∀ i, Even (m i)) (m : ι →₀ ℕ)
    (hm : m ∈ P.support) : Finsupp.equivFunOnFinite.symm (fun i => 2 * (m i / 2)) = m := by
  ext i
  rw [Finsupp.coe_equivFunOnFinite_symm]
  exact Nat.two_mul_div_two_of_even (hev m hm i)

lemma wick_even (P : MP ι) (hev : ∀ m ∈ P.support, ∀ i, Even (m i)) :
    wick P = fun y => ∑ n ∈ P.support.image (fun m : ι →₀ ℕ => fun i => m i / 2),
      cA P n * Hm (fun i => 2 * n i) y := by
  funext y
  rw [Finset.sum_image (half_inj P hev), wick]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e2 : ∀ i, 2 * (m i / 2) = m i := fun i => Nat.two_mul_div_two_of_even (hev m hm i)
  simp only [cA, Hm]
  rw [symm_half P hev m hm]
  simp only [e2]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpos : 0 < √((m i)! : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos _)
  rw [h']
  field_simp

lemma sum_cA (P : MP ι) (hev : ∀ m ∈ P.support, ∀ i, Even (m i)) (k2 : ℕ → ℝ) :
    ∑ n ∈ P.support.image (fun m : ι →₀ ℕ => fun i => m i / 2), cA P n ^ 2 * ∏ i, k2 (n i) =
      ∑ m ∈ P.support, P.coeff m ^ 2 * mfac m * ∏ i, k2 (m i / 2) := by
  rw [Finset.sum_image (half_inj P hev)]
  refine Finset.sum_congr rfl fun m hm => ?_
  have e2 : ∀ i, 2 * (m i / 2) = m i := fun i => Nat.two_mul_div_two_of_even (hev m hm i)
  simp only [cA]
  rw [symm_half P hev m hm]
  simp only [e2]
  rw [mul_pow, ← Finset.prod_pow]
  have : ∏ i, √((m i)! : ℝ) ^ 2 = mfac m :=
    Finset.prod_congr rfl fun i _ => Real.sq_sqrt (by positivity)
  rw [this]

theorem one (hA : Alg ι) (hW : WickS ι) (hL : L2S ι) (U : Matrix ι ι ℝ) (S : Finset ι)
    (J p M : ℕ) (k2 β E : ℕ → ℝ) (a : (ι → ℕ) → ℝ) (hU : Flat U) (hS : S.Nonempty) (hJM : J ≤ M)
    (hk0 : k2 0 = 1) (hk : ∀ m, 0 ≤ k2 m) (hEB : EvenBound ι p k2 M)
    (hβ : ∀ j, j ≤ J → betaS U S (2 * j) ≤ β (2 * j))
    (hE : ExpDom ((Fintype.card ι : ℝ) / S.card) k2 E J) :
    nrm (gaussian ι) p (Pi (rot U (chaos S (2 * J) a))) ^ 2 ≤
      nsq S (2 * J) a * B4 ((S.card : ℝ) / Fintype.card ι) k2 β E J := by
  set q := cp S (2 * J) a with hq
  set P := piP (lin Uᵀ q) with hP
  have hq' : q.IsHomogeneous (2 * J) := hA.cp_hom S _ a
  have hPh : P.IsHomogeneous (2 * J) := hA.piP_hom _ _ (hA.lin_hom _ _ _ hq')
  have hev : ∀ m ∈ P.support, ∀ i, Even (m i) := by
    intro m hm
    have := mem_support_iff.mp hm
    rw [hP, hA.coeff_piP] at this
    by_contra h
    exact this (if_neg h)
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  have hH : 0 < Fintype.card ι := by
    obtain ⟨i, _⟩ := hS; exact Fintype.card_pos_iff.mpr ⟨i⟩
  set ρ : ℝ := (S.card : ℝ) / Fintype.card ι with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ : ∀ a, ∑ i ∈ S, U a i ^ 2 = ρ := by
    intro b
    rw [Finset.sum_congr rfl fun i _ => hU.flat b i, Finset.sum_const, nsmul_eq_mul, hρdef]
    ring
  have hE' : ExpDom ρ⁻¹ k2 E J := by rwa [hρdef, inv_div]
  have h1 : Pi (rot U (chaos S (2 * J) a)) = fun y =>
      ∑ n ∈ P.support.image (fun m : ι →₀ ℕ => fun i => m i / 2), cA P n * Hm (fun i => 2 * n i) y := by
    rw [← hW.cp S (2 * J) a, hW.pi_rot U _ hU.orth, ← hq, ← hP, wick_even P hev]
  have hM : ∀ n ∈ P.support.image (fun m : ι →₀ ℕ => fun i => m i / 2), ∀ i, n i ≤ M := by
    intro n hn i
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have h2 : ∑ j, m j = 2 * J := by rw [← deg_eq]; exact hPh (mem_support_iff.mp hm)
    have h3 : m i ≤ ∑ j, m j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    show m i / 2 ≤ M
    omega
  rw [h1]
  refine (hEB _ _ hM).trans ?_
  rw [sum_cA P hev k2]
  refine (sig_le hA hL U hU.orth S ρ hρ0 hρ k2 β E hk0 hk J hβ hE' q (hA.cp_on S _ a) hq').trans
    (le_of_eq ?_)
  rw [hq, hA.fis_cp, Finset.inter_self, nsq]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

end Mldsa.LawG.L4P
