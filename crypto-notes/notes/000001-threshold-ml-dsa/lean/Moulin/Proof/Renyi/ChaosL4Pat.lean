import Moulin.Proof.Renyi.ChaosL4Base

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Moulin.Proof.Renyi.L4P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Pat (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) : Finset (ι → ℕ) :=
  (piAntidiag (univ : Finset ι) D).filter fun e => ∀ i, e i ≠ 1

noncomputable def dfac (e : ι → ℕ) : ℝ := ∏ i, ((2 * e i)! : ℝ)

noncomputable def kp (k2 : ℕ → ℝ) (e : ι → ℕ) : ℝ := ∏ i, k2 (e i)

noncomputable def Qe (U : Matrix ι ι ℝ) (e : ι → ℕ) (q : MP ι) : MP ι :=
  dl (fun a => U a) e (univ : Finset ι).toList q

noncomputable def TT (U : Matrix ι ι ℝ) (k2 : ℕ → ℝ) (q : MP ι) (D : ℕ) : ℝ :=
  ∑ e ∈ Pat ι D, kp k2 e / dfac e * fis (Qe U e q) (Qe U e q)

lemma mem_Pat {D : ℕ} {e : ι → ℕ} : e ∈ Pat ι D ↔ ∑ i, e i = D ∧ ∀ i, e i ≠ 1 := by
  simp [Pat, mem_piAntidiag]

lemma dfac_pos (e : ι → ℕ) : 0 < dfac e :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _

lemma kp_nonneg (k2 : ℕ → ℝ) (hk : ∀ m, 0 ≤ k2 m) (e : ι → ℕ) : 0 ≤ kp k2 e :=
  Finset.prod_nonneg fun i _ => hk _

lemma Qe_update (hA : Alg ι) (U : Matrix ι ι ℝ) (e : ι → ℕ) (a : ι) (m : ℕ) (he : e a = 0)
    (q : MP ι) : Qe U (Function.update e a m) q = dk (U a) (2 * m) (Qe U e q) :=
  dl_update hA _ e a m he _ (Finset.nodup_toList _) (Finset.mem_toList.mpr (mem_univ a)) q

lemma dl_zero (w : ι → ι → ℝ) (l : List ι) (p : MP ι) : dl w (fun _ => 0) l p = p := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [dl_cons, mul_zero, dk_zero, ih]

lemma Qe_zero (U : Matrix ι ι ℝ) (q : MP ι) : Qe U (fun _ => 0) q = q := dl_zero _ _ q

lemma Qe_on (hA : Alg ι) (U : Matrix ι ι ℝ) (e : ι → ℕ) (S : Finset ι) (q : MP ι)
    (hq : On S q) : On S (Qe U e q) := dl_on hA _ e _ S q hq

lemma Qe_hom (hA : Alg ι) (U : Matrix ι ι ℝ) (e : ι → ℕ) (K : ℕ) (q : MP ι)
    (hq : q.IsHomogeneous K) : (Qe U e q).IsHomogeneous (K - 2 * ∑ i, e i) := by
  have := dl_hom hA (fun a => U a) e (univ : Finset ι).toList K q hq
  rwa [Finset.sum_map_toList, ← Finset.mul_sum] at this

lemma kp_update (k2 : ℕ → ℝ) (hk0 : k2 0 = 1) (e : ι → ℕ) (a : ι) (m : ℕ) (he : e a = 0) :
    kp k2 (Function.update e a m) = k2 m * kp k2 e := by
  unfold kp
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase univ (fun i => k2 (e i)) (mem_univ a), Function.update_self, he, hk0,
    one_mul]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma dfac_update (e : ι → ℕ) (a : ι) (m : ℕ) (he : e a = 0) :
    dfac (Function.update e a m) = ((2 * m)! : ℝ) * dfac e := by
  unfold dfac
  rw [← Finset.mul_prod_erase univ _ (mem_univ a),
    ← Finset.mul_prod_erase univ (fun i => ((2 * e i)! : ℝ)) (mem_univ a), Function.update_self, he]
  simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

lemma sum_update (e : ι → ℕ) (a : ι) (m : ℕ) :
    ∑ i, Function.update e a m i + e a = ∑ i, e i + m := by
  rw [Finset.sum_update_of_mem (mem_univ a), ← Finset.add_sum_erase univ e (mem_univ a),
    Finset.sdiff_singleton_eq_erase]
  ring

lemma peel (hA : Alg ι) (U : Matrix ι ι ℝ) (k2 : ℕ → ℝ) (hk0 : k2 0 = 1) (hk : ∀ m, 0 ≤ k2 m)
    (q : MP ι) (D : ℕ) (a : ι) :
    ∑ e ∈ Pat ι D, (e a : ℝ) * (kp k2 e / dfac e * fis (Qe U e q) (Qe U e q)) ≤
      ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * ∑ e ∈ Pat ι (D - m),
        kp k2 e / dfac e * fis (dk (U a) (2 * m) (Qe U e q)) (dk (U a) (2 * m) (Qe U e q)) := by
  set g : (ι → ℕ) → ℝ := fun e => kp k2 e / dfac e * fis (Qe U e q) (Qe U e q) with hg
  have h1 : ∀ e ∈ Pat ι D, (e a : ℝ) * g e = ∑ m ∈ Icc 2 D, if e a = m then (m : ℝ) * g e else 0 := by
    intro e he
    obtain ⟨hs, h1⟩ := mem_Pat.mp he
    rw [Finset.sum_ite_eq]
    have hle : e a ≤ D := hs ▸ Finset.single_le_sum (fun i _ => Nat.zero_le _) (mem_univ a)
    split_ifs with h
    · rfl
    · have : e a = 0 := by
        by_contra h0
        exact h (Finset.mem_Icc.mpr ⟨by have := h1 a; omega, hle⟩)
      simp [this]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun m hm => ?_
  obtain ⟨hm2, hmD⟩ := Finset.mem_Icc.mp hm
  rw [← Finset.sum_filter]
  have hbij : ∑ e ∈ (Pat ι D).filter (fun e => e a = m), (m : ℝ) * g e =
      ∑ e' ∈ (Pat ι (D - m)).filter (fun e' => e' a = 0), (m : ℝ) * g (Function.update e' a m) := by
    refine Finset.sum_nbij' (fun e => Function.update e a 0) (fun e' => Function.update e' a m)
      ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Pat] at he ⊢
      obtain ⟨⟨hs, h1⟩, hea⟩ := he
      refine ⟨⟨?_, fun i => ?_⟩, by simp⟩
      · have := sum_update e a 0; omega
      · by_cases hi : i = a
        · subst hi; simp
        · rw [Function.update_of_ne hi]; exact h1 i
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, mem_Pat] at he ⊢
      obtain ⟨⟨hs, h1⟩, hea⟩ := he
      refine ⟨⟨?_, fun i => ?_⟩, by simp⟩
      · have := sum_update e a m; omega
      · by_cases hi : i = a
        · subst hi; simp; omega
        · rw [Function.update_of_ne hi]; exact h1 i
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter] at he
      rw [Function.update_idem, ← he.2, Function.update_eq_self]
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter] at he
      rw [Function.update_idem, ← he.2, Function.update_eq_self]
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter] at he
      rw [Function.update_idem, ← he.2, Function.update_eq_self]
  rw [hbij, Finset.mul_sum]
  calc ∑ e' ∈ (Pat ι (D - m)).filter (fun e' => e' a = 0), (m : ℝ) * g (Function.update e' a m)
      = ∑ e' ∈ (Pat ι (D - m)).filter (fun e' => e' a = 0), (m : ℝ) * k2 m / ((2 * m)! : ℝ) *
          (kp k2 e' / dfac e' *
            fis (dk (U a) (2 * m) (Qe U e' q)) (dk (U a) (2 * m) (Qe U e' q))) := by
        refine Finset.sum_congr rfl fun e' he' => ?_
        have hz := (Finset.mem_filter.mp he').2
        simp only [hg]
        rw [kp_update k2 hk0 e' a m hz, dfac_update e' a m hz, Qe_update hA U e' a m hz]
        have := dfac_pos e'
        have : (0 : ℝ) < ((2 * m)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
        field_simp
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e' _ _ => ?_
        have := dfac_pos e'
        have := kp_nonneg k2 hk e'
        have := hA.nonneg (dk (U a) (2 * m) (Qe U e' q))
        have : (0 : ℝ) < ((2 * m)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have := hk m
        positivity

lemma rec_le (hA : Alg ι) (U : Matrix ι ι ℝ) (k2 : ℕ → ℝ) (hk0 : k2 0 = 1) (hk : ∀ m, 0 ≤ k2 m)
    (q : MP ι) (D : ℕ) :
    (D : ℝ) * TT U k2 q D ≤
      ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * ∑ e ∈ Pat ι (D - m),
        kp k2 e / dfac e * ∑ a, fis (dk (U a) (2 * m) (Qe U e q)) (dk (U a) (2 * m) (Qe U e q)) := by
  have h1 : (D : ℝ) * TT U k2 q D =
      ∑ a, ∑ e ∈ Pat ι D, (e a : ℝ) * (kp k2 e / dfac e * fis (Qe U e q) (Qe U e q)) := by
    rw [TT, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_mul, ← (mem_Pat.mp he).1]; push_cast; ring
  rw [h1]
  calc _ ≤ ∑ a, ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * ∑ e ∈ Pat ι (D - m),
        kp k2 e / dfac e * fis (dk (U a) (2 * m) (Qe U e q)) (dk (U a) (2 * m) (Qe U e q)) :=
        Finset.sum_le_sum fun a _ => peel hA U k2 hk0 hk q D a
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]

lemma Pat_zero : Pat ι 0 = {fun _ => 0} := by
  ext e
  simp only [mem_Pat, Finset.mem_singleton]
  constructor
  · rintro ⟨hs, -⟩
    funext i
    exact (Finset.sum_eq_zero_iff.mp hs) i (mem_univ i)
  · rintro rfl; simp

theorem TT_le (hA : Alg ι) (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (S : Finset ι) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ : ∀ a, ∑ i ∈ S, U a i ^ 2 = ρ) (k2 E : ℕ → ℝ) (hk0 : k2 0 = 1)
    (hk : ∀ m, 0 ≤ k2 m) (J : ℕ) (hE : ExpDom ρ⁻¹ k2 E J) (q : MP ι) (hqS : On S q)
    (hq : q.IsHomogeneous (2 * J)) :
    ∀ D ≤ J, TT U k2 q D ≤ ((2 * J).descFactorial (2 * D) : ℝ) * ρ ^ (2 * D) * E D * fis q q := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro hDJ
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [TT, Pat_zero, Finset.sum_singleton, Qe_zero]
    simp only [kp, dfac, hk0, Finset.prod_const_one, mul_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, Nat.descFactorial_zero, pow_zero]
    exact le_mul_of_one_le_left (hA.nonneg q) hE.1
  have hq0 := hA.nonneg q
  have hrow : ∀ m ∈ Icc 2 D, ∀ e ∈ Pat ι (D - m),
      ∑ a, fis (dk (U a) (2 * m) (Qe U e q)) (dk (U a) (2 * m) (Qe U e q)) ≤
        ρ ^ (2 * m - 1) * ((2 * J - 2 * (D - m)).descFactorial (2 * m) : ℝ) *
          fis (Qe U e q) (Qe U e q) := by
    intro m hm e he
    have hm1 : 2 * m = (2 * m - 1) + 1 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hh := Qe_hom hA U e (2 * J) q hq
    rw [(mem_Pat.mp he).1] at hh
    rw [hm1]
    exact rows_le hA U hU S ρ hρ _ _ _ (Qe_on hA U e S q hqS) hh
  have hDm : ∀ m ∈ Icc 2 D, D - m < D ∧ D - m ≤ J := fun m hm => by
    have := (Finset.mem_Icc.mp hm).1; omega
  have key : (D : ℝ) * TT U k2 q D ≤
      ((2 * J).descFactorial (2 * D) : ℝ) * ρ ^ (2 * D - 1) * fis q q *
        ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * E (D - m) := by
    refine (rec_le hA U k2 hk0 hk q D).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    obtain ⟨hm2, hmD⟩ := Finset.mem_Icc.mp hm
    have hc : 0 ≤ (m : ℝ) * k2 m / ((2 * m)! : ℝ) := by have := hk m; positivity
    have step1 : ∑ e ∈ Pat ι (D - m), kp k2 e / dfac e *
          ∑ a, fis (dk (U a) (2 * m) (Qe U e q)) (dk (U a) (2 * m) (Qe U e q)) ≤
        ρ ^ (2 * m - 1) * ((2 * J - 2 * (D - m)).descFactorial (2 * m) : ℝ) * TT U k2 q (D - m) := by
      rw [TT, Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have := kp_nonneg k2 hk e
      have := dfac_pos e
      calc kp k2 e / dfac e * ∑ a, fis (dk (U a) (2 * m) (Qe U e q)) (dk (U a) (2 * m) (Qe U e q))
          ≤ kp k2 e / dfac e * (ρ ^ (2 * m - 1) *
              ((2 * J - 2 * (D - m)).descFactorial (2 * m) : ℝ) * fis (Qe U e q) (Qe U e q)) :=
            mul_le_mul_of_nonneg_left (hrow m hm e he) (by positivity)
        _ = _ := by ring
    have step2 := ih (D - m) (hDm m hm).1 (hDm m hm).2
    have hdf : ((2 * J - 2 * (D - m)).descFactorial (2 * m) : ℝ) *
        ((2 * J).descFactorial (2 * (D - m)) : ℝ) = ((2 * J).descFactorial (2 * D) : ℝ) := by
      rw [← Nat.cast_mul]
      have := Nat.descFactorial_mul_descFactorial (n := 2 * J) (show 2 * (D - m) ≤ 2 * D by omega)
      rw [show 2 * D - 2 * (D - m) = 2 * m by omega] at this
      rw [this]
    have hpw : ρ ^ (2 * m - 1) * ρ ^ (2 * (D - m)) = ρ ^ (2 * D - 1) := by
      rw [← pow_add]; congr 1; omega
    calc (m : ℝ) * k2 m / ((2 * m)! : ℝ) * ∑ e ∈ Pat ι (D - m), kp k2 e / dfac e *
          ∑ a, fis (dk (U a) (2 * m) (Qe U e q)) (dk (U a) (2 * m) (Qe U e q))
        ≤ (m : ℝ) * k2 m / ((2 * m)! : ℝ) * (ρ ^ (2 * m - 1) *
            ((2 * J - 2 * (D - m)).descFactorial (2 * m) : ℝ) * TT U k2 q (D - m)) :=
          mul_le_mul_of_nonneg_left step1 hc
      _ ≤ (m : ℝ) * k2 m / ((2 * m)! : ℝ) * (ρ ^ (2 * m - 1) *
            ((2 * J - 2 * (D - m)).descFactorial (2 * m) : ℝ) *
            (((2 * J).descFactorial (2 * (D - m)) : ℝ) * ρ ^ (2 * (D - m)) * E (D - m) * fis q q)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step2 ?_) hc
          positivity
      _ = ((2 * J).descFactorial (2 * D) : ℝ) * ρ ^ (2 * D - 1) * fis q q *
            ((m : ℝ) * k2 m / ((2 * m)! : ℝ) * E (D - m)) := by
          rw [← hdf, ← hpw]; ring
  have hsum : ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * E (D - m) ≤ ρ * (D * E D) := by
    have h3 := hE.2.2 D hD hDJ
    have h4 : ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * E (D - m) =
        ρ * (ρ⁻¹ * ∑ m ∈ Icc 2 D, (m : ℝ) * k2 m / ((2 * m)! : ℝ) * E (D - m)) := by
      field_simp
    rw [h4]
    exact mul_le_mul_of_nonneg_left h3 hρ0.le
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hA0 : 0 ≤ ((2 * J).descFactorial (2 * D) : ℝ) * ρ ^ (2 * D - 1) * fis q q := by positivity
  have h5 := key.trans (mul_le_mul_of_nonneg_left hsum hA0)
  have hpw : ρ ^ (2 * D - 1) * ρ = ρ ^ (2 * D) := by
    rw [← pow_succ]; congr 1; omega
  refine le_of_mul_le_mul_left ?_ hDpos
  calc (D : ℝ) * TT U k2 q D ≤ _ := h5
    _ = (D : ℝ) * (((2 * J).descFactorial (2 * D) : ℝ) * (ρ ^ (2 * D - 1) * ρ) * E D * fis q q) := by
        ring
    _ = _ := by rw [hpw]

end Moulin.Proof.Renyi.L4P
