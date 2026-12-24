import Moulin.Proof.Renyi.LpAdd
import Moulin.Proof.Renyi.LpL3
import Moulin.Proof.Renyi.LpSmooth
import Moulin.Proof.Renyi.LpTensor
import Moulin.Proof.Renyi.LpTwo

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal Nat

namespace Moulin.Proof.Renyi

namespace LpNelson

lemma tensor_pow {ι : Type} [Fintype ι] [DecidableEq ι] {p D : ℝ} (hp : 2 ≤ p) (hD : 0 ≤ D) {M : ℕ}
    {ψ : ℕ → ℝ → ℝ} (h1 : ∀ m, AllMom γ1 (ψ m)) (h2 : ∀ m, Measurable (ψ m))
    (h3 : OneVar p M ψ fun k => √D ^ k) (T : Finset (ι → ℕ)) (hT : ∀ m ∈ T, ∀ i, m i ≤ M)
    (a : (ι → ℕ) → ℝ) :
    nrm (γ ι) p (fun x => ∑ m ∈ T, a m * ∏ i, ψ (m i) (x i)) ^ 2 ≤ ∑ m ∈ T, a m ^ 2 * D ^ ∑ i, m i := by
  have := tensor ι p hp M (fun _ => ψ) (fun _ k => √D ^ k) (fun _ => h1) (fun _ => h2) (fun _ => h3) T hT a
  refine this.trans_eq (sum_congr rfl fun m _ => ?_)
  congr 1
  rw [← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hD]

lemma range_split (M : ℕ) (f : ℕ → ℝ) : ∑ m ∈ range (M + 1), f m = f 0 + ∑ m ∈ range M, f (m + 1) := by
  rw [sum_range_succ', add_comm]

lemma crude {q : ℕ} (hq : 1 ≤ q) (M : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ OneVar (2 * q) M h fun k => √D ^ k := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  set N := ∑ m ∈ range M, nrm γ1 (2 * q) (h (m + 1)) ^ 2
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have hC : 0 ≤ (2 * q - 1) * N := mul_nonneg (by linarith) hN
  refine ⟨1 + (2 * q - 1) * N, by linarith, fun a => ?_⟩
  have hY : AllMom γ1 fun y => ∑ m ∈ range M, a (m + 1) * h (m + 1) y :=
    AllMom.sum _ fun m _ => (allMom_h _).const_mul _
  have s := smooth ℝ γ1 q hq (fun _ => a 0) _ (AllMom.const _) hY
  have hJ : pairJ γ1 q (fun _ => a 0) (fun y => ∑ m ∈ range M, a (m + 1) * h (m + 1) y) = 0 := by
    rw [pairJ_sum q (AllMom.const _) _ (fun m => a (m + 1)) (l := fun m => h (m + 1))
      fun m => allMom_h _]
    refine sum_eq_zero fun m _ => ?_
    simp [pairJ, integral_const_mul, integral_h (Nat.succ_ne_zero m)]
  have h1 : nrm γ1 (2 * q) (fun y => ∑ m ∈ range M, a (m + 1) * h (m + 1) y)
      ≤ ∑ m ∈ range M, |a (m + 1)| * nrm γ1 (2 * q) (h (m + 1)) := by
    refine (nrm_sum_le (by linarith) _ fun m _ => ((allMom_h _).const_mul _).memLp _).trans_eq ?_
    exact sum_congr rfl fun m _ => nrm_const_mul hp _ (allMom_h _).aesm
  have h2 := (pow_le_pow_left₀ (nrm_nonneg _ _) h1 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
  simp_rw [sq_abs] at h2
  rw [hJ, nrm_const hp, sq_abs] at s
  simp_rw [range_split, h_zero, mul_one, pow_zero, one_pow, one_mul]
  have h3 : (2 * q - 1) * ((∑ m ∈ range M, a (m + 1) ^ 2) * N)
      ≤ ∑ m ∈ range M, (√(1 + (2 * q - 1) * N) ^ (m + 1)) ^ 2 * a (m + 1) ^ 2 := by
    rw [sum_mul, mul_sum]
    refine sum_le_sum fun m _ => ?_
    rw [← pow_mul, mul_comm (m + 1), pow_mul, Real.sq_sqrt (by linarith)]
    have : 1 + (2 * q - 1) * N ≤ (1 + (2 * q - 1) * N) ^ (m + 1) :=
      le_self_pow₀ (by linarith) (by omega)
    nlinarith [sq_nonneg (a (m + 1))]
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * q - 1 by linarith)
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def cf (u : ι → ℝ) (m : ι → ℕ) : ℝ :=
  √((∑ i, m i)! / ∏ i, ((m i)! : ℝ)) * ∏ i, u i ^ m i

def TT (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ) : Finset (ι → ℕ) :=
  (range (M + 1)).biUnion fun k => piAntidiag univ k

lemma sum_TT (M : ℕ) (F : (ι → ℕ) → ℝ) :
    ∑ m ∈ TT ι M, F m = ∑ k ∈ range (M + 1), ∑ m ∈ piAntidiag univ k, F m := by
  refine sum_biUnion fun k _ l _ hkl => ?_
  exact disjoint_left.2 fun m h1 h2 => hkl ((mem_piAntidiag.1 h1).1.symm.trans (mem_piAntidiag.1 h2).1)

lemma deg_le {M : ℕ} {m : ι → ℕ} (hm : m ∈ TT ι M) : ∑ i, m i ≤ M := by
  obtain ⟨k, hk, h⟩ := mem_biUnion.1 hm
  have : ∑ i, m i = k := (mem_piAntidiag.1 h).1
  have := mem_range.1 hk
  omega

lemma cf_sq (u : ι → ℝ) {k : ℕ} {m : ι → ℕ} (hm : m ∈ piAntidiag (univ : Finset ι) k) :
    cf u m ^ 2 = (k ! / ∏ i, ((m i)! : ℝ)) * ∏ i, (u i ^ 2) ^ m i := by
  have e : ∑ i, m i = k := (mem_piAntidiag.1 hm).1
  rw [cf, e, mul_pow, Real.sq_sqrt (by positivity), ← prod_pow]
  congr 1
  exact prod_congr rfl fun i _ => by ring

lemma mass {u : ι → ℝ} (hu : ∑ i, u i ^ 2 = 1) (k : ℕ) :
    ∑ m ∈ piAntidiag (univ : Finset ι) k, cf u m ^ 2 = 1 := by
  have := sum_pow_eq_sum_piAntidiag (univ : Finset ι) (fun i => u i ^ 2) k
  rw [hu, one_pow] at this
  rw [this]
  exact sum_congr rfl fun m hm => by rw [cf_sq u hm, multinomial_eq hm]

lemma mass_lin (n k : ℕ) (hn : 0 < n) :
    (n.descFactorial k : ℝ) / n ^ k ≤ ∑ m ∈ (piAntidiag (univ : Finset (Fin n)) k).filter
      (fun m => ∀ i, m i ≤ 1), cf (fun _ => (√n)⁻¹) m ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : ∀ m ∈ (piAntidiag (univ : Finset (Fin n)) k).filter (fun m => ∀ i, m i ≤ 1),
      cf (fun _ => (√n)⁻¹) m ^ 2 = k ! / n ^ k := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hm
    have e : ∑ i, m i = k := (mem_piAntidiag.1 h1).1
    have f : ∏ i, ((m i)! : ℝ) = 1 := prod_eq_one fun i _ => by
      have := h2 i
      interval_cases m i <;> simp
    rw [cf_sq _ h1, f, prod_pow_eq_pow_sum, e, inv_pow, Real.sq_sqrt hn'.le, inv_pow]
    ring
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul, Nat.descFactorial_eq_factorial_mul_choose]
  have hc : n.choose k ≤ #((piAntidiag (univ : Finset (Fin n)) k).filter fun m => ∀ i, m i ≤ 1) := by
    have : n.choose k = #(powersetCard k (univ : Finset (Fin n))) := by simp
    rw [this]
    refine card_le_card_of_injOn (fun S i => if i ∈ S then 1 else 0) ?_ ?_
    · intro S hS
      have := (mem_powersetCard.1 (mem_coe.1 hS)).2
      simp only [coe_filter, mem_piAntidiag, Set.mem_ofPred_eq]
      refine ⟨⟨by simpa using this, by simp⟩, fun i => by split_ifs <;> simp⟩
    · intro S _ S' _ hh
      ext i
      have := congrFun hh i
      by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp_all
  have hc' : (n.choose k : ℝ) ≤ _ := Nat.cast_le.2 hc
  push_cast
  rw [mul_comm, mul_div_assoc]
  gcongr

lemma approx {q : ℕ} (hq : 1 ≤ q) {M : ℕ} {D : ℝ} (hD : 1 ≤ D)
    (hC : OneVar (2 * q) M h fun k => √D ^ k) (a : ℕ → ℝ) (n : ℕ) (hn : 0 < n) :
    nrm γ1 (2 * q) (fun y => ∑ k ∈ range (M + 1), a k * h k y) ≤
      √(∑ k ∈ range (M + 1), (2 * q - 1 : ℝ) ^ k * a k ^ 2) +
      √(D ^ M * ∑ k ∈ range (M + 1), a k ^ 2 * (1 - (n.descFactorial k : ℝ) / n ^ k)) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr : (0 : ℝ) ≤ 2 * q - 1 := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u : Fin n → ℝ := fun _ => (√n)⁻¹ with hu_def
  have hu : ∑ i, u i ^ 2 = 1 := by
    simp only [hu_def, inv_pow, Real.sq_sqrt hn'.le, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  set A : (Fin n → ℕ) → ℝ := fun m => a (∑ i, m i) * cf u m with hA
  set P : (Fin n → ℕ) → Prop := fun m => ∀ i, m i ≤ 1 with hP
  have e0 : nrm γ1 (2 * q) (fun y => ∑ k ∈ range (M + 1), a k * h k y)
      = nrm (γ (Fin n)) (2 * q) (fun x => ∑ k ∈ range (M + 1), a k * h k (∑ i, u i * x i)) := by
    unfold nrm
    rw [← (map_unit hu).map_eq, integral_map (map_unit hu).measurable.aemeasurable]
    refine (Measurable.pow_const (Measurable.abs ?_) _).aestronglyMeasurable
    exact Finset.measurable_fun_sum _ fun k _ => (measurable_h k).const_mul _
  have e1 : (fun x : Fin n → ℝ => ∑ k ∈ range (M + 1), a k * h k (∑ i, u i * x i))
      = fun x => (∑ m ∈ (TT (Fin n) M).filter P, A m * ∏ i, x i ^ m i)
        + ∑ m ∈ (TT (Fin n) M).filter (fun m => ¬ P m), A m * ∏ i, h (m i) (x i) := by
    funext x
    have : ∑ m ∈ (TT (Fin n) M).filter P, A m * ∏ i, x i ^ m i
        = ∑ m ∈ (TT (Fin n) M).filter P, A m * ∏ i, h (m i) (x i) := by
      refine sum_congr rfl fun m hm => ?_
      congr 1
      refine prod_congr rfl fun i _ => ?_
      have := (mem_filter.1 hm).2 i
      interval_cases m i
      · simp [h_zero]
      · simp [h, herm_rec.2.1]
    rw [this, sum_filter_add_sum_filter_not, sum_TT]
    refine sum_congr rfl fun k _ => ?_
    rw [addFormula (Fin n) u hu, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have e : ∑ i, m i = k := (mem_piAntidiag.1 hm).1
    simp only [hA, cf, e, Hm]; ring
  have m1 : ∀ j, AllMom γ1 fun y : ℝ => y ^ j := fun j => LpTwo.allMom_id.pow j
  have b1 := tensor_pow (ι := Fin n) (p := 2 * q) (by linarith) hr (M := 1) (ψ := fun j y => y ^ j) m1
    (fun j => by fun_prop) (twoPoint q hq) ((TT (Fin n) M).filter P) (fun m hm => (mem_filter.1 hm).2) A
  have b2 := tensor_pow (ι := Fin n) (p := 2 * q) (by linarith) (by linarith) allMom_h measurable_h hC
    ((TT (Fin n) M).filter fun m => ¬ P m)
    (fun m hm i => (single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (deg_le (mem_filter.1 hm).1)) A
  have c1 : ∑ m ∈ (TT (Fin n) M).filter P, A m ^ 2 * (2 * q - 1 : ℝ) ^ ∑ i, m i
      ≤ ∑ k ∈ range (M + 1), (2 * q - 1 : ℝ) ^ k * a k ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans_eq ?_
    rw [sum_TT]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_one (_ * a k ^ 2), ← mass hu k, mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have e : ∑ i, m i = k := (mem_piAntidiag.1 hm).1
    simp only [hA, e]; ring
  have c2 : ∑ m ∈ (TT (Fin n) M).filter (fun m => ¬ P m), A m ^ 2 * D ^ ∑ i, m i
      ≤ D ^ M * ∑ k ∈ range (M + 1), a k ^ 2 * (1 - (n.descFactorial k : ℝ) / n ^ k) := by
    rw [sum_filter, sum_TT, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' : k ≤ M := by have := mem_range.1 hk; omega
    have d1 := sum_filter_add_sum_filter_not (piAntidiag (univ : Finset (Fin n)) k) P fun m => cf u m ^ 2
    rw [mass hu k] at d1
    have d2 := mass_lin n k hn
    have d3 : ∑ m ∈ (piAntidiag (univ : Finset (Fin n)) k).filter (fun m => ¬ P m), cf u m ^ 2
        ≤ 1 - (n.descFactorial k : ℝ) / n ^ k := by linarith
    rw [← sum_filter]
    calc _ ≤ ∑ m ∈ (piAntidiag (univ : Finset (Fin n)) k).filter (fun m => ¬ P m),
          D ^ M * (a k ^ 2 * cf u m ^ 2) := by
          refine sum_le_sum fun m hm => ?_
          have e : ∑ i, m i = k := (mem_piAntidiag.1 (mem_filter.1 hm).1).1
          simp only [hA, e]
          have := pow_le_pow_right₀ hD hk'
          have g : 0 ≤ a k ^ 2 * cf u m ^ 2 := by positivity
          nlinarith
      _ = D ^ M * (a k ^ 2 * ∑ m ∈ (piAntidiag (univ : Finset (Fin n)) k).filter (fun m => ¬ P m),
          cf u m ^ 2) := by rw [mul_sum, mul_sum]
      _ ≤ _ := by gcongr
  rw [e0, e1]
  refine (nrm_add_le (by linarith)
    ((AllMom.sum _ fun m _ => (allMom_prod fun i => m1 (m i)).const_mul _).memLp _)
    ((AllMom.sum _ fun m _ => (allMom_Hm m).const_mul _).memLp _)).trans ?_
  exact add_le_add (Real.le_sqrt_of_sq_le (b1.trans c1)) (Real.le_sqrt_of_sq_le (b2.trans c2))

end LpNelson

open Moulin.Proof.Renyi.LpNelson

theorem nelson1 : Nelson1Spec := by
  intro q hq M a
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr : (0 : ℝ) ≤ 2 * q - 1 := by linarith
  obtain ⟨D, hD, hC⟩ := crude hq M
  set B := ∑ k ∈ range (M + 1), (2 * q - 1 : ℝ) ^ k * a k ^ 2 with hB
  have t1 : ∀ k, Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / n ^ k) atTop (𝓝 1) := fun k =>
    (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop 0).mono fun n hn => by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity)).1 (isEquivalent_descFactorial k)
  have t2 : Tendsto (fun n : ℕ => √B +
      √(D ^ M * ∑ k ∈ range (M + 1), a k ^ 2 * (1 - (n.descFactorial k : ℝ) / n ^ k))) atTop
      (𝓝 (√B + √(D ^ M * ∑ k ∈ range (M + 1), a k ^ 2 * (1 - 1)))) :=
    tendsto_const_nhds.add (Tendsto.sqrt (Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ =>
      Tendsto.const_mul _ (tendsto_const_nhds.sub (t1 k)))))
  have := ge_of_tendsto t2 ((eventually_gt_atTop 0).mono fun n hn => approx hq hD hC a n hn)
  simp only [sub_self, mul_zero, sum_const_zero, Real.sqrt_zero, add_zero] at this
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  refine ((pow_le_pow_left₀ (nrm_nonneg _ _) this 2).trans_eq (Real.sq_sqrt hB0)).trans_eq ?_
  refine sum_congr rfl fun k _ => ?_
  rw [← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt hr]

end Moulin.Proof.Renyi
