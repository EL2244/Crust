import QuantumEngine.NearCommutingProjectors
/-! Tags, first factor: few cells off the uniform state match few tags. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {A J Val : Type} [Fintype A] [Fintype J] [DecidableEq J] [Fintype Val] [DecidableEq Val] [Nonempty Val]
namespace TagCount
abbrev Pl (j : J) : Sp A J Val →ₗ[ℂ] Sp A J Val := cell j (avg univ)
/-- 1 − P_j on K, P_j off K. -/
def fc (K : Finset J) (j : J) : Sp A J Val →ₗ[ℂ] Sp A J Val := if j ∈ K then 1 - Pl j else Pl j
theorem Pl_comm (i j : J) : Commute (Pl i : Sp A J Val →ₗ[ℂ] _) (Pl j) := by
  by_cases ne : i = j
  · rw [ne]
  ext u b
  simp only [Module.End.mul_apply, cell_ap, Finset.mul_sum, Function.update_of_ne ne, Function.update_of_ne (Ne.symm ne)]
  rw [Finset.sum_comm]
  simp only [Function.update_comm ne, mul_left_comm]
theorem fc_comm (K K' : Finset J) (i j : J) : Commute (fc K i : Sp A J Val →ₗ[ℂ] _) (fc K' j) := by
  have a := Pl_comm (A := A) (Val := Val) i j
  have b := (Commute.one_right _).sub_right a
  unfold fc; split_ifs
  exacts [(Commute.one_left _).sub_left b, (Commute.one_left _).sub_left a, b, a]
/-- Among the cells of U, exactly those in K are not in the uniform state. -/
def pat (U K : Finset J) : Sp A J Val →ₗ[ℂ] Sp A J Val := U.noncommProd (fc K) fun i _ j _ _ => fc_comm K K i j
/-- Fewer than a cells of U are not in the uniform state. -/
def few (a : ℕ) (U : Finset J) : Sp A J Val →ₗ[ℂ] Sp A J Val := ∑ K ∈ U.powerset with K.card < a, pat U K
theorem fc_proj (K : Finset J) (j : J) : Proj (fc K j : Sp A J Val →ₗ[ℂ] _) := by
  unfold fc; split_ifs; exacts [(avg_proj j univ_nonempty).compl, avg_proj j univ_nonempty]
theorem pat_ins {U : Finset J} {j : J} (h : j ∉ U) (K : Finset J) :
    (pat (insert j U) K : Sp A J Val →ₗ[ℂ] _) = pat U K * fc K j := Finset.noncommProd_insert_of_notMem' _ _ _ _ h
theorem fc_pat (U K K' : Finset J) (j : J) : Commute (fc K' j : Sp A J Val →ₗ[ℂ] _) (pat U K) :=
  Finset.noncommProd_commute _ _ _ _ fun i _ => fc_comm K' K j i
theorem pat_proj (U K : Finset J) : Proj (pat U K : Sp A J Val →ₗ[ℂ] _) := by
  induction U using Finset.induction_on with
  | empty => exact Proj.one
  | insert j U h ih => rw [pat_ins h]; exact ih.mul (fc_proj K j) (fc_pat U K K j).symm
theorem pat_orth (U : Finset J) : Orth fun K => if K ⊆ U then (pat U K : Sp A J Val →ₗ[ℂ] _) else 0 := by
  refine ⟨fun K => (pat_proj U K).ite _, fun K K' ne => ?_⟩
  split_ifs with a b
  rotate_left; simp; simp; simp
  obtain ⟨j, hj⟩ := not_forall.1 (mt Finset.ext ne)
  have m : j ∈ U := by by_contra c; exact hj ⟨fun x => absurd (a x) c, fun x => absurd (b x) c⟩
  have z : (fc K j * fc K' j : Sp A J Val →ₗ[ℂ] _) = 0 := by
    have := (avg_proj (A := A) (Val := Val) j univ_nonempty).idem
    unfold fc; split_ifs <;> first | tauto | simp [mul_sub, sub_mul, this]
  rw [← insert_erase m, pat_ins (notMem_erase j U), pat_ins (notMem_erase j U), ← (fc_pat _ K' K' j).eq, mul_assoc,
    ← mul_assoc (fc K j), z, zero_mul, mul_zero]
theorem few_eq (a : ℕ) (U : Finset J) : (few a U : Sp A J Val →ₗ[ℂ] _)
    = ∑ K ∈ U.powerset with K.card < a, if K ⊆ U then pat U K else 0 :=
  sum_congr rfl fun K h => (if_pos (mem_powerset.1 (mem_filter.1 h).1)).symm
theorem few_proj (a : ℕ) (U : Finset J) : Proj (few a U : Sp A J Val →ₗ[ℂ] _) := by
  rw [few_eq]; exact (pat_orth U).sum _
theorem few_sum (a : ℕ) (U : Finset J) (c : Finset J → ℝ) {m : ℝ} (m0 : 0 ≤ m) (h : ∀ K ⊆ U, K.card < a → c K ≤ m)
    (x : Sp A J Val) : ∑ K ∈ U.powerset, c K * ‖pat U K (few a U x)‖ ^ 2 ≤ m * ‖x‖ ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (((pat_orth U).sum_le U.powerset _).trans ((few_proj a U).le x)) m0)
  rw [mul_sum]
  refine sum_le_sum fun K hK => ?_
  have s := mem_powerset.1 hK
  rw [if_pos s]
  by_cases k : K.card < a
  · exact mul_le_mul_of_nonneg_right (h K s k) (sq_nonneg _)
  have := (pat_orth (A := A) (Val := Val) U).mul_sum {K} (U.powerset.filter fun K => K.card < a)
  rw [sum_singleton, if_pos s, ← few_eq, singleton_inter_of_notMem (a := K) (by simp [k]), sum_empty] at this
  rw [← Module.End.mul_apply, this]; simp
/-- The mean of F. -/
def Q (F : (J → Val) → ℝ) (x : Sp A J Val) : ℝ := ∑ b, F b.2 * ‖x b‖ ^ 2
def rt (F : (J → Val) → ℝ) : Sp A J Val →ₗ[ℂ] Sp A J Val := dg fun b => ((√(F b.2) : ℝ) : ℂ)
theorem rt_norm {F : (J → Val) → ℝ} (h : ∀ g, 0 ≤ F g) (x : Sp A J Val) : ‖rt F x‖ ^ 2 = Q F x := by
  rw [reg_norm]
  simp only [rt, dg_ap, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h _), Q]
variable (Y : J → Val) {p : ℝ} (hp : 1 ≤ p * Fintype.card Val)
include hp
theorem one_cell {F : (J → Val) → ℝ} (h : ∀ g, 0 ≤ F g) (j : J) (i : ∀ g v, F (Function.update g j v) = F g) {u v : ℝ}
    (v0 : 0 ≤ v) (x : Sp A J Val) : Q (fun g => (if g j = Y j then u + v else u) * F g) x
      ≤ (u + 2 * p * v) * Q F (Pl j x) + (u + 2 * v) * Q F ((1 - Pl j) x) := by
  have c : Commute (rt F : Sp A J Val →ₗ[ℂ] _) (Pl j) := dg_cell _ _ _ fun _ g v => by simp only [i]
  have e : Q (fun g => (if g j = Y j then u + v else u) * F g) x
      = u * ‖rt F x‖ ^ 2 + v * ‖pj (fun b => b.2 j ∈ ({Y j} : Finset Val)) (rt F x)‖ ^ 2 := by
    rw [pj_norm, rt_norm h, Q, Q, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [rt, dg_ap, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h _), mem_singleton]
    split_ifs <;> ring
  rw [e, ← rt_norm h, ← rt_norm h, ← Module.End.mul_apply (rt F), ← Module.End.mul_apply (rt F), c.eq,
    ((Commute.one_right _).sub_right c).eq, Module.End.mul_apply, Module.End.mul_apply]
  generalize rt F x = y
  have P := avg_proj (A := A) (Val := Val) j univ_nonempty
  have d := dens_bound j univ_nonempty {Y j} (ε := p) (by simpa using hp) (Pl j y)
  rw [P.ap] at d
  have d' := (pj_proj fun b : Bas A J Val => b.2 j ∈ ({Y j} : Finset Val)).le ((1 - Pl j) y)
  generalize (pj fun b : Bas A J Val => b.2 j ∈ ({Y j} : Finset Val)) = D at *
  have s : ‖D y‖ ^ 2 ≤ 2 * p * ‖Pl j y‖ ^ 2 + 2 * ‖(1 - Pl j) y‖ ^ 2 := by
    rw [show D y = D (Pl j y) + D ((1 - Pl j) y) by simp, nadd]
    linarith [two_re (D (Pl j y)) (D ((1 - Pl j) y)) one_pos]
  rw [← P.pyth y]
  linarith [mul_le_mul_of_nonneg_left s v0]
theorem cells {u v : J → ℝ} (u0 : ∀ j, 0 ≤ u j) (v0 : ∀ j, 0 ≤ v j) (U : Finset J) : ∀ x : Sp A J Val,
    Q (fun g => ∏ j ∈ U, if g j = Y j then u j + v j else u j) x
      ≤ ∑ K ∈ U.powerset, (∏ j ∈ U, if j ∈ K then u j + 2 * v j else u j + 2 * p * v j) * ‖pat U K x‖ ^ 2 := by
  have p0 : 0 ≤ p := nonneg_of_mul_nonneg_left (one_pos.le.trans hp) (by exact_mod_cast Fintype.card_pos)
  induction U using Finset.induction_on with
  | empty => intro x; simp [Q, show (pat ∅ ∅ : Sp A J Val →ₗ[ℂ] _) = 1 from rfl, reg_norm]
  | insert j U h ih =>
    intro x
    have := u0 j
    have := v0 j
    simp only [prod_insert h]
    refine (one_cell Y hp (fun g => prod_nonneg fun i _ => by split_ifs; exacts [add_nonneg (u0 i) (v0 i), u0 i]) j
      (fun g y => prod_congr rfl fun i hi => by rw [Function.update_of_ne fun e : i = j => h (e ▸ hi)]) (v0 j) x).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (ih _) (by positivity)) (mul_le_mul_of_nonneg_left (ih _)
        (by positivity))).trans_eq ?_)
    rw [sum_powerset_insert h, mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun K hK => ?_
    · have : j ∉ K := fun c => h (mem_powerset.1 hK c)
      rw [pat_ins h, fc, if_neg this, if_neg this, mul_assoc (_ + _)]; rfl
    · have m : ∀ i ∈ U, i ∈ insert j K ↔ i ∈ K := fun i hi => by
        rw [mem_insert, or_iff_right fun e : i = j => h (e ▸ hi)]
      rw [pat_ins h, fc, if_pos (mem_insert_self _ _), if_pos (mem_insert_self _ _), mul_assoc,
        show (pat U (insert j K) : Sp A J Val →ₗ[ℂ] _) = pat U K from
          Finset.noncommProd_congr rfl (fun i hi => by simp only [fc, m i hi]) _]
      congr 2
      exact prod_congr rfl fun i hi => by simp only [m i hi]
/-- |N w N| ≤ 1.003 for w = 16^max(I − a + 1, 0). -/
theorem first {a : ℕ} (ha : a = 1 ∨ a = 2) (U : Finset J) (hU : U.card * p ≤ 1 / 2 ^ 16) (x : Sp A J Val) :
    Q (fun g => 16 ^ ((U.filter fun j => g j = Y j).card + 1 - a)) (few a U x) ≤ 1.003 * ‖x‖ ^ 2 := by
  have p0 : 0 ≤ p := nonneg_of_mul_nonneg_left (one_pos.le.trans hp) (by exact_mod_cast Fintype.card_pos)
  have al : ∀ s ⊆ U, (1 + 2 * p * 15) ^ s.card ≤ 1.001 := fun s hs => by
    have c : (s.card : ℝ) * p ≤ 1 / 2 ^ 16 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_card hs)) p0).trans hU
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp (2 * p * 15))) _).trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have W : ∀ (s : Finset J) (g : J → Val), (∏ j ∈ s, if g j = Y j then (1 + 15 : ℝ) else 1)
      = 16 ^ (s.filter fun j => g j = Y j).card := fun s g => by rw [← prod_filter, prod_const]; norm_num
  rcases ha with rfl | rfl
  · simp only [Nat.add_sub_cancel, ← W]
    refine (cells Y hp (fun _ => one_pos.le) (fun _ => by norm_num) U _).trans (few_sum 1 U _ (by norm_num) (fun K _ k => ?_) x)
    obtain rfl := card_eq_zero.1 (Nat.lt_one_iff.1 k)
    simp only [notMem_empty, if_false, prod_const]; linarith [al U Subset.rfl]
  set u : J → J → J → ℝ := fun j k i => if i = j ∨ i = k then 0 else 1 with hu
  set v : J → J → J → ℝ := fun j k i => if i = j ∨ i = k then 1 else 15 with hv
  have sp : ∀ j ∈ U, ∀ k ∈ U.erase j, ∀ f : J → ℝ → ℝ → ℝ, ∏ i ∈ U, f i (u j k i) (v j k i)
      = f j 0 1 * (f k 0 1 * ∏ i ∈ (U.erase j).erase k, f i 1 15) := fun j hj k hk f => by
    rw [← mul_prod_erase _ _ hj, ← mul_prod_erase _ _ hk, prod_congr rfl (s₁ := (U.erase j).erase k) fun i hi => by
      simp only [hu, hv, (mem_erase.1 hi).1, (mem_erase.1 (mem_erase.1 hi).2).1, or_self, if_false]; rfl]
    simp [hu, hv]
  have u0 : ∀ j k i, 0 ≤ u j k i := fun j k i => by simp only [hu]; split_ifs <;> norm_num
  have v0 : ∀ j k i, 0 ≤ v j k i := fun j k i => by simp only [hv]; split_ifs <;> norm_num
  have s1 : Q (fun g => 16 ^ ((U.filter fun j => g j = Y j).card + 1 - 2)) (few 2 U x) ≤ ‖few 2 U x‖ ^ 2 + 16 * ∑ j ∈ U,
      ∑ k ∈ U.erase j, Q (fun g => ∏ i ∈ U, if g i = Y i then u j k i + v j k i else u j k i) (few 2 U x) := by
    simp only [Q]
    rw [sum_congr rfl fun j _ => sum_comm, sum_comm, reg_norm, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    simp only [← sum_mul]
    rw [← mul_assoc, ← one_add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have n : ∀ j k, 0 ≤ ∏ i ∈ U, if b.2 i = Y i then u j k i + v j k i else u j k i := fun j k =>
      prod_nonneg fun i _ => by split_ifs; exacts [add_nonneg (u0 _ _ _) (v0 _ _ _), u0 _ _ _]
    rcases le_or_gt (U.filter fun j => b.2 j = Y j).card 1 with c | c
    · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun j _ => sum_nonneg fun k _ => n j k))
    obtain ⟨j, hj, k, hk, ne⟩ := one_lt_card.1 c
    have mk : k ∈ U.erase j := mem_erase.2 ⟨ne.symm, (mem_filter.1 hk).1⟩
    have l := (single_le_sum (fun k _ => n j k) mk).trans
      (single_le_sum (fun j _ => sum_nonneg fun k (_ : k ∈ U.erase j) => n j k) (mem_filter.1 hj).1)
    rw [sp j (mem_filter.1 hj).1 k mk fun i u v => if b.2 i = Y i then u + v else u, if_pos (mem_filter.1 hj).2,
      if_pos (mem_filter.1 hk).2, W, filter_erase, filter_erase, card_erase_of_mem (mem_erase.2 ⟨ne.symm, hk⟩),
      card_erase_of_mem hj] at l
    rw [show (U.filter fun j => b.2 j = Y j).card + 1 - 2 = (U.filter fun j => b.2 j = Y j).card - 1 - 1 + 1 by omega,
      pow_succ]
    linarith
  have s2 := sum_le_sum fun j (_ : j ∈ U) => sum_le_sum fun k (_ : k ∈ U.erase j) =>
    cells Y hp (u0 j k) (v0 j k) U (few 2 U x)
  rw [sum_congr rfl fun j (_ : j ∈ U) => sum_comm (t := U.powerset), sum_comm (t := U.powerset)] at s2
  simp only [← sum_mul] at s2
  have s3 := s2.trans (few_sum 2 U _ (m := 0.003 / 16) (by norm_num) (fun K _ hK => ?_) x)
  · linarith [(few_proj 2 U).le x]
  have K1 : ∀ i ∈ K, ∀ j ∈ K, i = j := card_le_one.1 (by omega)
  have t : ∀ j ∈ U, ∀ k ∈ U.erase j, (∏ i ∈ U, if i ∈ K then u j k i + 2 * v j k i else u j k i + 2 * p * v j k i)
      ≤ 1.001 * (124 * p ^ 2 + 4 * p * ((if j ∈ K then 1 else 0) + if k ∈ K then 1 else 0)) := fun j hj k hk => by
    rw [sp j hj k hk fun i u v => if i ∈ K then u + 2 * v else u + 2 * p * v, prod_ite, prod_const, prod_const]
    have a := al (((U.erase j).erase k).filter fun i => ¬ i ∈ K)
      ((filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
    have q := sq_nonneg p
    by_cases c : j ∈ K ∨ k ∈ K
    · rw [filter_eq_empty_iff.2 fun i hi m => c.elim (fun c => (mem_erase.1 (mem_erase.1 hi).2).1 (K1 _ m _ c))
        fun c => (mem_erase.1 hi).1 (K1 _ m _ c), card_empty, pow_zero]
      have b := mul_le_mul_of_nonneg_left a p0
      split_ifs with c1 c2 c2
      exacts [absurd (K1 _ c2 _ c1) (mem_erase.1 hk).1, by linarith, by linarith, by tauto]
    · have b : (1 + 2 * 15 : ℝ) ^ (((U.erase j).erase k).filter fun i => i ∈ K).card ≤ (1 + 2 * 15) ^ 1 :=
        pow_le_pow_right₀ (by norm_num) ((card_le_card fun i hi => (mem_filter.1 hi).2).trans (by omega))
      have d := mul_le_mul_of_nonneg_left (mul_le_mul b a (by positivity) (by norm_num)) q
      simp only [if_neg (not_or.1 c).1, if_neg (not_or.1 c).2]
      linarith
  refine (sum_le_sum fun j hj => (sum_le_sum (t j hj)).trans (sum_le_sum_of_subset_of_nonneg (erase_subset j U)
    fun k _ _ => by split_ifs <;> positivity)).trans ?_
  have c : (∑ k ∈ U, if k ∈ K then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_boole]; exact_mod_cast (card_le_card fun i hi => (mem_filter.1 hi).2).trans (show K.card ≤ 1 by omega)
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  have l0 : 0 ≤ (U.card : ℝ) * p := by positivity
  linarith [mul_le_mul_of_nonneg_left c l0, mul_le_mul hU hU l0 (by norm_num)]
end TagCount

end QueryEngine
