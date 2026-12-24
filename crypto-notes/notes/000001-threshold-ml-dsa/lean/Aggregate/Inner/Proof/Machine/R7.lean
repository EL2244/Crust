import Aggregate.Inner.Proof.Machine.Rank

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem sum_eqv_pow (p : ℕ → E) (χ : E) : ∀ k, ∑ x ∈ range (2 ^ k), eqv k p x * χ ^ x =
    ∏ i ∈ range k, (1 + p i * (1 + χ ^ 2 ^ i))
  | 0 => by simp [eqv]
  | k + 1 => by
    rw [sum_pow_succ, prod_range_succ, ← sum_eqv_pow p χ k, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [eqv_low (mem_range.1 hx), eqv_high (mem_range.1 hx)]
    ring

variable [CharP E 2]

theorem sum_eqv_block {l m c : ℕ} (hl : l ≤ m) (hc : c < 2 ^ (m - l)) {P : ℕ → E}
    (h : ∀ k, l ≤ k → k < m → P k = bitsOf c (k - l)) (F : ℕ → E) :
    ∑ e ∈ range (2 ^ m), eqv m P e * F e = ∑ x ∈ range (2 ^ l), eqv l P x * F (2 ^ l * c + x) := by
  have e := sum_eqv_add l (m - l) P F
  rw [Nat.add_sub_cancel' hl] at e
  rw [e, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_assoc, ← mul_sum]
  rw [sum_eqv_of_bits hc fun k hk => by rw [h (l + k) (by omega) (by omega), Nat.add_sub_cancel_left]]

theorem Rm.cL_eq (M : Rm K) {χ : E} (hχ : χ ≠ 1) (χ' : E) (pt : ℕ → E) :
    (χ + 1)⁻¹ * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x *
        (χ ^ 16 * ∏ y ∈ range x, (1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1)) +
          χ ^ 16 * ∏ y ∈ range (x + 1), (1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1))) +
      χ' * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * χ' ^ x * (1 + if x ∈ M.bm then (1 : E) else 0) =
    ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * if x ∈ M.bm then χ ^ M.slotOf x else χ' ^ (x + 1) := by
  have h2 := CharTwo.two_eq_zero (R := E)
  have h1 : χ + 1 ≠ 0 := fun e => hχ (CharTwo.add_eq_zero.1 e)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_range_succ, ← mul_assoc (χ ^ 16), M.rank_prod]
  have hi := inv_mul_cancel₀ h1
  split_ifs
  · linear_combination (eqv M.n pt x * χ ^ M.slotOf x) * hi +
      ((χ + 1)⁻¹ * eqv M.n pt x * χ ^ M.slotOf x + χ' * eqv M.n pt x * χ' ^ x) * h2
  · linear_combination ((χ + 1)⁻¹ * eqv M.n pt x * χ ^ M.slotOf x) * h2

theorem Rm.cR_eq (M : Rm K) (hM : M.Ok) (hC : M.Count) (χ : E) (pt : ℕ → E) :
    ∑ x ∈ range M.s, eqv M.n pt x * χ ^ x +
      (∏ i ∈ range 4, (1 + pt i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico 4 M.n, (1 + pt i) =
    ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * if 16 ≤ x ∧ x < M.s then χ ^ x else 0 := by
  have h4 : 4 ≤ M.n := hM.sizes.2.2.2.2.2.1
  have hs : 16 ≤ M.s := by rw [hC.1]; omega
  have e : (∏ i ∈ range 4, (1 + pt i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico 4 M.n, (1 + pt i) =
      ∑ x ∈ range 16, eqv M.n pt x * χ ^ x := by
    rw [← sum_eqv_pow, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have := eqv_add (a := 4) (mem_range.1 hx) (M.n - 4) 0 pt
    rw [Nat.add_sub_cancel' h4, mul_zero, zero_add] at this
    rw [this, prod_Ico_eq_prod_range]
    simp only [eqv, Nat.zero_testBit, Bool.false_eq_true, if_false]
    ring
  rw [e, ← sum_range_add_sum_Ico _ hs, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  simp only [mul_ite, mul_zero, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  have := hC.2
  simp only [mem_Ico, mem_filter, mem_range]
  omega

theorem Rm.top_bit (M : Rm K) (hM : M.Ok) :
    (∀ i < M.n, (bitsOf M.s M.n : E) * bitsOf M.s i = 0) ↔ M.s ≤ 2 ^ M.n := by
  have hs := hM.stmt.1
  rw [pow_succ] at hs
  constructor
  · intro h
    by_contra hc
    obtain ⟨u, hu⟩ : ∃ u, M.s = 2 ^ M.n + u := ⟨M.s - 2 ^ M.n, by omega⟩
    have hu2 : u < 2 ^ M.n := by omega
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (show u ≠ 0 by omega)
    have hin : i < M.n := by
      by_contra hn
      rw [Nat.testBit_lt_two_pow (hu2.trans_le (Nat.pow_le_pow_right (by norm_num)
        (not_lt.1 hn)))] at hi
      exact absurd hi (by simp)
    have := h i hin
    rw [hu, bitsOf, bitsOf, testBit_high hu2, testBit_add_lt u hin, hi] at this
    simp at this
  · intro h i hi
    rcases h.lt_or_eq with l | l
    · simp [bitsOf, testBit_low l]
    · simp [bitsOf, l, Nat.testBit_two_pow_of_ne hi.ne']

variable [Algebra K E]

noncomputable def Rm.rankB (M : Rm K) (η' : E) (b : Tab K) (pt : ℕ → E) : E :=
  ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * M.wd η' b 2 x
noncomputable def Rm.rankD (M : Rm K) (η' : E) (b : Tab K) (pt : ℕ → E) : E :=
  ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * M.wd η' b 0 (M.we + 4 * x)

theorem Rm.wd_region (M : Rm K) (hM : M.Ok) (b : Tab K) {g : ℕ} (hg : g < 4) (η' : E) (p : ℕ → E)
    (v : E) : (M.onC3 (M.region g p fun w => if w < 5 then η' ^ w else 0) M.k64 (η' ^ 5) p v).Holds
      M.β M.grp b ↔ ∑ e ∈ range (2 ^ M.le), eqv M.le p e * M.wd η' b g e = v := by
  rw [M.region_holds hM b hg]
  refine Eq.congr_left ?_
  simp only [M.sum_k64, Rm.wd, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← sum_subset (range_subset_range.2 (show 5 ≤ 8 by norm_num)) fun w _ hw => by
    rw [if_neg (mt mem_range.2 hw), zero_mul]]
  exact sum_congr rfl fun w hw => by rw [if_pos (mem_range.1 hw)]; ring

theorem Rm.both_rank (M : Rm K) (hM : M.Ok) (b : Tab K) (η' : E) (pt : ℕ → E) (v : E × E) :
    M.Both b (M.onC3 (M.region 2 (fun k => if k < M.n then pt k else 0)
        fun w => if w < 5 then η' ^ w else 0) M.k64 (η' ^ 5)
        (fun k => if k < M.n then pt k else 0) v.1,
      M.onC3 (M.region 0 (fun k => if k < 2 then 0 else if k < M.n + 2 then pt (k - 2)
        else bitsOf (M.we >>> (M.n + 2)) (k - (M.n + 2))) fun w => if w < 5 then η' ^ w else 0)
        M.k64 (η' ^ 5) (fun k => if k < 2 then 0 else if k < M.n + 2 then pt (k - 2)
        else bitsOf (M.we >>> (M.n + 2)) (k - (M.n + 2))) v.2) ↔
      M.rankB η' b pt = v.1 ∧ M.rankD η' b pt = v.2 := by
  obtain ⟨⟨c, hc⟩, hwe⟩ := hM.blocks.1
  have hlr := hM.sizes.2.1
  have hn : M.n + 2 ≤ M.lr := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
  have hsh : M.we >>> (M.n + 2) = c := by
    rw [Nat.shiftRight_eq_div_pow, hc, Nat.mul_div_cancel_left _ (by positivity)]
  have hcl : c < 2 ^ (M.le - (M.n + 2)) := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (M.n + 2)) ?_
    rw [← pow_add, Nat.add_sub_cancel' (by omega), ← hc]
    have : 2 ^ M.lr ≤ 2 ^ M.le := Nat.pow_le_pow_right (by norm_num) hlr
    have : 0 < 2 ^ (M.n + 2) := by positivity
    omega
  unfold Rm.Both
  rw [M.wd_region hM b (by norm_num), M.wd_region hM b (by norm_num),
    sum_eqv_pad (m := M.n) (y := pt) (by omega) (fun k hk => if_pos hk)
      (fun k hk _ => if_neg (by omega)),
    sum_eqv_block (l := M.n + 2) (c := c) (by omega) hcl fun k hk _ => by
      rw [if_neg (by omega), if_neg (by omega), hsh], ← hc]
  refine and_congr Iff.rfl (Eq.congr_left ?_)
  rw [Nat.add_comm M.n 2, sum_eqv_add, Rm.rankD]
  refine sum_congr rfl fun x _ => ?_
  simp only [mul_right_comm _ (eqv M.n _ x), ← sum_mul]
  rw [sum_eqv_of_bits (x := 0) (by norm_num) fun k hk => by simp [hk, bitsOf], mul_comm,
    eqv_congr (p' := pt) fun k hk => by simp [hk, show ¬ 2 + k < 2 by omega]]
  norm_num

theorem r7_owes [Fintype E] : R7Owes K E := by
  intro M b χ χ' η' hM hC hχ
  set A : ℕ → E := fun x => if x ∈ M.bm then χ ^ M.slotOf x else χ' ^ (x + 1) with hA
  set R : ℕ → E := fun x => if 16 ≤ x ∧ x < M.s then χ ^ x else 0 with hR
  set Q : (ℕ → E) → E := fun p => (∑ x ∈ range (2 ^ M.n), eqv M.n p x * A x) * M.rankB η' b p +
    (∑ x ∈ range (2 ^ M.n), eqv M.n p x * R x) * M.rankD η' b p with hQ
  have hd : MDeg 2 Q :=
    ((mdeg_of_aff (aff_ext1 _ _)).mul (mdeg_of_aff (aff_ext1 _ _))).add
      ((mdeg_of_aff (aff_ext1 _ _)).mul (mdeg_of_aff (aff_ext1 _ _)))
  have hs : wSum wtOne Q (List.range M.n) (fun _ => 0) = M.rankSum χ χ' η' b := by
    rw [wSum_one (List.Perm.refl _) fun p p' h => by
      simp only [hQ, Rm.rankB, Rm.rankD, eqv_congr h]]
    refine sum_congr rfl fun x hx => ?_
    simp only [hQ, Rm.rankB, Rm.rankD, sum_eqv_bits (mem_range.1 hx), hA, hR]
  refine ⟨fun κ hκ hin => doomed_check.2 fun _ => ?_, fun δ h0 hδ hin => nd_check ⟨?_, ?_⟩ ?_⟩
  · refine Doomed.bind (fun o ho => ?_) (over_sound (poly_sound (d := 2) (by norm_num)) hd
      (small_le (d := 2) (by norm_num) hκ) List.nodup_range _
      (by rw [hs]; exact fun e => hin ⟨hC.2, e.symm⟩))
    intro v
    refine doomed_check.2 fun hc => doomed_ret.2 fun h => ho ?_
    obtain ⟨h1, h2⟩ := (M.both_rank hM b η' o.2 v).1 h
    rw [M.cL_eq hχ, M.cR_eq hM hC, ← h1, ← h2] at hc
    exact hc.symm
  · exact (M.top_bit hM).2 hC.2
  · beta_reduce
    rw [M.rank_prod, prod_bits, M.slotOf_top hM, Nat.mod_eq_of_lt hM.stmt.1, hC.1]
  · refine nd_bind (fun o ho => ?_) (over_live' (poly_live (d := 2) (by norm_num)) hd h0
      (lt_one_of hδ) List.nodup_range _ (by rw [hs]; exact hin.2.symm))
    refine nd_send (M.rankB η' b o.2, M.rankD η' b o.2) (nd_check ?_ fun h => doomed_ret.1 h
      ((M.both_rank hM b η' o.2 _).2 ⟨rfl, rfl⟩))
    rw [M.cL_eq hχ, M.cR_eq hM hC]
    exact ho.symm

theorem Rm.r7_refuses [Fintype E] (M : Rm K) (hM : M.Ok) {χ : E} (χ' η' : E)
    (h : ¬ (M.s ≤ 2 ^ M.n ∧ χ ^ (16 + M.bm.card) = χ ^ M.s)) (κ : ENNReal) :
    Doomed κ (fun _ => True) (M.r7 χ χ' η') := by
  refine doomed_check.2 fun ⟨h1, h2⟩ => absurd ⟨(M.top_bit hM).1 h1, ?_⟩ h
  beta_reduce at h2
  rwa [M.rank_prod, prod_bits, M.slotOf_top hM, Nat.mod_eq_of_lt hM.stmt.1] at h2

end Aggregate.Iop.Inner
