import Aggregate.Inner.Proof.Machine.R7
import Aggregate.Inner.Statement.Verifier
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Mod.Mach

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

noncomputable def rankSum [Algebra K E] (c : ℕ) (M : Rm K) (χ χ' η' : E) (b : Tab K) : E :=
  ∑ x ∈ range (2 ^ M.n), ((if x ∈ M.bm then χ ^ slotOf c M x else χ' ^ (x + 1)) * M.wd η' b 2 x +
    (if 2 ^ c ≤ x ∧ x < M.s then χ ^ x else 0) * M.wd η' b 0 (M.we + 4 * x))

theorem slotOf_lt (c : ℕ) (M : Rm K) {x x' : ℕ} (hx : x ∈ M.bm) (h : x < x') :
    slotOf c M x < slotOf c M x' := by
  unfold slotOf
  refine Nat.add_lt_add_left (card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩) _
  · simp only [mem_filter] at hy ⊢; exact ⟨hy.1, by omega⟩
  · simpa using hs (mem_filter.2 ⟨hx, h⟩)

theorem slotOf_inj (c : ℕ) (M : Rm K) {x x' : ℕ} (hx : x ∈ M.bm) (hx' : x' ∈ M.bm)
    (h : slotOf c M x = slotOf c M x') : x = x' := by
  rcases lt_trichotomy x x' with l | l | l
  · exact absurd h (slotOf_lt c M hx l).ne
  · exact l
  · exact absurd h (slotOf_lt c M hx' l).ne'

theorem slotOf_top (c : ℕ) (M : Rm K) (hM : M.Ok) : slotOf c M (2 ^ M.n) = 2 ^ c + M.bm.card := by
  unfold slotOf
  rw [filter_true_of_mem fun x hx => mem_range.1 (hM.stmt.2 hx)]

theorem slotOf_mem (c : ℕ) (M : Rm K) (hM : M.Ok) (hC : Count c M) {x : ℕ} (hx : x ∈ M.bm) :
    2 ^ c ≤ slotOf c M x ∧ slotOf c M x < M.s := by
  have := slotOf_lt c M hx (mem_range.1 (hM.stmt.2 hx))
  rw [slotOf_top c M hM, ← hC.1] at this
  exact ⟨Nat.le_add_right _ _, this⟩

variable [CharP E 2]

theorem rank_prod (c : ℕ) (M : Rm K) (χ : E) (x : ℕ) :
    χ ^ 2 ^ c * ∏ y ∈ range x, (1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1)) = χ ^ slotOf c M x := by
  have e : ∀ y, 1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1) = if y ∈ M.bm then χ else 1 :=
    fun y => by
      split_ifs
      · linear_combination CharTwo.two_eq_zero (R := E)
      · simp
  simp only [e]
  rw [prod_ite, prod_const, prod_const_one, mul_one, ← pow_add, slotOf]
  congr 3
  ext y
  simp [and_comm]

theorem cL_eq (c : ℕ) (M : Rm K) {χ : E} (hχ : χ ≠ 1) (χ' : E) (pt : ℕ → E) :
    (χ + 1)⁻¹ * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x *
        (χ ^ 2 ^ c * ∏ y ∈ range x, (1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1)) +
          χ ^ 2 ^ c * ∏ y ∈ range (x + 1), (1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1))) +
      χ' * ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * χ' ^ x * (1 + if x ∈ M.bm then (1 : E) else 0) =
    ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * if x ∈ M.bm then χ ^ slotOf c M x else χ' ^ (x + 1) := by
  have h2 := CharTwo.two_eq_zero (R := E)
  have h1 : χ + 1 ≠ 0 := fun e => hχ (CharTwo.add_eq_zero.1 e)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_range_succ, ← mul_assoc (χ ^ 2 ^ c), rank_prod c M]
  have hi := inv_mul_cancel₀ h1
  split_ifs
  · linear_combination (eqv M.n pt x * χ ^ slotOf c M x) * hi +
      ((χ + 1)⁻¹ * eqv M.n pt x * χ ^ slotOf c M x + χ' * eqv M.n pt x * χ' ^ x) * h2
  · linear_combination ((χ + 1)⁻¹ * eqv M.n pt x * χ ^ slotOf c M x) * h2

theorem cR_eq (c : ℕ) (M : Rm K) (hC : Count c M) (χ : E) (pt : ℕ → E) :
    ∑ x ∈ range M.s, eqv M.n pt x * χ ^ x +
      (∏ i ∈ range c, (1 + pt i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico c M.n, (1 + pt i) =
    ∑ x ∈ range (2 ^ M.n), eqv M.n pt x * if 2 ^ c ≤ x ∧ x < M.s then χ ^ x else 0 := by
  have hs : 2 ^ c ≤ M.s := by rw [hC.1]; omega
  have h4 : c ≤ M.n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (hs.trans hC.2)
  have e : (∏ i ∈ range c, (1 + pt i * (1 + χ ^ 2 ^ i))) * ∏ i ∈ Ico c M.n, (1 + pt i) =
      ∑ x ∈ range (2 ^ c), eqv M.n pt x * χ ^ x := by
    rw [← sum_eqv_pow, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    have := eqv_add (a := c) (mem_range.1 hx) (M.n - c) 0 pt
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

variable [Algebra K E]

theorem rankSum_zero (c : ℕ) (M : Rm K) (hM : M.Ok) (hC : Count c M) (b : Tab K)
    (h : ∀ π, ∀ x < 2 ^ M.n, ∀ w < 5,
      M.c3 b π 2 x w = if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * slotOf c M x) w else 0)
    (χ χ' η' : E) : rankSum c M χ χ' η' b = 0 := by
  rw [rankSum, sum_add_distrib, CharTwo.add_eq_zero]
  have e1 : ∀ x ∈ range (2 ^ M.n), (if x ∈ M.bm then χ ^ slotOf c M x else χ' ^ (x + 1)) *
      M.wd η' b 2 x = if x ∈ M.bm then χ ^ slotOf c M x * M.wd η' b 0 (M.we + 4 * slotOf c M x)
        else 0 := fun x hx => by
    have hx := mem_range.1 hx
    split_ifs with hb
    · congr 1
      exact sum_congr rfl fun w hw => by
        rw [h 0 x hx w (mem_range.1 hw), h 1 x hx w (mem_range.1 hw), if_pos hb, if_pos hb]
    · rw [Rm.wd, sum_eq_zero fun w hw => by
        rw [h 0 x hx w (mem_range.1 hw), h 1 x hx w (mem_range.1 hw), if_neg hb, if_neg hb]; simp,
        mul_zero]
  rw [sum_congr rfl e1]
  simp only [ite_mul, zero_mul, ← sum_filter]
  have f1 : (range (2 ^ M.n)).filter (· ∈ M.bm) = M.bm := by
    ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hM.stmt.2 h, h⟩⟩
  have f2 : (range (2 ^ M.n)).filter (fun x => 2 ^ c ≤ x ∧ x < M.s) = M.bm.image (slotOf c M) := by
    symm
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      have := slotOf_mem c M hM hC hx
      exact mem_filter.2 ⟨mem_range.2 (this.2.trans_le hC.2), this⟩
    · rw [card_image_of_injOn fun x hx x' hx' => slotOf_inj c M hx hx']
      refine le_trans (card_le_card (t := Ico (2 ^ c) M.s) fun y hy => mem_Ico.2 (mem_filter.1 hy).2) ?_
      rw [Nat.card_Ico, hC.1]; omega
  rw [f1, f2, sum_image fun x hx x' hx' => slotOf_inj c M hx hx']

theorem chance_rank [Fintype E] (c : ℕ) (M : Rm K) (hM : M.Ok) (hC : Count c M) (b : Tab K) {π : Fin 2}
    {x w : ℕ} (hx : x < 2 ^ M.n) (hw : w < 5)
    (h : M.c3 b π 2 x w ≠ if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * slotOf c M x) w else 0) :
    chance {d : Fin 14 → E | rankSum c M (point d 9) (point d 10) (point d 11) b = 0} ≤
      ((9 + 2 ^ M.n : ℕ) : ℚ) / Fintype.card E := by
  set f : E → E := fun r => M.wd r b 2 x +
    if x ∈ M.bm then M.wd r b 0 (M.we + 4 * slotOf c M x) else 0 with hc
  have h1 : chance {d : Fin 14 → E | f (point d 11) = 0} ≤ ((9 : ℕ) : ℚ) / Fintype.card E := by
    refine chance_le_of_lines 11 _ (by positivity) fun d => ?_
    refine le_trans (le_of_eq ?_) (chance_wd (fun π w => algebraMap K E (M.c3 b π 2 x w) +
      algebraMap K E (if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * slotOf c M x) w else 0)) (π := π) hw
      fun e => h ((algebraMap K E).injective (CharTwo.add_eq_zero.1 e)))
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, point_update, hc, Rm.wd]
    rw [show Function.update (point d) ((11 : Fin 14) : ℕ) r 11 = r from Function.update_self ..]
    refine Eq.congr_left ?_
    split_ifs
    · rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    · simp
  have h2 : chance {d : Fin 14 → E | f (point d 11) ≠ 0 ∧
      rankSum c M (point d 9) (point d 10) (point d 11) b = 0} ≤
      ((2 ^ M.n : ℕ) : ℚ) / Fintype.card E := by
    by_cases hb : x ∈ M.bm
    · refine chance_le_of_lines 9 _ (by positivity) fun d => ?_
      by_cases hz : f (point d 11) = 0
      · refine le_trans (chance_mono (B := ∅) fun r hr => hr.1 ?_) (by rw [chance_empty]; positivity)
        rwa [point_update, Function.update_of_ne (by decide)]
      obtain ⟨m1, m2⟩ := slotOf_mem c M hM hC hb
      have z := Nat.two_pow_pos c
      refine le_trans (chance_mono fun r hr => ?_) (chance_two (range (2 ^ M.n))
        (fun y => if y ∈ M.bm then slotOf c M y else 0) (fun y => y)
        (fun y => (if y ∈ M.bm then 1 else point d 10 ^ (y + 1)) * M.wd (point d 11) b 2 y)
        (fun y => if 2 ^ c ≤ y ∧ y < M.s then M.wd (point d 11) b 0 (M.we + 4 * y) else 0)
        (k := slotOf c M x) (fun y hy => ⟨?_, (mem_range.1 hy).le⟩) ?_)
      · have := hr.2
        rw [point_update, Function.update_of_ne (show 10 ≠ ((9 : Fin 14) : ℕ) by decide),
          Function.update_of_ne (show 11 ≠ ((9 : Fin 14) : ℕ) by decide),
          show Function.update (point d) ((9 : Fin 14) : ℕ) r 9 = r from Function.update_self ..]
          at this
        refine Eq.trans (sum_congr rfl fun y _ => ?_) this
        split_ifs <;> ring
      · split_ifs with hy'
        · exact ((slotOf_mem c M hM hC hy').2.trans_le hC.2).le
        · exact Nat.zero_le _
      · rw [sum_add_distrib, sum_eq_single_of_mem x (mem_range.2 hx) fun y _ hne => by
          split_ifs with a1 a2 a3
          · exact absurd (slotOf_inj c M a1 hb a2) hne
          · rfl
          · omega
          · rfl, sum_ite_eq', if_pos (mem_range.2 (m2.trans_le hC.2))]
        simpa [hc, hb, m1, m2] using hz
    · refine chance_le_of_lines 10 _ (by positivity) fun d => ?_
      by_cases hz : f (point d 11) = 0
      · refine le_trans (chance_mono (B := ∅) fun r hr => hr.1 ?_) (by rw [chance_empty]; positivity)
        rwa [point_update, Function.update_of_ne (by decide)]
      refine le_trans (chance_mono fun r hr => ?_) (chance_two (range (2 ^ M.n))
        (fun y => if y ∈ M.bm then 0 else y + 1) (fun _ => 0)
        (fun y => (if y ∈ M.bm then point d 9 ^ slotOf c M y else 1) * M.wd (point d 11) b 2 y)
        (fun y => (if 2 ^ c ≤ y ∧ y < M.s then point d 9 ^ y else 0) *
          M.wd (point d 11) b 0 (M.we + 4 * y))
        (k := x + 1) (fun y hy => ⟨?_, Nat.zero_le _⟩) ?_)
      · have := hr.2
        rw [point_update, Function.update_of_ne (show 9 ≠ ((10 : Fin 14) : ℕ) by decide),
          Function.update_of_ne (show 11 ≠ ((10 : Fin 14) : ℕ) by decide),
          show Function.update (point d) ((10 : Fin 14) : ℕ) r 10 = r from Function.update_self ..]
          at this
        refine Eq.trans (sum_congr rfl fun y _ => ?_) this
        split_ifs <;> ring
      · have := mem_range.1 hy
        split_ifs <;> omega
      · rw [sum_eq_single_of_mem x (mem_range.2 hx) fun y _ hne => by
          by_cases hy : y ∈ M.bm <;> simp [hy, hne]]
        simpa [hc, hb] using hz
  refine le_trans (chance_mono fun d hd => ?_) ((chance_union_le _ _).trans
    ((add_le_add h1 h2).trans (le_of_eq (by push_cast; ring))))
  by_cases hz : f (point d 11) = 0
  · exact Or.inl hz
  · exact Or.inr ⟨hz, hd⟩

theorem r7_owes [Fintype E] (c : ℕ) (M : Rm K) (b : Tab K) (χ χ' η' : E) (hM : M.Ok)
    (hC : Count c M) (hχ : χ ≠ 1) :
    StepOwes E (M.s ≤ 2 ^ M.n ∧ rankSum c M χ χ' η' b = 0) (M.Both b) (r7 c M χ χ' η') := by
  set A : ℕ → E := fun x => if x ∈ M.bm then χ ^ slotOf c M x else χ' ^ (x + 1) with hA
  set R : ℕ → E := fun x => if 2 ^ c ≤ x ∧ x < M.s then χ ^ x else 0 with hR
  set Q : (ℕ → E) → E := fun p => (∑ x ∈ range (2 ^ M.n), eqv M.n p x * A x) * M.rankB η' b p +
    (∑ x ∈ range (2 ^ M.n), eqv M.n p x * R x) * M.rankD η' b p with hQ
  have hd : MDeg 2 Q :=
    ((mdeg_of_aff (aff_ext1 _ _)).mul (mdeg_of_aff (aff_ext1 _ _))).add
      ((mdeg_of_aff (aff_ext1 _ _)).mul (mdeg_of_aff (aff_ext1 _ _)))
  have hs : wSum wtOne Q (List.range M.n) (fun _ => 0) = rankSum c M χ χ' η' b := by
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
    rw [cL_eq c M hχ, cR_eq c M hC, ← h1, ← h2] at hc
    exact hc.symm
  · exact (M.top_bit hM).2 hC.2
  · beta_reduce
    rw [rank_prod c M, prod_bits, slotOf_top c M hM, Nat.mod_eq_of_lt hM.stmt.1, hC.1]
  · refine nd_bind (fun o ho => ?_) (over_live' (poly_live (d := 2) (by norm_num)) hd h0
      (lt_one_of hδ) List.nodup_range _ (by rw [hs]; exact hin.2.symm))
    refine nd_send (M.rankB η' b o.2, M.rankD η' b o.2) (nd_check ?_ fun h => doomed_ret.1 h
      ((M.both_rank hM b η' o.2 _).2 ⟨rfl, rfl⟩))
    rw [cL_eq c M hχ, cR_eq c M hC]
    exact ho.symm

theorem r7_refuses [Fintype E] (c : ℕ) (M : Rm K) (hM : M.Ok) {χ : E} (χ' η' : E)
    (h : ¬ (M.s ≤ 2 ^ M.n ∧ χ ^ (2 ^ c + M.bm.card) = χ ^ M.s)) (κ : ENNReal) :
    Doomed κ (fun _ => True) (r7 c M χ χ' η') := by
  refine doomed_check.2 fun ⟨h1, h2⟩ => absurd ⟨(M.top_bit hM).1 h1, ?_⟩ h
  beta_reduce at h2
  rwa [rank_prod c M, prod_bits, slotOf_top c M hM, Nat.mod_eq_of_lt hM.stmt.1] at h2

end Aggregate.Iop.Mod.Mach
