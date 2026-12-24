import Aggregate.Inner.Proof.Machine.R0
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum Aggregate.Iop.Front Aggregate.Iop.Complete
open scoped Classical

namespace Aggregate.Iop.Inner

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E]

theorem Rm.region_holds (M : Rm K) [Algebra K E] (hM : M.Ok) (b : Tab K) {g₀ : ℕ} (hg : g₀ < 4)
    (p ww wbit : ℕ → E) (y val : E) :
    (M.onC3 (M.region g₀ p ww) wbit y p val).Holds M.β M.grp b ↔
      ∑ w ∈ range 8, ww w * ∑ e ∈ range (2 ^ M.le), eqv M.le p e *
        ((1 + y) * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 0 g₀ e w) l +
          y * ∑ l : Fin 64, wbit l * bitE M.β (M.c3 b 1 g₀ e w) l) = val := by
  have hhc := hM.sizes.2.2.1
  rw [onC3_owes M b _ _ _ _ _ hM, sum_eq_single_of_mem g₀ (mem_range.2 hg) fun g _ hne => by
    simp [Rm.region, hne]]
  refine Eq.congr_left (sum_congr rfl fun w _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl fun e _ => ?_
  have := eqv_add (Nat.mod_lt e (show 0 < 2 ^ M.hc by positivity)) (M.le - M.hc) (e / 2 ^ M.hc) p
  rw [Nat.div_add_mod, Nat.add_sub_cancel' hhc] at this
  simp only [Rm.region, if_true, this]
  unfold drop
  ring

theorem Rm.sum_k64 (M : Rm K) [Algebra K E] (w : K) :
    ∑ l : Fin 64, (M.k64 l : E) * bitE M.β w l = algebraMap K E w := by
  conv_rhs => rw [← M.β.sum_repr w, map_sum]
  refine sum_congr rfl fun l _ => ?_
  have h : ∀ z : ZMod 2, z = 1 ∨ z = 0 := by decide
  simp only [Rm.k64, l.2, dif_pos, bitE, bit]
  rcases h (M.β.repr w l) with e | e <;> simp [e]

variable [CharP E 2]

theorem extHalves_add (m : ℕ) (p : ℕ → E) (y : E) (T T' : Fin 2 → ℕ → E) :
    extHalves m p y (fun π x => T π x + T' π x) = extHalves m p y T + extHalves m p y T' := by
  simp only [extHalves, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

theorem Rm.r8_holds (M : Rm K) [Algebra K E] (hM : M.Ok) (t : Items K) (b : Tab K) (u : E) :
    (M.r8 t u).Holds M.β M.grp b ↔ extHalves M.lclear (fun k => u ^ 2 ^ k) (u ^ 2 ^ M.lclear)
      (fun π j => algebraMap K E (M.c3 b π 3 (j / 8) (j % 8) + M.clearWord t π j)) = 0 := by
  have h3 : 3 ≤ M.lclear := le_max_left _ _
  have hle := hM.sizes.2.2.2.2.2.2.2.1
  simp only [map_add]
  rw [extHalves_add, CharTwo.add_eq_zero, Rm.r8, M.region_holds hM b (by norm_num)]
  refine Eq.congr_left ?_
  simp only [M.sum_k64]
  have e := sum_eqv_add 3 (M.lclear - 3) (fun k => u ^ 2 ^ k) fun x =>
    (1 + u ^ 2 ^ M.lclear) * algebraMap K E (M.c3 b 0 3 (x / 8) (x % 8)) +
      u ^ 2 ^ M.lclear * algebraMap K E (M.c3 b 1 3 (x / 8) (x % 8))
  rw [Nat.add_sub_cancel' h3] at e
  rw [extHalves, e, sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hw : w < 8 := mem_range.1 hw
  rw [sum_eqv_pad (m := M.lclear - 3) (y := fun k => u ^ 2 ^ (3 + k)) (by omega)
    (fun k hk => if_pos (by omega)) (fun k hk _ => if_neg (by omega)), mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show (2 ^ 3 * x + w) / 8 = x by omega, show (2 ^ 3 * x + w) % 8 = w by omega, mul_assoc]

omit [CharP E 2] in
theorem chance_two [Fintype E] (s : Finset ℕ) (e e' : ℕ → ℕ) (c c' : ℕ → E) {d k : ℕ}
    (he : ∀ i ∈ s, e i ≤ d ∧ e' i ≤ d)
    (hk : ∑ i ∈ s, ((if e i = k then c i else 0) + if e' i = k then c' i else 0) ≠ 0) :
    chance {r : E | ∑ i ∈ s, (c i * r ^ e i + c' i * r ^ e' i) = 0} ≤
      (d : ℚ) / Fintype.card E := by
  have hp : (∑ i ∈ s, (monomial (e i) (c i) + monomial (e' i) (c' i)) : E[X]) ≠ 0 := fun h => by
    have := congrArg (fun P => coeff P k) h
    simp only [finset_sum_coeff, coeff_add, coeff_monomial, coeff_zero] at this
    exact hk this
  refine le_trans (le_of_eq ?_) (Front.chance_roots _ hp (d := d) ?_)
  · congr 1
    ext r
    simp [eval_finset_sum]
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_add_le _ _).trans
      (max_le ((natDegree_monomial_le _).trans (he i hi).1)
        ((natDegree_monomial_le _).trans (he i hi).2))

omit [CharP E 2] in
theorem Rm.slotOf_lt (M : Rm K) {x x' : ℕ} (hx : x ∈ M.bm) (h : x < x') :
    M.slotOf x < M.slotOf x' := by
  unfold Rm.slotOf
  refine Nat.add_lt_add_left (card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩) _
  · simp only [mem_filter] at hy ⊢; exact ⟨hy.1, by omega⟩
  · simpa using hs (mem_filter.2 ⟨hx, h⟩)

theorem Rm.slotOf_inj (M : Rm K) {x x' : ℕ} (hx : x ∈ M.bm) (hx' : x' ∈ M.bm)
    (h : M.slotOf x = M.slotOf x') : x = x' := by
  rcases lt_trichotomy x x' with l | l | l
  · exact absurd h (M.slotOf_lt hx l).ne
  · exact l
  · exact absurd h (M.slotOf_lt hx' l).ne'

theorem Rm.slotOf_top (M : Rm K) (hM : M.Ok) : M.slotOf (2 ^ M.n) = 16 + M.bm.card := by
  unfold Rm.slotOf
  rw [filter_true_of_mem fun x hx => mem_range.1 (hM.stmt.2 hx)]

theorem Rm.slotOf_mem (M : Rm K) (hM : M.Ok) (hC : M.Count) {x : ℕ} (hx : x ∈ M.bm) :
    16 ≤ M.slotOf x ∧ M.slotOf x < M.s := by
  have := M.slotOf_lt hx (mem_range.1 (hM.stmt.2 hx))
  rw [M.slotOf_top hM, ← hC.1] at this
  exact ⟨Nat.le_add_right _ _, this⟩

theorem Rm.rank_prod (M : Rm K) (χ : E) (x : ℕ) :
    χ ^ 16 * ∏ y ∈ range x, (1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1)) = χ ^ M.slotOf x := by
  have e : ∀ y, 1 + (if y ∈ M.bm then (1 : E) else 0) * (χ + 1) = if y ∈ M.bm then χ else 1 :=
    fun y => by
      split_ifs
      · linear_combination CharTwo.two_eq_zero (R := E)
      · simp
  simp only [e]
  rw [prod_ite, prod_const, prod_const_one, mul_one, ← pow_add, Rm.slotOf]
  congr 3
  ext y
  simp [and_comm]

theorem prod_bits (χ : E) (s : ℕ) : ∀ k, ∏ i ∈ range k, (1 + bitsOf s i * (χ ^ 2 ^ i + 1)) =
    χ ^ (s % 2 ^ k)
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [prod_range_succ, prod_bits χ s k, Nat.mod_pow_succ, pow_add, bitsOf,
      Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ k) with h | h <;> simp [h]
    linear_combination CharTwo.two_eq_zero (R := E)

variable [Algebra K E]

theorem chance_wd [Fintype E] (D : Fin 2 → ℕ → E) {π : Fin 2} {w : ℕ} (hw : w < 5) (h : D π w ≠ 0) :
    chance {r : E | ∑ w ∈ range 5, r ^ w * ((1 + r ^ 5) * D 0 w + r ^ 5 * D 1 w) = 0} ≤
      ((9 : ℕ) : ℚ) / Fintype.card E := by
  have key : ∃ k, ∑ i ∈ range 5, ((if i = k then D 0 i else 0) +
      if i + 5 = k then D 0 i + D 1 i else 0) ≠ 0 := by
    by_cases h0 : D 0 w = 0
    · refine ⟨w + 5, ?_⟩
      rw [sum_eq_single_of_mem w (mem_range.2 hw) fun i hi hne => by
        have := mem_range.1 hi
        rw [if_neg (by omega), if_neg (by omega), add_zero], if_neg (by omega), if_pos rfl, h0]
      fin_cases π
      · exact absurd h0 h
      · simpa using h
    · refine ⟨w, ?_⟩
      rw [sum_eq_single_of_mem w (mem_range.2 hw) fun i hi hne => by
        rw [if_neg hne, if_neg (by omega), add_zero], if_pos rfl, if_neg (by omega), add_zero]
      exact h0
  obtain ⟨k, hk⟩ := key
  refine le_trans (le_of_eq ?_) (chance_two (range 5) (fun i => i) (fun i => i + 5) (D 0)
    (fun i => D 0 i + D 1 i) (d := 9) (fun i hi => by have := mem_range.1 hi; omega) hk)
  congr 1
  ext r
  simp only [Set.mem_setOf_eq]
  exact Eq.congr_left (sum_congr rfl fun i _ => by ring)

theorem Rm.chance_rank [Fintype E] (M : Rm K) (hM : M.Ok) (hC : M.Count) (b : Tab K) {π : Fin 2}
    {x w : ℕ} (hx : x < 2 ^ M.n) (hw : w < 5)
    (h : M.c3 b π 2 x w ≠ if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * M.slotOf x) w else 0) :
    chance {d : Fin 14 → E | M.rankSum (point d 9) (point d 10) (point d 11) b = 0} ≤
      ((9 + 2 ^ M.n : ℕ) : ℚ) / Fintype.card E := by
  set c : E → E := fun r => M.wd r b 2 x +
    if x ∈ M.bm then M.wd r b 0 (M.we + 4 * M.slotOf x) else 0 with hc
  have h1 : chance {d : Fin 14 → E | c (point d 11) = 0} ≤ ((9 : ℕ) : ℚ) / Fintype.card E := by
    refine chance_le_of_lines 11 _ (by positivity) fun d => ?_
    refine le_trans (le_of_eq ?_) (chance_wd (fun π w => algebraMap K E (M.c3 b π 2 x w) +
      algebraMap K E (if x ∈ M.bm then M.c3 b π 0 (M.we + 4 * M.slotOf x) w else 0)) (π := π) hw
      fun e => h ((algebraMap K E).injective (CharTwo.add_eq_zero.1 e)))
    congr 1
    ext r
    simp only [Set.mem_setOf_eq, point_update, hc, Rm.wd]
    rw [show Function.update (point d) ((11 : Fin 14) : ℕ) r 11 = r from Function.update_self ..]
    refine Eq.congr_left ?_
    split_ifs
    · rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    · simp
  have h2 : chance {d : Fin 14 → E | c (point d 11) ≠ 0 ∧
      M.rankSum (point d 9) (point d 10) (point d 11) b = 0} ≤
      ((2 ^ M.n : ℕ) : ℚ) / Fintype.card E := by
    by_cases hb : x ∈ M.bm
    · refine chance_le_of_lines 9 _ (by positivity) fun d => ?_
      by_cases hz : c (point d 11) = 0
      · refine le_trans (chance_mono (B := ∅) fun r hr => hr.1 ?_) (by rw [chance_empty]; positivity)
        rwa [point_update, Function.update_of_ne (by decide)]
      obtain ⟨m1, m2⟩ := M.slotOf_mem hM hC hb
      refine le_trans (chance_mono fun r hr => ?_) (chance_two (range (2 ^ M.n))
        (fun y => if y ∈ M.bm then M.slotOf y else 0) (fun y => y)
        (fun y => (if y ∈ M.bm then 1 else point d 10 ^ (y + 1)) * M.wd (point d 11) b 2 y)
        (fun y => if 16 ≤ y ∧ y < M.s then M.wd (point d 11) b 0 (M.we + 4 * y) else 0)
        (k := M.slotOf x) (fun y hy => ⟨?_, (mem_range.1 hy).le⟩) ?_)
      · have := hr.2
        rw [point_update, Function.update_of_ne (show 10 ≠ ((9 : Fin 14) : ℕ) by decide),
          Function.update_of_ne (show 11 ≠ ((9 : Fin 14) : ℕ) by decide),
          show Function.update (point d) ((9 : Fin 14) : ℕ) r 9 = r from Function.update_self ..]
          at this
        refine Eq.trans (sum_congr rfl fun y _ => ?_) this
        split_ifs <;> ring
      · split_ifs with hy'
        · exact ((M.slotOf_mem hM hC hy').2.trans_le hC.2).le
        · exact Nat.zero_le _
      · rw [sum_add_distrib, sum_eq_single_of_mem x (mem_range.2 hx) fun y _ hne => by
          split_ifs with a1 a2 a3
          · exact absurd (M.slotOf_inj a1 hb a2) hne
          · rfl
          · omega
          · rfl, sum_ite_eq', if_pos (mem_range.2 (m2.trans_le hC.2))]
        simpa [hc, hb, m1, m2] using hz
    · refine chance_le_of_lines 10 _ (by positivity) fun d => ?_
      by_cases hz : c (point d 11) = 0
      · refine le_trans (chance_mono (B := ∅) fun r hr => hr.1 ?_) (by rw [chance_empty]; positivity)
        rwa [point_update, Function.update_of_ne (by decide)]
      refine le_trans (chance_mono fun r hr => ?_) (chance_two (range (2 ^ M.n))
        (fun y => if y ∈ M.bm then 0 else y + 1) (fun _ => 0)
        (fun y => (if y ∈ M.bm then point d 9 ^ M.slotOf y else 1) * M.wd (point d 11) b 2 y)
        (fun y => (if 16 ≤ y ∧ y < M.s then point d 9 ^ y else 0) *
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
  by_cases hz : c (point d 11) = 0
  · exact Or.inl hz
  · exact Or.inr ⟨hz, hd⟩

end Aggregate.Iop.Inner
