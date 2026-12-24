import ExactSeeds.Filter.Statement.Hole
import ExactSeeds.Proof.SortingLines
import ExactSeeds.Proof.ValuesExact
import Common.Tools.Given
/-! # The hole, the count of its passing values, and the bits that open -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof ExactSeeds.Proof.Sorter
open Lines (Bit num agree)
open ExactSeeds.Sorter (Layout Row)
open scoped BigOperators

theorem outside : Outside := fun r y h0 h1 hr => by
  unfold HoleY; rcases distY_cases y with h | h <;> omega

theorem card_pass (lo hi e : ℤ) (h1 : -196 ≤ lo) (h2 : hi ≤ 196) (h3 : lo ≤ 1 ∧ -1 ≤ hi) (he : |e| ≤ 196) :
    (#{a ∈ Icc lo hi | 196 < |a + e|} : ℤ) = max 0 (hi + e - 196) + max 0 (-196 - e - lo) := by
  rw [abs_le] at he
  have : {a ∈ Icc lo hi | 196 < |a + e|} = Icc (max lo (197 - e)) hi ∪ Icc lo (min hi (-197 - e)) := by
    ext a; simp only [mem_filter, mem_Icc, mem_union, lt_abs, max_le_iff, le_min_iff]; omega
  rw [this, card_union_of_disjoint (disjoint_left.2 fun a h h' => by simp only [mem_Icc, max_le_iff, le_min_iff] at h h'; omega)]
  simp only [Nat.cast_add, Int.card_Icc]
  omega

theorem x_nonneg (r : ℕ) (e : ℤ) : 0 ≤ x r e := add_nonneg (le_max_left _ _) (le_max_left _ _)
theorem x_le {r : ℕ} (hr : r ≤ 196) {e : ℤ} (he : |e| ≤ 196) : x r e ≤ r := by rw [abs_le] at he; unfold x; omega
theorem x_zero {r : ℕ} {e : ℤ} (he : |e| ≤ 196 - r) : x r e = 0 := by rw [abs_le] at he; unfold x; omega
theorem counts : Counts := fun r hr => by
  refine ⟨fun e he => ⟨?_, ?_, x_nonneg r e, x_le hr he⟩, fun e => by unfold x; omega, fun e => x_zero⟩
  · rw [card_pass _ _ e (by omega) (by omega) (by omega) he]; unfold x; omega
  · rw [card_pass _ _ e (by omega) (by omega) (by omega) he]; unfold x; omega

/-! ## Bits -/

theorem bitOf_eq_one {p : Prop} : bitOf p = 1 ↔ p := by unfold bitOf; split_ifs with h <;> simp [h]
theorem val_cases (b : Bit) : b = 0 ∧ b.val = 0 ∨ b = 1 ∧ b.val = 1 := by revert b; decide
theorem mul_eq_one {a b : Bit} : a * b = 1 ↔ a = 1 ∧ b = 1 := by revert a b; decide
theorem one_add_eq_one {a : Bit} : 1 + a = 1 ↔ a = 0 := by revert a; decide
theorem one_add_eq_zero {a : Bit} : 1 + a = 0 ↔ a = 1 := by revert a; decide
theorem highZero_eq_one {v : Row} : highZero v = 1 ↔ num 9 v = num 6 v := by
  simp only [highZero, mul_eq_one, one_add_eq_one, num, sum_range_succ]
  rcases val_cases (v 6) with a | a <;> rcases val_cases (v 7) with b | b <;> rcases val_cases (v 8) with c | c <;>
    rw [a.2, b.2, c.2] <;> simp only [a.1, b.1, c.1, one_ne_zero, and_true, and_false, false_iff, true_iff] <;> omega
theorem num_lt (n : ℕ) (v : Row) : num n v < 2 ^ n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have := (v n).val_lt
    rw [num, sum_range_succ, pow_succ]
    change num n v + _ < _
    nlinarith [Nat.pos_of_ne_zero (pow_ne_zero n two_ne_zero : 2 ^ n ≠ 0)]
theorem num_six_le (v : Row) : ∃ t, num 9 v = num 6 v + 64 * t := by
  refine ⟨(v 6).val + 2 * (v 7).val + 4 * (v 8).val, ?_⟩
  simp only [num, sum_range_succ]; ring
/-- Adding the bit `b` to each digit keeps the number or complements it. -/
theorem num_flip (n : ℕ) (u : Row) (b : Bit) : num n (fun i => u i + b) = if b = 1 then 2 ^ n - 1 - num n u else num n u := by
  rcases val_cases b with h | h
  · simp [h.1]
  · rw [if_pos h.1, h.1]
    induction n with
    | zero => simp [num]
    | succ n ih =>
      have := num_lt n u
      rw [num, num, sum_range_succ, sum_range_succ, pow_succ]
      change num n _ + _ = _ - 1 - (num n u + _)
      rw [ih]
      rcases val_cases (u n) with g | g <;> rw [g.1] <;> simp [show ((1 : Bit) + 1).val = 0 from rfl, ZMod.val_one] <;> omega
/-- The nine low digits are under `r`, for `r ≤ 64`. -/
theorem small_iff {r : ℕ} (hr : r ≤ 64) (v : Row) : highZero v = 1 ∧ num 6 v < r ↔ num 9 v < r := by
  obtain ⟨t, ht⟩ := num_six_le v
  have := num_lt 6 v
  rw [highZero_eq_one]; omega
theorem equal_iff {r : ℕ} (hr : r ≤ 63) (v : Row) : highZero v = 1 ∧ num 6 v = r ↔ num 9 v = r := by
  obtain ⟨t, ht⟩ := num_six_le v
  have := num_lt 6 v
  rw [highZero_eq_one]; omega
theorem num_pay (u : Row) : num 9 (Lines.noncePay u) = num 9 u := sum_congr rfl fun i hi => by
  rw [Lines.noncePay, if_pos (mem_range.1 hi)]

theorem nonce_bit {r k h : ℕ} (hr : r ≤ 64) {s : Fq} {u : Row} (H : Lines.NonceFits k s h u) (hh : h ≠ 0) :
    nonceBit r u = 1 ↔ HoleY r (Lines.nonceOf k s) := by
  obtain ⟨-, -, -, h0, h1, flag, pay⟩ := H.2 hh
  have l := num_lt 9 u
  rw [nonceBit, mul_assoc, mul_eq_one, mul_eq_one, bitOf_eq_one, small_iff hr, num_flip, flag, HoleY]
  by_cases n : kindY (Lines.nonceOf k s) ≠ .far
  · have p := pay n
    rw [Lines.spot, num_pay, show Lines.noncePay u 10 = u 19 from rfl, show Lines.noncePay u 9 = 0 from rfl] at p
    rw [and_iff_right n]
    rcases val_cases (u 19) with g | g <;> rw [g.2] at p <;> simp only [g.1, zero_ne_one, if_false, if_true, ZMod.val_zero] at p ⊢ <;>
      push_cast at p <;> omega
  · refine iff_of_false (fun c => n c.1) fun c => n ?_
    rw [Ne, kindY_far h0 h1]
    rcases distY_cases (Lines.nonceOf k s) with d | d <;> omega
theorem given_scaled {α : Type} (p : PMF α) (test : α → Prop) (φ : α → ENNReal) :
    p.toOuterMeasure {a | test a} * mean (given p test) φ = mean p fun a => ind (test a) * φ a := by
  rw [mul_mean_given]
  exact congrArg _ (funext fun a => by unfold ind; split_ifs <;> simp)
theorem sum_ind_mul {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] (g : α → ENNReal) :
    ∑ a ∈ s, ind (P a) * g a = ∑ a ∈ s with P a, g a := by
  rw [sum_filter]; exact sum_congr rfl fun a _ => by unfold ind; split_ifs <;> simp
theorem law_of_scaled {α β : Type} {p : PMF α} {test : α → Prop} {f : α → β} {p' : PMF β} {c : ENNReal} (h0 : c ≠ 0) (h1 : c ≠ ⊤)
    (h : ∀ g : β → ENNReal, mean p (fun a => ind (test a) * g (f a)) = c * mean p' g) : (given p test).map f = p' := by
  have e : p.toOuterMeasure {a | test a} = c := by
    have := h fun _ => 1
    simp only [mean_const, mul_one] at this
    rw [← this, ← mean_ind]
  refine ext_mean fun g => (ENNReal.mul_right_inj h0 h1).1 ?_
  rw [mean_map, ← h, ← e, given_scaled]

theorem scaled_div {n : ENNReal} (h0 : n ≠ 0) (h1 : n ≠ ⊤) (a d : ENNReal) : n / d * (a / n) = a / d := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, mul_comm n a, mul_assoc, mul_left_comm n,
    ENNReal.mul_inv_cancel h0 h1, mul_one]
theorem nonceBit : NonceBit := fun r k hr => by
  refine ⟨fun s h u H hh => ⟨?_, nonce_bit hr H hh⟩, fun h1 h2 h ha hb => ?_⟩
  · obtain ⟨-, e, -, h0, h1, -⟩ := H.2 hh
    have := num_lt 20 u
    rw [nonce_bit hr H hh, ← not_iff_not, outside r _ h0 h1 (by omega), e]; omega
  have hq : q = 8380417 := rfl
  refine law_of_scaled (c := ((1048575 - 2 * r + 1 : ℕ) : ENNReal) / Fintype.card Fq) (by simp) (by simp [ENNReal.div_eq_top]) fun g => ?_
  rw [interval, mean_map', mean_unif, mean_unif, Fintype.card_fin, sum_ind_mul, scaled_div (by simp) (by simp)]
  refine congrArg (fun z : ENNReal => z / Fintype.card Fq) (Eq.symm ?_)
  refine sum_bij (fun (v : Fin (1048575 - 2 * r + 1)) _ => ((2 ^ 20 * h + r + v.val - k : ℕ) : Fq)) ?_ ?_ ?_ ?_
  · intro v _
    have := v.2
    rw [mem_filter, outside r _ (by unfold Lines.nonceOf; omega) (by unfold Lines.nonceOf; omega) (by omega)]
    unfold Lines.window Lines.nonceOf
    rw [ZMod.val_cast_of_lt (by omega)]
    exact ⟨mem_univ _, by omega, by omega, by omega⟩
  · intro v _ v' _ e
    have := v.2; have := v'.2
    have := congrArg ZMod.val e
    rw [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  · intro s hs
    rw [mem_filter, outside r _ (by unfold Lines.nonceOf; omega) (by unfold Lines.nonceOf; omega) (by omega)] at hs
    have := ZMod.val_lt s
    unfold Lines.window Lines.nonceOf at hs
    refine ⟨⟨(s.val + k) % 2 ^ 20 - r, by omega⟩, mem_univ _, ?_⟩
    rw [show 2 ^ 20 * h + r + ((s.val + k) % 2 ^ 20 - r) - k = s.val by omega, ZMod.natCast_val, ZMod.cast_id', id]
  · intro v _
    have := v.2
    refine congrArg g ?_
    unfold Lines.nonceOf
    rw [ZMod.val_cast_of_lt (by omega)]; omega

/-! ## Slots -/

/-- With no overflow, a fact on all slots in use is a fact on all flagged places, and the other slots have `ν = 0`. -/
theorem slots_iff {n : ℕ} {T : Layout} {φ : Row} (pay : ℕ → Row) (hn : n * 256 = 8 * T.size) (h : Fine T φ) (P : ℕ → Bit → Row → Prop)
    (h0 : ∀ j p, P j 0 p) : (∀ j < T.slots, P j (T.nu φ j) (T.got φ pay j)) ↔
      ∀ i : Fin (n * 256), φ i = 1 → P #{i' ∈ ExactSeeds.Sorter.flagged n φ | i' < i} 1 (pay i) := by
  refine ⟨fun H i hi => ?_, fun H j hj => ?_⟩
  · obtain ⟨hj, hnu, -, hg⟩ := slot_good pay h (hn ▸ i.2) hi
    have := H _ hj
    rwa [hnu, hg, ← card_start (n := n) i.2.le] at this
  · by_cases hN : ExactSeeds.Sorter.ones φ (8 * T.size) ≤ j
    · rw [(slot_empty pay h hj hN).1]; exact h0 _ _
    · rw [← hn, ones_eq, not_le] at hN
      have hc : ∀ hf : (Set.ofPred (φ · = 1)).Finite, j < #hf.toFinset := fun hf => hN.trans_le (Nat.count_le_card hf _)
      let i : Fin (n * 256) := ⟨_, Nat.nth_lt_of_lt_count hN⟩
      have e : ExactSeeds.Sorter.ones φ i = j := (ones_eq _ _).trans (Nat.count_nth hc)
      obtain ⟨-, hnu, -, hg⟩ := slot_good pay h (hn ▸ i.2) (Nat.nth_mem j hc)
      have := H i (Nat.nth_mem j hc)
      rw [show #{i' ∈ ExactSeeds.Sorter.flagged n φ | i' < i} = j from (card_start i.2.le).trans e] at this
      change T.nu φ (ExactSeeds.Sorter.ones φ i) = 1 at hnu
      change T.got φ pay (ExactSeeds.Sorter.ones φ i) = pay i at hg
      rw [e] at hnu hg
      rwa [hnu, hg]

theorem slot_bit {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ 63) {w : Fq} {p : Row} (hv : ExactSeeds.Sorter.value p = distW w + 512) (hb : p 10 = 1 → p 9 = 0) :
    slotBit r 1 p = 1 ↔ HoleW r w := by
  have l := num_lt 9 p
  have a := small_iff (r := r) (by omega) fun i => p i + p 10
  have b := equal_iff h2 fun i => p i + p 10
  rw [value_eq_spot, Lines.spot] at hv
  rw [num_flip 9] at a b
  rw [slotBit, one_mul, mul_eq_one, HoleW]
  rcases val_cases (p 9) with g | g
  · rw [g.1, zero_mul, add_zero, bitOf_eq_one, a]
    rcases val_cases (p 10) with k | k <;> rw [g.2, k.2] at hv <;> simp only [k.1, zero_ne_one, if_false, if_true] <;> push_cast at hv <;> omega
  · have k : p 10 = 0 := by
      rcases val_cases (p 10) with k | k
      · exact k.1
      · exact absurd ((hb k.1).symm.trans g.1) zero_ne_one
    rw [g.2, k, ZMod.val_zero] at hv
    rw [k, if_neg zero_ne_one] at a b
    rw [g.1, one_mul, k]
    have : bitOf (num 6 (fun i => p i + 0) < r) + bitOf (num 6 (fun i => p i + 0) = r) = 1 ↔
        num 6 (fun i => p i + 0) < r ∨ num 6 (fun i => p i + 0) = r := by
      unfold bitOf; split_ifs <;> simp_all
    rw [this, and_or_left, a, b]
    push_cast at hv; omega

theorem flagged_eq {n : ℕ} {φ : Row} {l : Leak n} (h : ∀ i : Fin (n * 256), φ i = 1 ↔ (l i).1 ≠ .far) : ExactSeeds.Sorter.flagged n φ = near l := by
  ext i; simp [ExactSeeds.Sorter.flagged, near, h]
theorem leakW_fst (w : Vec 6 Fq) (e : Vec 6 ℤ) (i) : (leakW w e i).1 = kindW (w i) := by simp only [leakW, leakAt]
theorem prod_eq_one {n : ℕ} {g : ℕ → Bit} : ∏ j ∈ range n, g j = 1 ↔ ∀ j < n, g j = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, mul_eq_one, ih, Nat.forall_lt_succ_right]
theorem hole_near {r : ℕ} (h : r ≤ 512) {w : Fq} (c : HoleW r w) : kindW w ≠ .far := by
  rw [Ne, kindW_far]; unfold HoleW at c; rcases distW_cases w with d | d <;> omega
theorem lone_hole {r : ℕ} (h : 1 ≤ r) {w : Fq} (c : kindW w = .lone) : HoleW r w := by
  rw [kindW_lone] at c; unfold HoleW; rcases distW_cases w with d | d <;> omega

theorem dropBit : DropBit := fun r T w φ pay h1 h2 hn hφ hp => by
  have f := fine_iff (φ := φ) hn
  rw [flagged_eq (l := leakW w 0) fun i => by rw [leakW_fst]; exact hφ i] at f
  rw [Filter.dropBit, one_add_eq_zero, mul_eq_one, ok_iff, Kept, ← f, prod_eq_one]
  refine ⟨fun ⟨h, H⟩ => ?_, fun ⟨H, _, h⟩ => ⟨h, ?_⟩⟩
  · have H' := (slots_iff pay hn h (fun _ ν p => 1 + slotBit r ν p = 1) fun _ _ => by simp [slotBit]).1 H
    have no (k) : ¬ HoleW r (w k) := fun c => by
      have n := hole_near (by omega) c
      have := one_add_eq_one.1 (H' k ((hφ k).2 n))
      rw [(slot_bit h1 h2 (hp k n).1 (hp k n).2).2 c] at this
      exact one_ne_zero this
    exact ⟨no, fun k c => no k (lone_hole h1 c), h⟩
  · refine (slots_iff pay hn h (fun _ ν p => 1 + slotBit r ν p = 1) fun _ _ => by simp [slotBit]).2 fun k hk => one_add_eq_one.2 ?_
    have n := (hφ k).1 hk
    rcases val_cases (slotBit r 1 (pay k)) with g | g
    · exact g.1
    · exact absurd ((slot_bit h1 h2 (hp k n).1 (hp k n).2).1 g.1) (H k)

theorem bitOf_eq_zero {p : Prop} : bitOf p = 0 ↔ ¬ p := by unfold bitOf; split_ifs with h <;> simp [h]
/-- With no overflow, all marks with no trim are 0 exactly if the table passes each near place. -/
theorem marks_iff {n : ℕ} {T : Layout} {φ : Row} {l : Leak n} (first : Bool) (v : ℕ → Fp) (hn : n * 256 = 8 * T.size)
    (hφ : ∀ i : Fin (n * 256), φ i = 1 ↔ (l i).1 ≠ .far) (h : ¬ (T.sorting n).Over (near l)) :
    (∀ j < T.slots, plainMark T φ first j (v j) = 0) ↔ ∀ i, (l i).1 ≠ .far → ¬ Table (v #{i' ∈ near l | i' < i}) := by
  have f := (fine_iff (φ := φ) hn).2 (flagged_eq hφ ▸ h)
  have := slots_iff (fun _ => 0) hn f (fun j ν _ => ν * bitOf (Table (v j)) = 0) fun _ _ => zero_mul _
  simp only [plainMark, ok_good f, add_self, ite_self, zero_add, this, one_mul, bitOf_eq_zero, flagged_eq hφ, hφ]

theorem noTrim : NoTrim := by
  refine ⟨fun r T w e φ v hn he hφ hv hk => ?_, fun n T y e φ v hn he hy hφ hv => ?_⟩
  · have no : ¬ (T.sorting 6).Over (near (leakW w e)) := fun o => hk.2.2 (near_leakW w e 0 ▸ o)
    have key : (∀ j < T.slots, plainMark T φ false j (v j) = 0) ↔ ∀ k, ¬ Refused (leakW w e k) := by
      rw [marks_iff (l := leakW w e) false v hn (fun i => by rw [leakW_fst]; exact hφ i) no]
      refine forall_congr' fun k => ?_
      have := hk.2.1 k
      have a := abs_le.1 (he k)
      rw [leakW_fst, show leakW w e k = leakAt (kindW (w k)) (distW (w k)) (e k) from rfl, passW_iff _ (he k)]
      by_cases n : kindW (w k) ≠ .far
      · rw [imp_iff_right n, hv k n, table_iff]
        rw [Ne, kindW_far] at n; rw [Ne, kindW_lone] at this
        have := kappa_range (w k)
        rcases distW_cases (w k) with d | d <;> omega
      · refine iff_of_true (fun c => absurd c n) ?_
        rw [not_not, kindW_far] at n; omega
    exact ⟨key.trans (forall_congr' fun k => ((lowTest (w k) (e k) (he k)).1.not).trans not_not), key.trans (and_iff_right no).symm⟩
  · have key : (∀ j < T.slots, plainMark T φ true j (v j) = 0) ↔ (T.sorting n).Clear (leakY y e) := by
      by_cases o : (T.sorting n).Over (near (leakY y e))
      · refine iff_of_false (fun h => ?_) fun h => h.1 o
        have bad : T.ok φ = 0 := ok_bad fun f => (fine_iff hn).1 f (flagged_eq (l := leakY y e) hφ ▸ o)
        have := h 0 T.pos
        rw [plainMark, (overflow T φ (fun _ => 0) bad 0).1, bad] at this
        simp at this
      rw [marks_iff (l := leakY y e) true v hn hφ o, Sorting.Clear, and_iff_right o]
      refine forall_congr' fun i => ?_
      have a := abs_le.1 (he i)
      have b := hy i
      rw [show leakY y e i = leakAt (kindY (y i)) (distY (y i)) (e i) from rfl, passY_iff b.1 b.2 (he i)]
      by_cases n : kindY (y i) ≠ .far
      · rw [imp_iff_right (by exact n), hv i n, table_iff]
        rw [Ne, kindY_far b.1 b.2] at n
        rcases distY_cases (y i) with d | d <;> omega
      · refine iff_of_true (fun c => absurd c n) ?_
        rw [not_not, kindY_far b.1 b.2] at n; omega
    exact ⟨key.trans (and_congr_right fun _ => forall_congr' fun i =>
      ((nonceTest (y i) (e i) (hy i).1 (hy i).2 (he i)).not).trans not_not), key⟩
end ExactSeeds.Filter.Proof
