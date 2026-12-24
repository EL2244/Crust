import Refine.SeedEngine.Proof.CheckBits.Defs
/-! # Sums of factors over the set bits of each lane -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof
open Refine.SeedEngine.Proof.Gaps (read_array get_array)
abbrev Tables := Array (Array k.K 64#usize) 11#usize

/-- Lane l of the sum of the planes of table t at the set bits of s. -/
def sub (planes : Array k.K 64#usize) (t s l : ℕ) : K := ∑ j ∈ range 6, ((s.testBit j).toNat : K) * B planes.val[6 * t + j]! l
/-- The first n entries of table t hold these sums. -/
def Good (planes : Array k.K 64#usize) (T : Tables) (t n : ℕ) : Prop := ∀ s < n, ∀ l, B (T.val[t]!).val[s]! l = sub planes t s l

theorem sub_zero (planes : Array k.K 64#usize) (t l : ℕ) : sub planes t 0 l = 0 := by simp [sub]
theorem sub_top (planes : Array k.K 64#usize) (t l : ℕ) {j i : ℕ} (hj : j < 6) (hi : i < 2 ^ j) :
    sub planes t (2 ^ j + i) l = sub planes t i l + B planes.val[6 * t + j]! l := by
  have e : ∀ a ∈ range 6, (((2 ^ j + i).testBit a).toNat : K) * B planes.val[6 * t + a]! l =
      ((i.testBit a).toNat : K) * B planes.val[6 * t + a]! l + if a = j then B planes.val[6 * t + j]! l else 0 := by
    intro a _
    have := Nat.testBit_two_pow_mul_add 1 hi a
    rw [mul_one] at this
    rw [this]
    rcases lt_trichotomy a j with h | rfl | h
    · rw [if_pos h, if_neg h.ne, add_zero]
    · rw [if_neg (lt_irrefl _), if_pos rfl, Nat.testBit_lt_two_pow hi]; simp
    · rw [if_neg (by omega), if_neg h.ne', Nat.testBit_lt_two_pow (hi.trans (Nat.pow_lt_pow_right (by norm_num) h)),
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))]
      simp
  rw [sub, sum_congr rfl e, sum_add_distrib, sum_ite_eq', if_pos (by simpa using hj), sub]
theorem span_val : check.bits.SPAN.val = 6 := by simp [check.bits.SPAN]
theorem one_shl (W : Words64) (j : Usize) (hj : j.val < 8) : 1#usize <<< j ⦃ r => r.val = 2 ^ j.val ⦄ := by
  have W' : System.Platform.numBits = 64 := W
  step as ⟨r, hr⟩
  have : 2 ^ j.val < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) hj
  rw [hr, Nat.shiftLeft_eq, one_mul]
  refine Nat.mod_eq_of_lt ?_
  simp only [Usize.size, Usize.numBits, UScalarTy.numBits, W']
  omega

theorem fill_spec (W : Words64) (planes : Array k.K 64#usize) (T : Tables) (t j n : Usize) (ht : t.val < 11) (hj : j.val < 6)
    (hp : 6 * t.val + j.val < 64) (hn : n.val = 2 ^ j.val) (h : Good planes T t.val (2 ^ j.val)) :
    check.bits.Sums.add_loop0_loop0_loop0 ⟨0#usize, n⟩ T planes t j ⦃ r => Good planes r t.val (2 ^ (j.val + 1)) ∧
      ∀ a, a ≠ t.val → r.val[a]! = T.val[a]! ⦄ := by
  have h32 : 2 ^ j.val ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold check.bits.Sums.add_loop0_loop0_loop0
  refine index_loop _ (fun i r => Good planes r t.val (2 ^ j.val + i) ∧ ∀ a, a ≠ t.val → r.val[a]! = T.val[a]!) _ _ _ _ (by simp)
    ⟨h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨I1, I2⟩
    have := span_val
    simp only [check.bits.Sums.add_loop0_loop0_loop0.body, e, bind_tc_ok]
    step with read_array as ⟨a, ha⟩
    step with read_array as ⟨k1, h1⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with read_array as ⟨k2, h2⟩
    step with plus_B as ⟨k3, h3⟩
    step with one_shl W as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨a1, back, ha1, hb⟩
    step as ⟨a2, ha2⟩
    have ea : a1 = x.val[t.val]! := by rw [ha1]; simp_lists
    refine ⟨_, rfl, fun s hs l => ?_, fun c hc => ?_⟩
    · rw [hb, get_array _ _ (by scalar_tac), if_pos rfl, ha2, get_array _ _ (by scalar_tac)]
      split
      · rename_i c
        rw [h3, h1, ha, I1 _ (by omega), h2, c, hi4, hi3, sub_top _ _ _ hj (by omega), hi2, hi1, this]
      · rw [ea, I1 _ (by omega)]
    · rw [hb, get_array _ _ (by scalar_tac), if_neg hc, I2 c hc]
  · rintro it it' x e ⟨I1, I2⟩
    simp only [check.bits.Sums.add_loop0_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [pow_succ, mul_two, ← hn, show n.val + n.val = 2 ^ j.val + n.val by omega], I2⟩

theorem table_spec (W : Words64) (planes : Array k.K 64#usize) (T : Tables) (t n : Usize) (ht : t.val < 11) (hn : n.val ≤ 6)
    (hp : 6 * t.val + n.val ≤ 64) (h : Good planes T t.val 1) :
    check.bits.Sums.add_loop0_loop0 ⟨0#usize, n⟩ T planes t ⦃ r => Good planes r t.val (2 ^ n.val) ∧
      ∀ a, a ≠ t.val → r.val[a]! = T.val[a]! ⦄ := by
  unfold check.bits.Sums.add_loop0_loop0
  refine index_loop _ (fun j r => Good planes r t.val (2 ^ j) ∧ ∀ a, a ≠ t.val → r.val[a]! = T.val[a]!) _ _ _ _ (by simp)
    ⟨h, fun _ _ => rfl⟩ ?_ ?_
  · rintro j it it' x hj e ⟨I1, I2⟩
    simp only [check.bits.Sums.add_loop0_loop0.body, e, bind_tc_ok]
    step with one_shl W as ⟨i, hi⟩
    refine spec_bind (fill_spec W planes x t j i ht (by omega) (by omega) hi I1) fun r hr => ?_
    exact (spec_ok _).2 ⟨_, rfl, hr.1, fun a ha => (hr.2 a ha).trans (I2 a ha)⟩
  · rintro it it' x e I
    simp only [check.bits.Sums.add_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem Good.of_eq {planes : Array k.K 64#usize} {T T' : Tables} {t n : ℕ} (h : Good planes T t n) (e : T'.val[t]! = T.val[t]!) :
    Good planes T' t n := fun s hs l => by rw [e]; exact h s hs l
theorem tables_spec (W : Words64) (planes : Array k.K 64#usize) (T : Tables) (count used : Usize) (hc : count.val ≤ 64)
    (hu : used.val = (count.val + 5) / 6) (h : ∀ a < 11, Good planes T a 1) :
    check.bits.Sums.add_loop0 ⟨0#usize, used⟩ T planes count ⦃ r => (∀ a < 11, Good planes r a 1) ∧
      ∀ a < used.val, Good planes r a (2 ^ min 6 (count.val - 6 * a)) ⦄ := by
  unfold check.bits.Sums.add_loop0
  refine index_loop _ (fun t r => (∀ a < 11, Good planes r a 1) ∧ ∀ a < t, Good planes r a (2 ^ min 6 (count.val - 6 * a))) _ _ _ _
    (by simp) ⟨h, by simp⟩ ?_ ?_
  · rintro t it it' x ht e ⟨I1, I2⟩
    have := span_val
    simp only [check.bits.Sums.add_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine spec_bind (Pₘ := fun n : Usize => n.val = min 6 (count.val - 6 * t.val)) ?_ fun n hn => ?_
    · split
      · step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        scalar_tac
      · exact (spec_ok _).2 (by scalar_tac)
    refine spec_bind (table_spec W planes x t n (by omega) (by omega) (by omega) (I1 _ (by omega))) fun r hr => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun a ha => ?_, fun a ha => ?_⟩
    · by_cases c : a = t.val
      · subst c; exact fun s hs => hr.1 s (hs.trans_le Nat.one_le_two_pow)
      · exact (I1 a ha).of_eq (hr.2 a c)
    · by_cases c : a = t.val
      · subst c; exact hn ▸ hr.1
      · exact (I2 a (by omega)).of_eq (hr.2 a c)
  · rintro it it' x e I
    simp only [check.bits.Sums.add_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩

theorem pick_spec (W : Words64) (planes : Array k.K 64#usize) (T : Tables) (count : ℕ) (used : Usize) (hc : count ≤ 64)
    (hu : used.val = (count + 5) / 6) (h : ∀ a < used.val, Good planes T a (2 ^ min 6 (count - 6 * a))) (sum : k.K) (pick : U64)
    (hz : ∀ j, count ≤ j → pick.val.testBit j = false) :
    check.bits.Sums.add_loop1_loop0 ⟨0#usize, used⟩ T sum pick ⦃ r => ∀ l,
      B r l = B sum l + ∑ j ∈ range count, ((pick.val.testBit j).toNat : K) * B planes.val[j]! l ⦄ := by
  have W' : System.Platform.numBits = 64 := W
  unfold check.bits.Sums.add_loop1_loop0
  refine index_loop _ (fun t (r : k.K × U64) => r.2.val = pick.val >>> (6 * t) ∧ ∀ l,
      B r.1 l = B sum l + ∑ j ∈ range (6 * t), ((pick.val.testBit j).toNat : K) * B planes.val[j]! l) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro t it it' ⟨y, p⟩ ht e ⟨I1, I2⟩
    dsimp only at I1 I2
    have := span_val
    simp only [check.bits.Sums.add_loop1_loop0.body, e, bind_tc_ok, lift]
    step with one_shl W as ⟨i1, hi1⟩
    have hi1 : i1.val = 64 := by rw [hi1, this]; rfl
    step as ⟨i2, hi2⟩
    have hi2 : i2.val = p.val % 2 ^ 6 := by
      rw [hi2, hi1, UScalar.cast_val_eq, UScalarTy.numBits, W', Nat.mod_eq_of_lt (show p.val < 2 ^ 64 from p.hBounds)]; rfl
    have hb : ∀ j < 6, i2.val.testBit j = pick.val.testBit (6 * t.val + j) := fun j hj => by
      rw [hi2, Nat.testBit_mod_two_pow, I1, Nat.testBit_shiftRight]; simp [hj]
    have hl : i2.val < 2 ^ min 6 (count - 6 * t.val) := by
      refine Nat.lt_pow_two_of_testBit _ fun j hj => ?_
      by_cases c : j < 6
      · rw [hb j c, hz _ (by omega)]
      · rw [hi2, Nat.testBit_mod_two_pow]; simp [c]
    step with read_array as ⟨a, ha⟩
    step with read_array as ⟨k1, h1⟩
    step with plus_B as ⟨s1, hs⟩
    step as ⟨p2, hp⟩
    refine ⟨_, rfl, ?_, fun l => ?_⟩
    · dsimp only
      rw [hp, this, I1, ← Nat.shiftRight_add]; rfl
    · dsimp only
      rw [hs, I2, h1, ha, h _ ht _ hl, show 6 * (t.val + 1) = 6 * t.val + 6 by omega, sum_range_add, add_assoc, sub]
      exact congrArg _ (congrArg _ (sum_congr rfl fun j hj => by rw [hb j (by simpa using hj)]))
  · rintro it it' ⟨y, p⟩ e ⟨I1, I2⟩
    dsimp only at I1 I2
    simp only [check.bits.Sums.add_loop1_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun l => ?_⟩
    rw [I2, ← sum_subset (range_subset_range.2 (show count ≤ 6 * used.val by omega))]
    intro j _ hj
    rw [hz j (by simpa using hj)]; simp

theorem keep_B (start : Bool) {l : ℕ} (hl : l < 256) :
    B (Array.repeat 4#usize (if start then 0#u64 else core.num.U64.MAX)) l = if start then 0 else 1 := by
  have e : ∀ v : U64, (Array.repeat 4#usize v).val[l / 64]! = v := fun v => by
    rw [Array.repeat_val, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]
  rw [B_eq, kb, e]
  cases start
  · have : core.num.U64.MAX.val = 2 ^ 64 - 1 := by simp [core.num.U64.MAX, U64.rMax]
    simp only [Bool.false_eq_true, if_false, this, Nat.testBit_two_pow_sub_one]
    simp [Nat.mod_lt]
  · simp

theorem allRows_spec (W : Words64) (planes picks : Array k.K 64#usize) (T : Tables) (count : ℕ) (used : Usize) (hc : count ≤ 64)
    (hu : used.val = (count + 5) / 6) (h : ∀ a < used.val, Good planes T a (2 ^ min 6 (count - 6 * a))) (s : check.bits.Sums)
    (keep : U64) (start : Bool) (hk : keep = if start then 0#u64 else core.num.U64.MAX)
    (hz : ∀ w < 4, ∀ r < 64, ∀ j, count ≤ j → kb picks.val[r]! w j = false) :
    check.bits.Sums.add_loop1 ⟨0#usize, 256#usize⟩ s T picks keep used ⦃ x => ∀ w < 4, ∀ r < 64, ∀ l < 256,
      B (x.rows.val[w]!).val[r]! l = (if start then 0 else B (s.rows.val[w]!).val[r]! l) +
        ∑ j ∈ range count, ((kb picks.val[r]! w j).toNat : K) * B planes.val[j]! l ⦄ := by
  unfold check.bits.Sums.add_loop1
  refine index_loop _ (fun n (x : check.bits.Sums) => ∀ w < 4, ∀ r < 64, if 4 * r + w < n then ∀ l < 256,
      B (x.rows.val[w]!).val[r]! l = (if start then 0 else B (s.rows.val[w]!).val[r]! l) +
        ∑ j ∈ range count, ((kb picks.val[r]! w j).toNat : K) * B planes.val[j]! l
      else (x.rows.val[w]!).val[r]! = (s.rows.val[w]!).val[r]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro n it it' x hn e I
    have hn : n.val < 256 := hn
    simp only [check.bits.Sums.add_loop1.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step with read_array as ⟨a, ha⟩
    step with read_array as ⟨k2, h2⟩
    step with and_B as ⟨sum, hs⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step with read_array as ⟨k3, h3⟩
    step with read_array as ⟨p, hp⟩
    have hb : ∀ j, p.val.testBit j = kb picks.val[n.val / 4]! (n.val % 4) j := fun j => by rw [hp, h3, hi2, hi3]; rfl
    refine spec_bind (pick_spec W planes T count used hc hu h sum p fun j hj => by rw [hb, hz _ (by omega) _ (by omega) _ hj]) fun y hy => ?_
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨a2, back, ha2, hback⟩
    step as ⟨a3, ha3⟩
    have ea : a2 = x.rows.val[i4.val]! := by rw [ha2]; simp_lists
    refine ⟨_, rfl, fun w hw r hr => ?_⟩
    dsimp only
    have I' := I w hw r hr
    rw [hback, get_array _ _ (by scalar_tac)]
    by_cases c : w = i4.val ∧ r = i5.val
    · rw [if_neg (by omega)] at I'
      rw [if_pos (by omega), if_pos c.1, ha3, get_array _ _ (by scalar_tac), if_pos c.2]
      intro l hl
      rw [hy, hs, h2, ha, hk, keep_B start hl, hi, hi1, show n.val % 4 = w by omega, show n.val / 4 = r by omega, I']
      simp only [hb, show n.val % 4 = w by omega, show n.val / 4 = r by omega]
      cases start <;> simp
    · have e' : (if w = i4.val then a3 else x.rows.val[w]!).val[r]! = (x.rows.val[w]!).val[r]! := by
        split
        · rename_i c'
          rw [ha3, get_array _ _ (by scalar_tac), if_neg (fun q => c ⟨c', q⟩), ea, c']
        · rfl
      rw [e']
      by_cases d : 4 * r + w < n.val
      · rw [if_pos d] at I'; rwa [if_pos (by omega)]
      · rw [if_neg d] at I'; rwa [if_neg (by omega)]
  · intro it it' x e I
    simp only [check.bits.Sums.add_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun w hw r hr => ?_⟩
    have := I w hw r hr
    rwa [if_pos (show 4 * r + w < (256#usize : Usize).val from show _ < 256 by omega)] at this

theorem add_spec (W : Words64) (M : Usize) (hM : Degree M.val) (s : check.bits.Sums) (tables : Array (Array k.K 64#usize) 11#usize)
    (picks planes list : Array k.K 64#usize) (keep : U64) (start : Bool) (hk : keep = if start then 0#u64 else core.num.U64.MAX)
    (ht : Tabled tables) (hp : Turned picks list) (hz : ∀ j, 8 * M.val ≤ j → j < 64 → list.val[j]! = k.K.ZERO) :
    check.bits.Sums.add M s tables picks planes keep ⦃ r t => Tabled t ∧ ∀ l < 256, rowSum r.rows l =
      (if start then 0 else rowSum s.rows l) + ∑ j ∈ range (8 * M.val), B planes.val[j]! l * elK list.val[j]! ⦄ := by
  have h8 : M.val ≤ 8 := by rcases hM with h | h | h <;> omega
  have := span_val
  unfold check.bits.Sums.add
  step as ⟨count, hc⟩
  step as ⟨i, hi⟩
  step as ⟨used, hu⟩
  have hu : used.val = (count.val + 5) / 6 := by rw [hu, this]; omega
  refine spec_bind (tables_spec W planes tables count used (by omega) hu fun a ha z hz l => ?_) fun T hT => ?_
  · rw [show z = 0 by omega, ht a ha, B_zero, sub_zero]
  refine spec_bind (allRows_spec W planes picks T count.val used (by omega) hu hT.2 s keep start hk fun w hw r hr j hj => ?_) fun x hx => ?_
  · by_cases c : j < 64
    · rw [hp w hw r hr j c, hz j (by omega) c, kb_zero]
    · exact Nat.testBit_lt_two_pow ((UScalar.hBounds _).trans_le (Nat.pow_le_pow_right (by norm_num) (show 64 ≤ j by omega)))
  refine (spec_ok _).2 ⟨fun a ha => eq_zero ?_, fun l hl => ?_⟩
  · rw [elK_B]
    exact sum_eq_zero fun l _ => by rw [hT.1 a ha 0 (by norm_num), sub_zero, zero_mul]
  · have e : ∀ b ∈ range 256, B (x.rows.val[b / 64]!).val[b % 64]! l * gen ^ b =
        (if start then 0 else B (s.rows.val[b / 64]!).val[b % 64]! l * gen ^ b) +
          ∑ j ∈ range (8 * M.val), B planes.val[j]! l * (B list.val[j]! b * gen ^ b) := by
      intro b hb
      have hb : b < 256 := by simpa using hb
      rw [hx _ (by omega) _ (by omega) l hl, add_mul, sum_mul, hc]
      congr 1
      · cases start <;> simp
      · refine sum_congr rfl fun j hj => ?_
        have hj : j < 8 * M.val := by simpa using hj
        rw [hp _ (by omega) _ (by omega) j (by omega), ← B_eq]; ring
    rw [rowSum, sum_congr rfl e, sum_add_distrib, sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · cases start <;> simp [rowSum]
    · exact sum_congr rfl fun j _ => by rw [elK_B, mul_sum]

end Refine.SeedEngine.Batch.Proof.Bits
