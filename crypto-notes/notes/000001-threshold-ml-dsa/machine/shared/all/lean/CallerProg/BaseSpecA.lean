import CallerProg.Base
import CallerProg.Kit
/-! Contracts of the procedures on strings and numbers. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem c_words.size : c_words.data.size = 64 := by decide
theorem c_words.bnd : Bnd c_words.data 256 := Bnd.of_all (by decide) (by decide)
theorem bit_and {p q : Prop} [Decidable p] [Decidable q] : bit p &&& bit q = bit (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [bit, hp, hq]
theorem bit_not {p : Prop} [Decidable p] : bit p ^^^ 1 = bit (¬ p) := by by_cases hp : p <;> simp [bit, hp]
theorem c_copy.spec (a b : Vec) (h : a.size = b.size) : c_copy.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact vec_ext (by omega) fun j hj => inv.on (by omega)
theorem c_same.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a 256) (hb : Bnd b 256) : c_same.Does O [] [a, b] fun r _ => r = bit (a = b) := by
  vc_start
  vc
  vc_for d < 256 ∧ (d = 0 ↔ ∀ j, j < i → rd a j = rd b j)
  · simp
  · vc
    refine ⟨by rw [hd]; exact or_lt (k := 8) rfl inv.1 (xor_lt (k := 8) rfl (ha _) (hb _)), ?_⟩
    rw [hd, or_eq_zero, xor_eq_zero, inv.2, forall_lt_succ']
  · vc
    exact bit_congr (inv.2.trans ⟨fun e => vec_ext h fun j hj => e j (h ▸ hj), fun e _ _ => by rw [e]⟩)
theorem c_equal.spec (a b : Vec) (ha : Bnd a 256) (hb : Bnd b 256) : c_equal.Does O [] [a, b] fun r _ => r = bit (a = b) := by
  vc_start
  vc
  vc_split
  · vc; assumption
  · vc; exact (bit_neg fun e => hc (by rw [e])).symm
theorem num_take (a : Vec) {i : Nat} (h : i < a.size) : num (a.toList.take (i + 1)) = num (a.toList.take i) + rd a i * 2 ^ (8 * i) := by
  rw [List.take_add_one, num_append, List.length_take, Nat.min_eq_left (by simp; omega), Nat.pow_mul, Nat.mul_comm,
    show a.toList[i]? = some (rd a i) by simp [rd_of_lt h, h]]
  simp [num]
theorem c_num.spec (a : Vec) (h : a.size ≤ 8) (ha : Bnd a 256) : c_num.Does O [] [a] fun r _ => r = num a.toList ∧ r < 256 ^ a.size := by
  have lt : ∀ i, i ≤ a.size → num (a.toList.take i) < 256 ^ i := fun i hi => by
    have := num_lt (l := a.toList.take i) fun x hx => ha.mem (List.mem_of_mem_take hx)
    rwa [List.length_take, Nat.min_eq_left (by simpa)] at this
  vc_start
  vc
  vc_for x = num (a.toList.take i)
  · rfl
  · have k := lt (i + 1) (by omega)
    have k2 : 256 ^ (i + 1) ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [num_take a hi_i, ← inv] at k
    vc
    rw [num_take a hi_i, ← inv, hx]
  · vc
    have := lt _ (Nat.le_refl _)
    rw [List.take_of_length_le (by simp)] at inv this
    exact ⟨inv, inv ▸ this⟩
theorem c_le.spec (x : Nat) (a : Vec) (h : a.size ≤ 8) : c_le.Does O [x] [a] fun _ out => (out 0).toList = le a.size x ∧ Bnd (out 0) 256 := by
  vc_start
  vc_for Fill a a₀ (fun j => x / 256 ^ j % 256) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) (by rw [Nat.pow_mul])
  · vc
    exact ⟨(inv.is sz_a).toList, (inv.is sz_a).bnd (by decide) fun _ _ => Nat.mod_lt _ (by decide)⟩
theorem c_word.spec (o : Nat) (a : Vec) (h : o + a.size ≤ 64) : c_word.Does O [o] [a] fun _ out => out 0 = slice c_words.data o a.size := by
  vc_start
  vc_for Fill a a₀ (fun j => rd c_words.data (o + j)) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc
    exact vec_ext (by rw [size_slice (by rw [c_words.size]; omega)]; omega) fun j hj => by rw [inv.on (by omega), rd_slice_lt (by omega)]
theorem prefix_iff {a b : Vec} : a.toList <+: b.toList ↔ a.size ≤ b.size ∧ ∀ j, j < a.size → rd b j = rd a j := by
  rw [List.prefix_iff_eq_take, length_toList', take_toList, ← vec_eq]
  refine ⟨fun e => ?_, fun ⟨h, e⟩ => vec_ext (size_slice (by omega)).symm fun j hj => by rw [rd_slice_lt hj, Nat.zero_add, e j hj]⟩
  have s := congrArg Array.size e
  rw [size_slice_eq] at s
  exact ⟨by omega, fun j hj => by rw [e, rd_slice_lt hj, Nat.zero_add]⟩
theorem c_starts.spec (o n : Nat) (a : Vec) (h : o + n ≤ 64) :
    c_starts.Does O [o, n] [a] fun r _ => r = bit ((slice c_words.data o n).toList <+: a.toList) := by
  have s : (slice c_words.data o n).size = n := size_slice (by rw [c_words.size]; omega)
  vc_start
  vc
  vc_split
  · vc
    vc_for r = bit (∀ j, j < i → rd a j = rd c_words.data (o + j))
    · exact (bit_pos (by simp)).symm
    · vc
      rw [hr, inv, bit_and]; exact bit_congr forall_lt_succ'.symm
    · vc
      refine inv.trans (bit_congr ?_)
      rw [prefix_iff, s]
      exact ⟨fun e => ⟨hc, fun j hj => by rw [e j hj, rd_slice_lt hj]⟩, fun e j hj => by rw [e.2 j hj, rd_slice_lt hj]⟩
  · vc
    exact (bit_neg fun e => hc (s ▸ (prefix_iff.1 e).1)).symm
theorem take_succ (a : Vec) {i : Nat} (h : i < a.size) : a.toList.take (i + 1) = a.toList.take i ++ [rd a i] := by
  rw [List.take_add_one, show a.toList[i]? = some (rd a i) by simp [rd_of_lt h, h]]; rfl
theorem take_wr {a : Vec} {i v n : Nat} (h : n ≤ i) : (wr a i v).toList.take n = a.toList.take n := by
  rw [take_toList, take_toList, slice_wr_out (by omega)]
theorem take_wr_succ {a : Vec} {i v : Nat} (h : i < a.size) : (wr a i v).toList.take (i + 1) = a.toList.take i ++ [v] := by
  rw [take_succ _ (by simpa), take_wr (Nat.le_refl _), rd_wr_same h]
/-- A string that is built from the left. -/
theorem take_splice {a b : Vec} {n l : Nat} (h : n + b.size ≤ a.size) (hl : l ≤ b.size) :
    (splice a n b).toList.take (n + l) = a.toList.take n ++ b.toList.take l := by
  rw [toList_splice h, List.append_assoc, List.take_append, List.take_of_length_le (by simp; omega), List.take_append_of_le_length (by simp; omega)]
  simp; congr 1; omega
theorem take_splice_all {a b : Vec} {n l : Nat} (h : n + l ≤ a.size) (hl : b.size = l) :
    (splice a n b).toList.take (n + l) = a.toList.take n ++ b.toList := by
  rw [take_splice (by omega) (by omega), List.take_of_length_le (l := b.toList) (by simp; omega)]
theorem hex_append {l m : Bytes} : hex (l ++ m) = hex l ++ hex m := List.flatMap_append
theorem hex_lt {l : Bytes} (h : ∀ x ∈ l, x < 256) : ∀ x ∈ hex l, x < 256 := fun x hx => by
  obtain ⟨y, hy, k⟩ := List.mem_flatMap.1 hx
  have := h y hy
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at k
  rcases k with rfl | rfl <;> split <;> omega
theorem c_hex.spec (a b : Vec) (h : a.size = 2 * b.size) (hb : Bnd b 256) (hs : a.size < 2 ^ 32) :
    c_hex.Does O [] [a, b] fun _ out => (out 0).toList = hex b.toList ∧ Bnd (out 0) 256 := by
  vc_start
  vc_for a.toList.take (2 * i) = hex (b.toList.take i)
  · rfl
  · vc
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 from rfl, take_wr_succ (by simp; omega), take_wr_succ (by omega), inv, take_succ b hi_i, hex_append, List.append_assoc]
    congr 1
    simp only [hex, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append, hh, hl]
    congr 1
    · split <;> omega
    · congr 1; split <;> omega
  · vc
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp)] at inv
    exact ⟨inv, bnd_of_mem (inv ▸ hex_lt fun _ => hb.mem)⟩
theorem dec_step (x : Nat) : dec x = if x < 10 then [48 + x] else dec (x / 10) ++ [48 + x % 10] := by
  have k : ∀ d < 10, (Nat.digitChar d).toNat = 48 + d := by decide
  unfold dec
  rw [Nat.toDigits_eq_if (by decide)]
  split
  · simp [k x ‹_›]
  · simp [k _ (Nat.mod_lt x (by decide))]
/-- The digits of a number with n digits. -/
theorem dec_eq {n x : Nat} (h : x < 10 ^ (n + 1)) (h' : n = 0 ∨ 10 ^ n ≤ x) : dec x = (List.range (n + 1)).map fun j => 48 + x / 10 ^ (n - j) % 10 := by
  induction n generalizing x with
  | zero => rw [dec_step, if_pos (by omega)]; simp; omega
  | succ n ih =>
    have p : 0 < 10 ^ n := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at h h'
    rw [dec_step, if_neg (by omega), ih (by omega) (by omega), List.range_succ (n := n + 1), List.map_append]
    congr 1
    · refine List.map_congr_left fun j hj => ?_
      rw [show n + 1 - j = n - j + 1 by have := List.mem_range.1 hj; omega, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]
    · simp
theorem c_dec.spec (x : Nat) (a : Vec) (h : 20 ≤ a.size) (hx : x < 2 ^ 64) (ha : Bnd a 256) : c_dec.Does O [x] [a] fun r out =>
    r = (dec x).length ∧ 1 ≤ r ∧ r ≤ 20 ∧ (x < 1000 → r ≤ 3) ∧ (out 0).toList = dec x ++ a.toList.drop r ∧ Bnd (out 0) 256 := by
  vc_start
  vc
  vc_for 1 ≤ n ∧ n ≤ i + 1 ∧ y = x / 10 ^ n ∧ (n = 1 ∨ 10 ^ (n - 1) ≤ x) ∧ (n ≤ i → y = 0)
  · omega
  · vc
    · obtain ⟨h1, h2, h3, -, h5⟩ := inv
      refine ⟨by omega, by omega, by rw [hy, h3, hn, Nat.pow_succ, Nat.div_div_eq_div_mul], .inr ?_, by omega⟩
      rw [hn, Nat.add_sub_cancel]
      exact Nat.le_of_not_lt fun k => hc (h3.trans (Nat.div_eq_of_lt k))
    · omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := inv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have top : x < 10 ^ (m + 1) := by
    by_cases k : m + 1 ≤ 19
    · exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))).1 (h3 ▸ h5 k)
    · rw [show m + 1 = 20 by omega]; omega
  have e := dec_eq top (h4.imp (by omega) id)
  have small : x < 1000 → m + 1 ≤ 3 := fun k => Nat.le_of_not_lt fun k' => by
    have : 10 ^ 3 ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [Nat.add_sub_cancel] at h4; omega
  vc
  vc_for y = x / 10 ^ i ∧ Patch a a₀ (fun j => 48 + x / 10 ^ (m - j) % 10) fun j => m + 1 - i ≤ j ∧ j ≤ m
  · exact ⟨by simp, Patch.start (by omega)⟩
  · vc
    refine ⟨by rw [hy, inv.1, Nat.pow_succ, Nat.div_div_eq_div_mul], inv.2.wr (by omega) ?_ (by omega)⟩
    rw [inv.1, show m - (m + 1 - 1 - i) = i by omega]
  · vc
    refine ⟨by simp [e], h1, h2, small, ?_, inv.2.bnd ha fun _ _ => by omega⟩
    refine toList_of_rd (by simp [e]; omega) fun j hj => ?_
    rw [e, List.getD_eq_getElem?_getD, List.getElem?_append]
    simp only [List.length_map, List.length_range]
    split
    · rw [inv.2.on (by omega)]; simp [*]
    · rw [inv.2.off (by omega), List.getElem?_drop, ← List.getD_eq_getElem?_getD, getD_toList]; congr 1; omega
theorem indices_snoc (l : Bytes) (x : Nat) : indices (l ++ [x]) = if l = [] then dec x else indices l ++ 44 :: dec x := by
  induction l with
  | nil => simp [indices, join, List.intercalate]
  | cons y l ih =>
    cases l with
    | nil => simp [indices, join, List.intercalate, str]
    | cons z l =>
      simp only [indices, join, List.intercalate, List.cons_append, List.map_cons, List.intersperse_cons₂, List.flatten_cons, reduceCtorEq, if_false] at ih ⊢
      rw [ih]; simp
theorem c_list.spec (a b : Vec) (h : 4 * b.size + 20 ≤ a.size) (ha : Bnd a 256) (hb : Bnd b 256) (hs : a.size < 2 ^ 32) : c_list.Does O [] [a, b] fun r out =>
    r = (indices b.toList).length ∧ r ≤ 4 * b.size ∧ (out 0).toList.take r = indices b.toList ∧ Bnd (out 0) 256 := by
  vc_start
  vc
  vc_for n ≤ 4 * i ∧ Bnd a 256 ∧ a.toList.take n = indices (b.toList.take i)
  · exact ⟨by omega, ha, rfl⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have := hb i
    vc_split
    all_goals vc
    · obtain ⟨e1, -, e2, e3, e4, e5⟩ := h_c_dec
      refine ⟨by omega, (i2.wr (by decide)).splice e5, ?_⟩
      rw [hn, take_splice (by rw [size_wr]; omega) (by omega), hn_0, take_wr_succ (by omega), i3, e4, List.take_left' e1.symm, take_succ b hi_i, indices_snoc,
        if_neg fun k => by have := congrArg List.length k; rw [List.length_take, length_toList', List.length_nil] at this; omega]
      simp
    · obtain ⟨e1, -, e2, e3, e4, e5⟩ := h_c_dec
      refine ⟨by omega, i2.splice e5, ?_⟩
      obtain rfl : i = 0 := by omega
      obtain rfl : n_0 = 0 := by omega
      rw [hn, take_splice (by omega) (by omega), e4, List.take_left' e1.symm, take_succ b hi_i, indices_snoc]; simp
  · vc
    rw [List.take_of_length_le (l := b.toList) (by simp)] at inv
    exact ⟨by rw [← inv.2.2]; simp; omega, inv.1, inv.2.2, inv.2.1⟩
end Threshold.CCode
