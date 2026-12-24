import Refine.Nunatak.Proof.Dealer.Defs
import Refine.Nunatak.Proof.Bits
/-! # Bits of bytes -/
noncomputable section
namespace Refine.Nunatak.Engine
open Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot)

variable {x y : Bytes} {a n : ℕ}
theorem bit_eq (v i : ℕ) : bit v i = if v.testBit i then 1 else 0 := by
  unfold bit
  rw [← ZMod.natCast_mod, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ i) with h | h <;> simp [h]
theorem bit_val (v i : ℕ) : (bit v i).val = v / 2 ^ i % 2 := ZMod.val_natCast _ _
theorem testBit_of_bit {v w i j : ℕ} (h : bit v i = bit w j) : v.testBit i = w.testBit j := by
  rw [bit_eq, bit_eq] at h
  revert h; cases v.testBit i <;> cases w.testBit j <;> simp
theorem bitIn_drop (b : ℕ) : bitIn (x.drop b) n = bitIn x (8 * b + n) := by
  unfold bitIn
  rw [show (8 * b + n) / 8 = b + n / 8 by omega, show (8 * b + n) % 8 = n % 8 by omega]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem bitIn_append_left (h : n < 8 * x.length) : bitIn (x ++ y) n = bitIn x n := by
  unfold bitIn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show n / 8 < x.length by omega)]
theorem bitIn_append_right (h : x.length = a) : bitIn (x ++ y) (8 * a + n) = bitIn y n := by
  rw [← bitIn_drop, List.drop_left' h]
theorem bitIn_take (h : n < 8 * a) : bitIn (x.take a) n = bitIn x n := by
  unfold bitIn
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show n / 8 < a by omega)]
theorem bitIn_ext (h : x.length = y.length) (e : ∀ n < 8 * x.length, bitIn x n = bitIn y n) : x = y := by
  refine List.ext_getElem h fun j hx hy => Fin.ext (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < 8
  · have := testBit_of_bit (e (8 * j + i) (by omega))
    rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega] at this
    simpa [List.getD_eq_getElem?_getD, hx, hy] using this
  · have p : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 ≤ i by omega)
    rw [Nat.testBit_lt_two_pow (x[j].isLt.trans_le p), Nat.testBit_lt_two_pow (y[j].isLt.trans_le p)]
theorem xorWith_length' (h : x.length = y.length) : (xorWith x y).length = x.length := by simp [xorWith, h]
theorem bitIn_xor (h : x.length = y.length) (n : ℕ) : bitIn (xorWith x y) n = bitIn x n + bitIn y n := by
  unfold bitIn
  by_cases l : n / 8 < x.length
  · have l' : n / 8 < y.length := h ▸ l
    have lt : x[n / 8].val ^^^ y[n / 8].val < 256 := Nat.xor_lt_two_pow (n := 8) x[n / 8].isLt y[n / 8].isLt
    simp only [xorWith, List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem l,
      List.getElem?_eq_getElem l', Option.getD_some, Fin.ofNat, Nat.mod_eq_of_lt lt, bit_eq, Nat.testBit_xor]
    cases x[n / 8].val.testBit (n % 8) <;> cases y[n / 8].val.testBit (n % 8) <;> simp
    decide
  · have l' : ¬ n / 8 < y.length := h ▸ l
    have l'' : ¬ n / 8 < (xorWith x y).length := xorWith_length' h ▸ l
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt l), List.getElem?_eq_none (Nat.le_of_not_lt l'),
      List.getElem?_eq_none (Nat.le_of_not_lt l''), bit]
theorem testBit_number (x : Bytes) (n : ℕ) : (number x).testBit n = (x.getD (n / 8) 0).val.testBit (n % 8) := by
  induction x generalizing n with
  | nil => simp [number]
  | cons b x ih =>
    rw [number_cons, add_comm]
    refine (Nat.testBit_two_pow_mul_add (i := 8) (number x) b.isLt n).trans ?_
    split
    · rename_i h; rw [show n / 8 = 0 by omega, show n % 8 = n by omega]; rfl
    · rename_i h; rw [ih, show n / 8 = (n - 8) / 8 + 1 by omega, show n % 8 = (n - 8) % 8 by omega]; rfl
theorem bit_number (x : Bytes) (n : ℕ) : bit (number x) n = bitIn x n := by rw [bitIn, bit_eq, bit_eq, testBit_number]
theorem fieldAt_bits (x : Bytes) (a : ℕ) : fieldAt x a =
    ∑ i ∈ Finset.range 256, algebraMap (ZMod 2) GF (bitIn x (8 * a + i)) * AdjoinRoot.root modulus ^ i := by
  unfold fieldAt gfOf
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← bitIn_drop, ← bitIn_take (a := 32) (by simpa using hi), ← bit_number, bit_eq]
  split <;> simp
theorem fieldAt_xor (h : x.length = y.length) (a : ℕ) : fieldAt (xorWith x y) a = fieldAt x a + fieldAt y a := by
  simp only [fieldAt_bits, bitIn_xor h, map_add, add_mul, Finset.sum_add_distrib]

/-- The bytes from place a of x and from place b of y agree on len bytes. -/
def Agree (x y : Bytes) (a b len : ℕ) : Prop := ∀ n < 8 * len, bitIn x (8 * a + n) = bitIn y (8 * b + n)
variable {b len : ℕ}
theorem Agree.sub (h : Agree x y a b len) (d l : ℕ) (e : d + l ≤ len) : Agree x y (a + d) (b + d) l := fun n hn => by
  have := h (8 * d + n) (by omega)
  rwa [show 8 * (a + d) + n = 8 * a + (8 * d + n) by omega, show 8 * (b + d) + n = 8 * b + (8 * d + n) by omega]
theorem Agree.append {l l' : ℕ} (h : Agree x y a b l) (h' : Agree x y (a + l) (b + l) l') : Agree x y a b (l + l') :=
  fun n hn => by
    by_cases e : n < 8 * l
    · exact h n e
    · have := h' (n - 8 * l) (by omega)
      rwa [show 8 * (a + l) + (n - 8 * l) = 8 * a + n by omega, show 8 * (b + l) + (n - 8 * l) = 8 * b + n by omega] at this
theorem Agree.blocks {w m : ℕ} (h : ∀ j < m, Agree x y (a + w * j) (b + w * j) w) : Agree x y a b (w * m) := by
  induction m with
  | zero => intro n hn; omega
  | succ m ih => exact (ih fun j hj => h j (by omega)).append (h m (by omega))
theorem Agree.sub0 (h : Agree x y 0 0 len) (d l : ℕ) (e : d + l ≤ len) : Agree x y d d l := by
  simpa only [zero_add] using h.sub d l e
theorem Agree.append0 {l l' : ℕ} (h : Agree x y 0 0 l) (h' : Agree x y l l l') : Agree x y 0 0 (l + l') :=
  h.append (by simpa only [zero_add] using h')
theorem Agree.bits (h : Agree x y a b len) (e : n ≤ 8 * len) : bitsFrom n x a = bitsFrom n y b :=
  funext fun i => h i (by omega)
theorem Agree.field (h : Agree x y a b 32) : fieldAt x a = fieldAt y b := by
  simp only [fieldAt_bits]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (by simpa using hi)]
theorem Agree.of_bits (h : bitsFrom (8 * len) x a = bitsFrom (8 * len) y b) : Agree x y a b len :=
  fun n hn => congrFun h ⟨n, hn⟩
theorem number_take_lt (x : Bytes) : number (x.take 32) < 2 ^ 256 :=
  (number_lt _).trans_le ((Nat.pow_le_pow_right (by norm_num) (List.length_take_le 32 x)).trans (by norm_num))
theorem Agree.of_field (h : fieldAt x a = fieldAt y b) : Agree x y a b 32 := fun n hn => by
  have e := gfOf_inj (number_take_lt _) (number_take_lt _) h
  rw [← bitIn_drop, ← bitIn_drop, ← bitIn_take hn, ← bitIn_take (x := y.drop b) hn, ← bit_number, ← bit_number, e]
theorem Agree.left (h : a + len ≤ x.length) : Agree (x ++ y) x a a len := fun n hn => bitIn_append_left (by omega)
theorem Agree.right (h : x.length = a) (len : ℕ) : Agree (x ++ y) y a 0 len := fun n _ => by
  rw [bitIn_append_right h]; simp
theorem Agree.words (h : Agree x y a b 27) : wordsAt x a = wordsAt y b :=
  funext fun r => (h.sub (3 * r.val) 3 (by omega)).bits le_rfl
theorem Agree.of_words (h : wordsAt x a = wordsAt y b) : Agree x y a b 27 :=
  Agree.blocks (w := 3) (m := 9) fun j hj => Agree.of_bits (len := 3) (congrFun h ⟨j, hj⟩)
theorem Agree.tags (h : Agree x y a b (6912 + 86 * n)) : tagsOf n x a = tagsOf n y b := by
  refine Prod.ext (funext fun k => (h.sub (27 * k.val) 27 (by omega)).words) (funext fun t => ?_)
  dsimp only [tagsOf]
  split
  · have e := h.sub (6912 + 86 * t.val) 86 (by omega)
    rw [← add_assoc, ← add_assoc] at e
    exact Prod.ext (e.sub 32 27 (by omega)).words (Prod.ext (e.sub 59 27 (by omega)).words (e.sub 0 32 (by omega)).field)
  · rfl
theorem Agree.of_tags (hn : n ≤ 64) (h : tagsOf n x a = tagsOf n y b) : Agree x y a b (6912 + 86 * n) := by
  refine Agree.append (Agree.blocks (w := 27) (m := 256) fun j hj => .of_words (congrFun (congrArg Prod.fst h) ⟨j, hj⟩))
    (Agree.blocks fun t ht => ?_)
  have e := congrFun (congrArg Prod.snd h) ⟨t, by show t < 64; omega⟩
  simp only [tagsOf, if_pos ht] at e
  exact ((Agree.of_field (congrArg (·.2.2) e)).append (.of_words (congrArg (·.1) e))).append (l' := 27)
    (.of_words (congrArg (·.2.1) e))
theorem tailOf_eq (n : ℕ) (x : Bytes) (a : ℕ) : tailOf n x a =
    ((fieldAt x a, fieldAt x (a + 32)), (fun k => fieldAt x (a + 64 + 32 * k.val)), tagsOf n x (a + 224)) := rfl
theorem Agree.tail (h : Agree x y a b (7136 + 86 * n)) : tailOf n x a = tailOf n y b := by
  rw [tailOf_eq, tailOf_eq, (show Agree x y a b 32 from h.sub 0 32 (by omega)).field, (h.sub 32 32 (by omega)).field,
    (h.sub 224 _ (by omega)).tags]
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  have := (h.sub (64 + 32 * k.val) 32 (by omega)).field
  rwa [← add_assoc, ← add_assoc] at this
theorem Agree.of_tail (hn : n ≤ 64) (h : tailOf n x a = tailOf n y b) : Agree x y a b (7136 + 86 * n) := by
  have h₁ : fieldAt x a = fieldAt y b := congrArg (·.1.1) h
  have h₂ : fieldAt x (a + 32) = fieldAt y (b + 32) := congrArg (·.1.2) h
  have h₃ : (fun k : Fin 5 => fieldAt x (a + 64 + 32 * k.val)) = fun k : Fin 5 => fieldAt y (b + 64 + 32 * k.val) :=
    congrArg (·.2.1) h
  have h₄ : tagsOf n x (a + 224) = tagsOf n y (b + 224) := congrArg (·.2.2) h
  have e := (((Agree.of_field h₁).append (.of_field h₂)).append
    (Agree.blocks (w := 32) (m := 5) fun j hj => .of_field (congrFun h₃ ⟨j, hj⟩))).append (.of_tags hn h₄)
  rwa [show 32 + 32 + 32 * 5 + (6912 + 86 * n) = 7136 + 86 * n by omega] at e

theorem bitIn_bitBytes {m : ℕ} (v : Fin (8 * m) → ZMod 2) (i : Fin (8 * m)) : bitIn (bitBytes v) i.val = v i := by
  have l : i.val / 8 < m := by omega
  let f : ℕ → ℕ := fun t => if h : t < 8 then (v ⟨8 * (i.val / 8) + t, by omega⟩).val else 0
  have hf : ∀ t, f t < 2 := fun t => by dsimp only [f]; split; exacts [ZMod.val_lt _, by norm_num]
  have s := sum_bits f hf 8
  have e : ∑ t : Fin 8, (v ⟨8 * (i.val / 8) + t.val, by omega⟩).val * 2 ^ t.val = ∑ t ∈ Finset.range 8, f t * 2 ^ t := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => f t * 2 ^ t)]
    exact Finset.sum_congr rfl fun t _ => by simp [f]
  have g : ((bitBytes v).getD (i.val / 8) 0).val = ∑ t ∈ Finset.range 8, f t * 2 ^ t := by
    simp only [bitBytes, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos l, Option.getD_some, Fin.ofNat, e]
    exact Nat.mod_eq_of_lt s.1
  rw [bitIn, g, bit_eq, s.2 _ (Nat.mod_lt _ (by norm_num))]
  simp only [f, dif_pos (Nat.mod_lt i.val (show 0 < 8 by norm_num)), Nat.div_add_mod, Fin.eta]
  generalize v i = c
  revert c; decide
theorem bitBytes_length {m : ℕ} (v : Fin (8 * m) → ZMod 2) : (bitBytes v).length = m := by simp [bitBytes]
theorem bits_bitBytes {m : ℕ} (v : Fin (8 * m) → ZMod 2) : bitsFrom (8 * m) (bitBytes v) 0 = v :=
  funext fun i => by simpa [bitsFrom] using bitIn_bitBytes v i
theorem bitBytes_bits {m : ℕ} (h : x.length = m) : bitBytes (bitsFrom (8 * m) x 0) = x :=
  bitIn_ext (by rw [bitBytes_length, h]) fun n hn => by
    rw [bitBytes_length] at hn
    simpa [bitsFrom] using bitIn_bitBytes (bitsFrom (8 * m) x 0) ⟨n, hn⟩

/-! ## The widths of the check -/

open Check in
theorem least_spec (e m : ℕ) : 1 ≤ least e m ∧ m ≤ least e m ^ (e + 1) :=
  Nat.sInf_mem (s := {L | 1 ≤ L ∧ m ≤ L ^ (e + 1)})
    ⟨m + 1, by omega, (Nat.le_succ m).trans (Nat.le_self_pow (by omega) _)⟩
open Check in
theorem least_le {e m L : ℕ} (h : 1 ≤ L) (h' : m ≤ L ^ (e + 1)) : least e m ≤ L := Nat.sInf_le ⟨h, h'⟩
open Check in
theorem least_next (e m : ℕ) : least e ((m + least (e + 1) m - 1) / least (e + 1) m) ≤ least (e + 1) m := by
  obtain ⟨a, b⟩ := least_spec (e + 1) m
  refine least_le a (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul a).2 ?_))
  rw [pow_succ] at b
  rw [Nat.succ_mul]; omega
open Check in
theorem width_le {ns : ℕ} (h : ns ≤ 2 ^ 20) : width ns 1 ≤ 32 ∧ width ns 2 ≤ 32 ∧ width ns 3 ≤ 32 ∧ width ns 4 ≤ 32 := by
  have a : width ns 1 ≤ 32 := least_le (by norm_num) (max_le (h.trans (by norm_num)) (by norm_num))
  have b : width ns 2 ≤ width ns 1 := least_next 2 (before ns 1)
  have c : width ns 3 ≤ width ns 2 := least_next 1 (before ns 2)
  have d : width ns 4 ≤ width ns 3 := least_next 0 (before ns 3)
  omega
open Check in
theorem count_le {ns : ℕ} (h : ns ≤ 2 ^ 20) {k : ℕ} (hk : k < 5) : Check.count ns k ≤ 64 := by
  obtain ⟨a, b, c, d⟩ := width_le h
  interval_cases k <;> simp only [Check.count] <;> norm_num <;> omega
theorem offset_eq (ns k : ℕ) : Check.offset ns k = ∑ i ∈ Finset.range k, Check.count ns i := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Check.offset, ih, Finset.sum_range_succ]

end Refine.Nunatak.Engine
