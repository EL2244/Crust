import Refine.AllLive.Proof.Wipe
import Refine.Mldsa.Proof.EncodeBase
import Fips204.Proof.Pack
/-! # The reader of incoming bytes, packed vectors and accept bits -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar all_live
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix rq ri si vq centre1 norm1 read_spec set_get slice_set_get)
open Refine.Gauss (flat)
open AllLive (Row)
open Fips204.Pack (joined joined_add joined_congr eq_bitPack pow256)

/-! ## Strings and their parts -/
theorem bs_part (b : Bytes) (a n : ℕ) (h : a + n ≤ b.length) : bs (part b a n) = (b.drop a).take n := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < n := by simpa using h1
  simp only [List.getElem_ofFn, part_apply, List.getElem_take, List.getElem_drop]
  rw [List.getD_eq_getElem _ _ (by omega)]
theorem each_length {n m : ℕ} (f : Fin n → Rime.B m) : (each f).length = m * n := by
  rw [each, Fips204.length_flatMap_const _ _ m (by simp)]; simp
theorem part_each {n m : ℕ} (f : Fin n → Rime.B m) (rest : Bytes) (j : Fin n) : part (each f ++ rest) (m * j.val) m = f j := by
  have e := Fips204.part_flatMap (List.finRange n) (fun j => bs (f j)) m (by simp) rest j.val (by simp)
  rw [show (List.finRange n)[j.val]'(by simp) = j by simp] at e
  have t : part (each f ++ rest) (m * j.val) m = fix m (((each f ++ rest).drop (m * j.val)).take m) := by
    funext i; simp [part, fix, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [t]
  exact (congrArg (fix m) e).trans (fix_ofFn _)
theorem flatMap_parts (b : Bytes) (m : ℕ) : ∀ n, (List.range n).flatMap (fun j => (b.drop (m * j)).take m) = b.take (m * n)
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.flatMap_append, flatMap_parts b m n, mul_add, mul_one, List.take_add]; simp
theorem each_part {n m : ℕ} (b : Bytes) (a : ℕ) (h : a + m * n ≤ b.length) :
    each (fun j : Fin n => part b (a + m * j.val) m) = (b.drop a).take (m * n) := by
  rw [← flatMap_parts, each, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  have : m * j.val + m ≤ m * n := by have := j.isLt; nlinarith
  rw [bs_part _ _ _ (by omega), List.drop_drop]
theorem first_getD (o : Stream) {n p : ℕ} (h : p < n) : (first o n).getD p 0 = o p := by
  rw [first, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn, Stream.cut, zero_add]
theorem part_first (o : Stream) {a m n : ℕ} (h : a + m ≤ n) : part (first o n) a m = o.cut a m := by
  funext i
  rw [part_apply, first_getD _ (by have := i.isLt; omega), Stream.cut]

/-! ## Values at w bits each -/
theorem number_testBit : ∀ (x : Bytes) (p : ℕ), (Rust.number x).testBit p = (x.getD (p / 8) 0).val.testBit (p % 8)
  | [], p => by simp [Rust.number]
  | a :: x, p => by
    rw [Rust.number_cons, add_comm]
    refine (Nat.testBit_two_pow_mul_add (i := 8) _ a.isLt p).trans ?_
    split_ifs with c
    · rw [Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c, List.getD_cons_zero]
    · rw [number_testBit x, show p / 8 = (p - 8) / 8 + 1 by omega, List.getD_cons_succ, show (p - 8) % 8 = p % 8 by omega]
theorem sum_bits (N : ℕ) : ∀ w, ∑ e ∈ Finset.range w, (if N.testBit e then 2 ^ e else 0) = N % 2 ^ w
  | 0 => by simp [Nat.mod_one]
  | w + 1 => by
    rw [Finset.sum_range_succ, sum_bits N w, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (N / 2 ^ w) with c | c <;> simp [c]
theorem unpackAt_eq (b : Bytes) (a w i : ℕ) : unpackAt b a w i = Rust.number (b.drop a) / 2 ^ (w * i) % 2 ^ w := by
  rw [← sum_bits, unpackAt, Stream.unpack]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.testBit_div_two_pow, number_testBit, add_comm e]
  simp [List.getD_eq_getElem?_getD]
theorem unpackAt_lt (b : Bytes) (a w i : ℕ) : unpackAt b a w i < 2 ^ w := by
  rw [unpackAt_eq]; exact Nat.mod_lt _ (by positivity)
theorem unpackAt_drop (b : Bytes) (c a w i : ℕ) : unpackAt (b.drop c) a w i = unpackAt b (c + a) w i := by
  rw [unpackAt_eq, unpackAt_eq, List.drop_drop]
theorem unpackAt_take (b : Bytes) (n a w i : ℕ) (h : 8 * a + w * (i + 1) ≤ 8 * n) : unpackAt (b.take n) a w i = unpackAt b a w i := by
  unfold unpackAt Stream.unpack
  refine Finset.sum_congr rfl fun e he => ?_
  have := Finset.mem_range.1 he
  rw [mul_add, mul_one] at h
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (show a + (w * i + e) / 8 < n by omega)]
theorem unpackAt_add (b : Bytes) (a w t i : ℕ) : unpackAt b a w (8 * t + i) = unpackAt b (a + w * t) w i := by
  unfold unpackAt Stream.unpack
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [show w * (8 * t + i) + e = w * i + e + 8 * (w * t) by ring, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
  simp only [show a + ((w * i + e) / 8 + w * t) = a + w * t + (w * i + e) / 8 by ring]
theorem unpackAt_first (o : Stream) (n w i : ℕ) (h : w * (i + 1) ≤ 8 * n) : unpackAt (first o n) 0 w i = o.unpack w i := by
  unfold unpackAt Stream.unpack
  refine Finset.sum_congr rfl fun e he => ?_
  have := Finset.mem_range.1 he
  rw [mul_add, mul_one] at h
  simp only [zero_add, first_getD o (show (w * i + e) / 8 < n by omega)]
/-- The values f 0, .., f (256 n - 1) at w bits each. -/
def packed (w n : ℕ) (f : ℕ → ℕ) : Bytes := bitPack w fun i : Fin (n * 256) => f i.val
theorem packed_length (w n : ℕ) (f : ℕ → ℕ) : (packed w n f).length = 32 * w * n := by
  rw [packed, bitPack, List.length_ofFn, show n * 256 * w = 8 * (32 * w * n) by ring]; omega
theorem packed_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n * 256, f i = g i) : packed w n f = packed w n g :=
  congrArg (bitPack w) (funext fun i => h i.val i.isLt)
theorem number_packed {w n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n * 256, f i < 2 ^ w) : Rust.number (packed w n f) = joined w f (n * 256) := by
  have : ∑ k : Fin (n * 256), f k.val * 2 ^ (w * k.val) = joined w f (n * 256) :=
    Fin.sum_univ_eq_sum_range (fun k => f k * 2 ^ (w * k)) _
  refine (Fips204.number_bitPack w _).trans ?_
  rw [this, Nat.mod_eq_of_lt]
  rw [pow256, show n * 256 * w = 8 * (32 * w * n) by ring, Nat.mul_div_cancel_left _ (by norm_num),
    show 8 * (32 * w * n) = w * (n * 256) by ring]
  exact Fips204.joined_lt _ h
theorem number_append (x y : Bytes) : Rust.number (x ++ y) = Rust.number x + 256 ^ x.length * Rust.number y :=
  Fips204.Pack.number_append x y
theorem eq_packed {w n : ℕ} {f : ℕ → ℕ} {x : Bytes} (hl : x.length = 32 * w * n) (hn : Rust.number x = joined w f (n * 256)) :
    packed w n f = x :=
  (eq_bitPack _ f (fun _ => rfl) x (by rw [hl, show n * 256 * w = 8 * (32 * w * n) by ring]; omega) hn).symm
theorem packed_add (w m n : ℕ) (f : ℕ → ℕ) (h : ∀ i < (m + n) * 256, f i < 2 ^ w) :
    packed w (m + n) f = packed w m f ++ packed w n fun i => f (256 * m + i) := by
  refine eq_packed (by rw [List.length_append, packed_length, packed_length]; ring) ?_
  rw [add_mul] at h
  have e1 := number_packed (w := w) (n := m) (f := f) fun i hi => h i (Nat.lt_add_right _ hi)
  have e2 := number_packed (w := w) (n := n) (f := fun i => f (256 * m + i)) fun i hi => h _ (by
    rw [mul_comm 256 m]; exact Nat.add_lt_add_left hi _)
  rw [number_append, e1, e2, add_mul, joined_add, packed_length, pow256, show 8 * (32 * w * m) = w * (m * 256) by ring]
  simp only [mul_comm m 256]
theorem packed_mul (w c : ℕ) (f : ℕ → ℕ) (K : ℕ) (h : ∀ i < c * K * 256, f i < 2 ^ w) :
    packed w (c * K) f = (List.range K).flatMap fun k => packed w c fun i => f (256 * (c * k) + i) := by
  induction K with
  | zero => exact List.eq_nil_of_length_eq_zero (by rw [packed_length]; simp)
  | succ K ih =>
    rw [mul_add, mul_one] at h
    rw [mul_add, mul_one, packed_add _ _ _ _ h, ih fun i hi => h i (hi.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right ..))), List.range_succ, List.flatMap_append,
      List.flatMap_singleton]
theorem number_take (x : Bytes) (n : ℕ) (h : n ≤ x.length) : Rust.number (x.take n) = Rust.number x % 256 ^ n := by
  have e := number_append (x.take n) (x.drop n)
  have l := Rust.number_lt (x.take n)
  rw [List.take_append_drop, List.length_take, min_eq_left h] at *
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]
theorem packed_unpackAt (b : Bytes) (a w n : ℕ) (h : a + 32 * w * n ≤ b.length) :
    packed w n (unpackAt b a w) = (b.drop a).take (32 * w * n) := by
  refine eq_packed (by simp; omega) ?_
  rw [number_take _ _ (by simp; omega), joined_congr fun i _ => unpackAt_eq b a w i, Fips204.joined_digits, pow256]
  congr 2; ring
theorem unpackAt_packed (w n : ℕ) (f : ℕ → ℕ) (h : ∀ i < n * 256, f i < 2 ^ w) (rest : Bytes) (i : ℕ) (hi : i < n * 256) :
    unpackAt (packed w n f ++ rest) 0 w i = f i := by
  have : w * (i + 1) ≤ w * (n * 256) := Nat.mul_le_mul_left _ hi
  rw [← unpackAt_take _ (32 * w * n) _ _ _ (by nlinarith), List.take_left' (packed_length ..), unpackAt_eq, List.drop_zero,
    number_packed h, Fips204.joined_digit h hi]
theorem packed_wraps (r : Row) (x : r.Wraps) (f : ℕ → ℕ) (h : ∀ (k : Fin r.K) (i : Fin (6 * 256)), f (1536 * k.val + i.val) = (x k i).val) :
    packed r.bits (6 * r.K) f = wrapsBytes r x := by
  rw [packed_mul _ _ _ _ fun i hi => ?_, wrapsBytes, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  · refine List.flatMap_congr fun k _ => congrArg (bitPack r.bits) (funext fun i => ?_)
    rw [← h]; exact congrArg f (by omega)
  · have := h ⟨i / 1536, by omega⟩ ⟨i % 1536, by omega⟩
    rw [Nat.div_add_mod] at this
    rw [this]; exact ZMod.val_lt _
/-- The values of all attempts, one after the other. -/
def wrapAt (r : Row) (x : r.Wraps) (p : ℕ) : ℕ := if h : p / 1536 < r.K then (x ⟨p / 1536, h⟩ ⟨p % 1536, by omega⟩).val else 0
theorem wrapAt_eq (r : Row) (x : r.Wraps) (k : Fin r.K) (i : Fin (6 * 256)) : wrapAt r x (1536 * k.val + i.val) = (x k i).val := by
  have := i.isLt
  have e1 : (1536 * k.val + i.val) / 1536 = k.val := by omega
  have e2 : (1536 * k.val + i.val) % 1536 = i.val := by omega
  simp only [wrapAt, e1, e2, k.isLt, dif_pos]
theorem wrapsBytes_length (r : Row) (x : r.Wraps) : (wrapsBytes r x).length = 192 * r.bits * r.K := by
  rw [← packed_wraps r x _ (wrapAt_eq r x), packed_length]; ring
theorem wrapsAt_val (r : Row) (b : Bytes) (a : ℕ) (k : Fin r.K) (i : Fin (6 * 256)) :
    (wrapsAt r b a k i).val = unpackAt b a r.bits (1536 * k.val + i.val) := by
  rw [wrapsAt, ZMod.val_natCast_of_lt (unpackAt_lt ..), show 1536 * k.val = 8 * (192 * k.val) by ring, unpackAt_add]
  congr 1; ring
theorem wrapsBytes_wrapsAt (r : Row) (b : Bytes) (a : ℕ) (h : a + 192 * r.bits * r.K ≤ b.length) :
    wrapsBytes r (wrapsAt r b a) = (b.drop a).take (192 * r.bits * r.K) := by
  rw [← packed_wraps r _ _ fun k i => (wrapsAt_val r b a k i).symm, packed_unpackAt _ _ _ _ (by linarith)]
  congr 1; ring
theorem wrapsAt_wrapsBytes (r : Row) (x : r.Wraps) (head rest : Bytes) : wrapsAt r (head ++ wrapsBytes r x ++ rest) head.length = x := by
  funext k i
  refine ZMod.val_injective _ ?_
  have := k.isLt; have := i.isLt
  rw [wrapsAt_val, ← add_zero head.length, ← unpackAt_drop, List.append_assoc, List.drop_left, ← packed_wraps r x _ (wrapAt_eq r x),
    unpackAt_packed _ _ _ (fun p hp => ?_) _ _ (by omega), wrapAt_eq]
  rw [wrapAt, dif_pos (by omega)]; exact ZMod.val_lt _

/-! ## The reader: a read that does not fit is refused as malformed, and leaves the reader as it was -/
@[step] theorem reader_new_spec : pack.Reader.new ⦃ r => r.at.val = 0 ⦄ := by simp [pack.Reader.new]
@[step] theorem reader_take_spec (r : pack.Reader) (b : Slice U8) (n : Usize) (h : r.at.val ≤ b.val.length) :
    pack.Reader.take r b n ⦃ res r' => if r.at.val + n.val ≤ b.val.length then
      (∃ v, res = .Ok v ∧ v.val = (b.val.drop r.at.val).take n.val) ∧ r'.at.val = r.at.val + n.val
      else res = .Err .Malformed ∧ r' = r ⦄ := by
  unfold pack.Reader.take
  step as ⟨i, hi⟩
  split
  · exact (spec_ok _).2 (show ite _ _ _ by rw [if_neg (by scalar_tac)]; exact ⟨rfl, rfl⟩)
  · step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step as ⟨s, hs, hs'⟩
    rw [if_pos (by scalar_tac)]
    exact ⟨⟨s, rfl, by rw [hs, hk, hj, List.slice]; simp⟩, hj⟩
@[step] theorem reader_done_spec (r : pack.Reader) (b : Slice U8) :
    pack.Reader.done r b ⦃ res => res = if r.at.val = b.val.length then .Ok () else .Err .Malformed ⦄ := by
  unfold pack.Reader.done
  dsimp only
  split
  · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac)])

/-! ## Packed polynomials -/
/-- A vector of n copies of an array. -/
theorem copies_spec {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (a : Array T N) (n : Usize) :
    alloc.vec.from_elem (core.clone.CloneArray N inst) a n ⦃ v => v.val = List.replicate n.val a ⦄ := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => hc x)
  exact spec_mono (alloc.vec.from_elem_spec _ _ n e) fun v h => h.1
@[step] theorem take_spec (b : Slice U8) (bits : U32) (count : Usize) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hb : 32 * bits.val * count.val ≤ b.val.length) :
    pack.take b bits count ⦃ v => v.val.length = count.val ∧ AllUnder (2 ^ bits.val) v.val count.val ∧
      ∀ p < count.val * 256, word v.val p = unpackAt (bytes b.val) 0 bits.val p ⦄ := by
  unfold pack.take pack.take_loop
  refine spec_bind (copies_spec _ (fun _ => rfl) _ _) fun o ho => ?_
  have lo : o.val.length = count.val := by rw [ho, List.length_replicate]
  refine spec_mono (fill_list (·.val) _ (fun l (a : Poly) => ∀ j < 256, (a.val[j]!).val = unpackAt (bytes b.val) 0 bits.val (256 * l + j))
    _ _ o (by simp) lo.ge ?_ ?_) ?_
  · intro l it it' s _ hl e hs _ _
    have : 32 * bits.val * l.val + 32 * bits.val ≤ 32 * bits.val * count.val := by nlinarith
    have := b.property
    unfold pack.take_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have hi' : i.val = bits.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    · rw [hi1, hi']; omega
    rw [hi1, hi'] at hi2
    step as ⟨a, ha0, ha⟩
    step as ⟨u, back, hu, hback⟩
    refine ⟨_, a, fun j hj => ?_, by rw [hback]; simp, rfl⟩
    have k := Fips204.simpleBitUnpack_get (Fips204.part (bytes b.val) i2.val (32 * bits.val)) (2 ^ bits.val - 1) ⟨j, hj⟩
    rw [← ha, Refine.Mldsa.bitlen_mask, Fin.getElem_fin, Refine.Mldsa.ri_getElem] at k
    have : bits.val * (j + 1) ≤ bits.val * 256 := Nat.mul_le_mul_left _ hj
    rw [show 256 * l.val = 8 * (32 * l.val) by ring, unpackAt_add, ← add_zero (0 + _), ← unpackAt_drop,
      ← unpackAt_take _ (32 * bits.val) _ _ _ (by omega), unpackAt_eq, List.drop_zero,
      show 0 + bits.val * (32 * l.val) = i2.val by rw [hi2]; ring]
    exact_mod_cast k
  · intro it it' s e
    simp [pack.take_loop.body, e]
  · rintro r ⟨hl, h, -⟩
    refine ⟨hl.trans lo, ⟨(hl.trans lo).ge, fun l hl j hj => ?_⟩, fun p hp => ?_⟩
    · rw [h l (by simp) hl j hj]; exact unpackAt_lt ..
    · rw [word, h _ (by simp) (by omega) _ (by omega), Nat.div_add_mod]
theorem word_lt {m n : ℕ} {v : List Poly} (h : AllUnder m v n) {p : ℕ} (hp : p < n * 256) : word v p < m :=
  h.2 _ (by omega) _ (by omega)
@[step] theorem put_spec (v : Slice Poly) (bits : U32) (out : Slice U8) (a : Usize) (h1 : 1 ≤ bits.val) (h32 : bits.val ≤ 32)
    (hv : AllUnder (2 ^ bits.val) v.val v.val.length) (ho : a.val + 32 * bits.val * v.val.length ≤ out.val.length) :
    pack.put v bits out a ⦃ r => Written r.val out.val a.val (packed bits.val v.val.length (word v.val)) ⦄ := by
  unfold pack.put pack.put_loop
  refine index_loop _ (fun l (s : Slice U8) => Written s.val out.val a.val (packed bits.val l (word v.val))) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [show packed bits.val (0#usize).val (word v.val) = [] from List.eq_nil_of_length_eq_zero (by rw [packed_length]; simp)]
    exact Refine.Mldsa.Written.nil _ (by omega)
  · intro l it it' s hl e hs
    have hl' : l.val < v.val.length := by simpa using hl
    have : 32 * bits.val * l.val + 32 * bits.val ≤ 32 * bits.val * v.val.length := by nlinarith
    have := out.property
    have := hs.length
    unfold pack.put_loop.body
    simp only [e, bind_tc_ok]
    step with slice_index as ⟨u, hu⟩
    step as ⟨i, hi⟩
    have hi' : i.val = bits.val := by rw [hi]; simp
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    · rw [hi1, hi']; omega
    rw [hi1, hi'] at hi2
    step as ⟨i3, hi3⟩
    have uu : Under (2 ^ bits.val) u := hu ▸ hv.2 _ hl'
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [packed_add _ _ 1 _ fun p hp => word_lt hv (hp.trans_le (Nat.mul_le_mul_right _ hl'))]
    refine hs.append (j := i3.val) ?_ (by rw [packed_length, hi3, hi2])
    rw [Fips204.simpleBitPack_eq _ _ fun j => by
      rw [Refine.Mldsa.bitlen_mask, Fin.getElem_fin, Refine.Mldsa.ri_getElem, Int.toNat_natCast]; exact uu _ j.isLt,
      Refine.Mldsa.bitlen_mask] at hs'
    convert hs' using 1
    refine congrArg (bitPack (n := 256) bits.val) (funext fun j => ?_)
    show word v.val (256 * l.val + j.val) = _
    rw [word_at _ _ _ j.isLt, Fin.getElem_fin, Refine.Mldsa.ri_getElem, Int.toNat_natCast, hu]
  · intro it it' s e hs
    simp only [pack.put_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, by simpa using hs⟩
@[step] theorem below_poly_spec (p : Poly) : pack.below_poly p ⦃ r => r = true ↔ Red p ⦄ := by
  unfold pack.below_poly pack.below_poly_loop
  refine spec_mono (all_loop _ (fun j => (p.val[j]!).val < q) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro j it it' x _ hj e
    have hj' : j.val < 256 := by simpa using hj
    simp only [pack.below_poly_loop.body, e, bind_tc_ok]
    step with read_spec as ⟨u, eu⟩
    have : u < mldsa.ring.Q ↔ (p.val[j.val]!).val < q := by
      rw [← eu, Refine.Mldsa.q_val, ← Refine.Mldsa.Q_val]; rfl
    exact ⟨_, rfl, by simp [this]⟩
  · intro it it' x e
    simp [pack.below_poly_loop.body, e]
  · rw [h]
    exact ⟨fun h j hj => h.2 j (by simp) (by simpa using hj), fun h => ⟨rfl, fun j _ hj => h j (by simpa using hj)⟩⟩
@[step] theorem below_q_spec (v : Slice Poly) : pack.below_q v ⦃ r => r = true ↔ AllRed v.val v.val.length ⦄ := by
  unfold pack.below_q pack.below_q_loop
  refine spec_mono (all_loop _ (fun j => Red v.val[j]!) _ _ _ (by simp) ?_ ?_) fun r h => ?_
  · intro j it it' x _ hj e
    have hj' : j.val < v.val.length := by simpa using hj
    simp only [pack.below_q_loop.body, e, bind_tc_ok]
    step with slice_index as ⟨u, eu⟩
    step as ⟨c, hc⟩
    exact ⟨_, rfl, by simp [hc, eu]⟩
  · intro it it' x e
    simp [pack.below_q_loop.body, e]
  · rw [h]
    exact ⟨fun h => ⟨le_rfl, fun j hj => h.2 j (by simp) (by simpa using hj)⟩, fun h => ⟨rfl, fun j _ hj => h.2 j (by simpa using hj)⟩⟩

/-! ## Accept bits -/
theorem bitsBytes_length {K : ℕ} (f : Fin K → Bool) : (bitsBytes f).length = (K + 7) / 8 := by simp [bitsBytes]
open Finset in
/-- Bit e of byte m is bit 8 m + e of the string, and zero past its end. -/
theorem bitsBytes_bit {K : ℕ} (f : Fin K → Bool) (m e : ℕ) (he : e < 8) :
    ((bitsBytes f).getD m 0).val.testBit e = true ↔ ∃ h : 8 * m + e < K, f ⟨8 * m + e, h⟩ = true := by
  by_cases hm : m < (K + 7) / 8
  swap
  · rw [List.getD_eq_default _ _ (by rw [bitsBytes_length]; omega)]
    exact ⟨by simp, fun ⟨h, _⟩ => by omega⟩
  rw [bitsBytes, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range, Fin.val_ofNat,
    show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
  have inj : Set.InjOn (fun j : Fin K => j.val % 8) (univ.filter fun j : Fin K => j.val / 8 = m ∧ f j = true) :=
    fun i hi j hj e => by
      simp only [coe_filter, Set.mem_ofPred_eq] at hi hj e
      exact Fin.ext (by omega)
  have bit (s : Finset ℕ) (i : ℕ) : (∑ e ∈ s, 2 ^ e).testBit i = true ↔ i ∈ s := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
  rw [← sum_image (f := fun e => 2 ^ e) inj, decide_eq_true he, Bool.true_and, bit]
  simp only [mem_image, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨j, ⟨h1, h2⟩, h3⟩ => ?_, fun ⟨h, k⟩ => ⟨⟨_, h⟩, ⟨by dsimp only; omega, k⟩, by dsimp only; omega⟩⟩
  have : 8 * m + e = j.val := by omega
  exact ⟨this ▸ j.isLt, by simpa only [this] using h2⟩
theorem bitsOf_bitsBytes {K : ℕ} (f : Fin K → Bool) : bitsOf K (bitsBytes f) = f := by
  funext k
  rw [Bool.eq_iff_iff, bitsOf, bitsBytes_bit _ _ _ (Nat.mod_lt _ (by norm_num))]
  simp only [Nat.div_add_mod, Fin.eta]
  exact ⟨fun h => h.2, fun h => ⟨k.isLt, h⟩⟩
@[step] theorem put_bits_spec (bits : Slice U8) :
    pack.put_bits bits ⦃ r => ∀ K (f : Fin K → Bool), IsBits bits.val f → bytes r.val = bitsBytes f ⦄ := by
  unfold pack.put_bits pack.put_bits_loop
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun o ⟨o1, o2⟩ => ?_
  have hn' : n.val = (bits.val.length + 7) / 8 := by simpa using hn
  refine index_loop _ (fun k (s : alloc.vec.Vec U8) => s.val.length = n.val ∧ ((∀ j < bits.val.length, (bits.val[j]!).val ≤ 1) →
    ∀ m < n.val, ∀ e < 8, ((s.val[m]!).val.testBit e = true ↔ 8 * m + e < k ∧ (bits.val[8 * m + e]!).val = 1)))
    _ _ _ _ (by simp) ⟨o2, fun _ m hm e _ => by rw [o1, replicate_get _ _ _ hm]; simp⟩ ?_ ?_
  · rintro k it it' s hk e ⟨hl, h⟩
    have hk' : k.val < bits.val.length := by simpa using hk
    unfold pack.put_bits_loop.body
    simp only [e, bind_tc_ok]
    step with slice_index as ⟨u, hu⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, back, hi4, hback⟩
    step as ⟨i5, hi5⟩
    refine ⟨_, rfl, by rw [hback]; simpa using hl, fun hb m hm b h8 => ?_⟩
    have h1 := hb _ hk'
    rw [← hu] at h1
    have i1lt : i1.val < 8 := by omega
    have v2 : i2.val = u.val * 2 ^ i1.val := by
      rw [hi2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      have : 2 ^ i1.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : u.val * 2 ^ i1.val ≤ 1 * 2 ^ 7 := Nat.mul_le_mul h1 this
      simp [U8.size, U8.numBits]; omega
    rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split_ifs with c
    · rw [hi5, hi4, ← getElem!_pos, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, ← c, h hb m hm b h8, v2]
      by_cases d : 8 * m + b = k.val
      · have : b = i1.val := by omega
        rw [d, ← hu, this]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with z | z <;> simp [z]
      · have : i1.val ≠ b := by omega
        have : (u.val * 2 ^ i1.val).testBit b = false := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with z | z <;> simp [z, Nat.testBit_two_pow, this]
        rw [this]
        simp only [Bool.false_eq_true, or_false]
        exact and_congr_left fun _ => by omega
    · rw [h hb m hm b h8]
      exact and_congr_left fun _ => by omega
  · rintro it it' s e ⟨hl, h⟩
    simp only [pack.put_bits_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, fun K f ⟨f1, f2⟩ => ?_⟩
    have h' := h fun j hj => by rw [f2 ⟨j, f1 ▸ hj⟩]; exact Bool.toNat_le _
    refine List.ext_getElem (by rw [bitsBytes_length, bytes_length]; omega) fun m h1 h2 => Fin.ext (Nat.eq_of_testBit_eq fun b => ?_)
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
    by_cases h8 : b < 8
    · rw [Bool.eq_iff_iff, bitsBytes_bit _ _ _ h8, bytes_getD, byte_val, h' m (by simpa [hl] using h1) b h8]
      simp only [Slice.len_val, Slice.length, f1]
      refine ⟨fun ⟨a, c⟩ => ⟨a, ?_⟩, fun ⟨a, c⟩ => ⟨a, ?_⟩⟩
      · rw [f2 ⟨_, a⟩] at c; exact Bool.toNat_eq_one.1 c
      · rw [f2 ⟨_, a⟩, c]; rfl
    · have (x : Fin 256) : x.val.testBit b = false :=
        Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 ≤ b by omega)))
      rw [this, this]
theorem vec_full {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () = ok v.slice := rfl
@[step] theorem take_bits_spec (b : Slice U8) (count : Usize) :
    pack.take_bits b count ⦃ o => ∀ K, count.val = K → match o with
      | none => ¬ ∃ f : Fin K → Bool, bytes b.val = bitsBytes f
      | some v => IsBits v.val (bitsOf K (bytes b.val)) ∧ bytes b.val = bitsBytes (bitsOf K (bytes b.val)) ⦄ := by
  unfold pack.take_bits pack.take_bits_loop
  step as ⟨n, hn⟩
  have hn' : n.val = (count.val + 7) / 8 := by simpa using hn
  split
  · refine (spec_ok _).2 ?_
    rintro _ rfl ⟨f, hf⟩
    have := congrArg List.length hf
    rw [bitsBytes_length, bytes_length] at this
    scalar_tac
  have lb : b.val.length = n.val := by scalar_tac
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun o ⟨_, o2⟩ => ?_
  refine spec_bind (fill_list (·.val) _ (fun k (u : U8) => u.val = ((b.val[k / 8]!).val.testBit (k % 8)).toNat)
    _ _ o (by simp) o2.ge ?_ ?_) ?_
  · intro k it it' s _ hk e hs _ _
    unfold pack.take_bits_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step with slice_index as ⟨u, hu⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, back, hi4, hback⟩
    step as ⟨i5, hi5⟩
    refine ⟨_, i5, ?_, by rw [hback]; simp, rfl⟩
    rw [hi5, UScalar.val_and, hi3, hu, hi, hi2, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  · intro it it' s e
    simp [pack.take_bits_loop.body, e]
  rintro r ⟨hl, h, -⟩
  have hr : IsBits r.val (bitsOf count.val (bytes b.val)) := ⟨hl.trans o2, fun k => by
    rw [h k.val (by simp) k.isLt, bitsOf, bytes_getD, byte_val]⟩
  step as ⟨v, hv⟩
  have hv' := hv _ _ (by simpa using hr)
  rw [vec_full, bind_tc_ok, slice_eq, bind_tc_ok]
  split
  · rename_i c
    refine (spec_ok _).2 ?_
    rintro _ rfl
    exact ⟨hr, by rw [← hv', ← of_decide_eq_true c]; rfl⟩
  · rename_i c
    refine (spec_ok _).2 ?_
    rintro _ rfl ⟨f, hf⟩
    refine c (decide_eq_true (bytes_injective ?_))
    exact hv'.trans (by rw [hf, bitsOf_bitsBytes])
end AllLive.Tie
