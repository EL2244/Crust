import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Std
import Refine.Aggregate.Statement.Oracle
import Rust.AggregateVerify.Funs.OraclePlain
import Rust.Std.SpecLoop
open Aggregate.Iop.MessageClaim

namespace Refine.Aggregate.Oracle
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.Compile Aggregate.Reader aggregate_verify
open Aggregate.Iop.Entries (Bytes)

theorem le_succ (n k : ℕ) : le (n + 1) k = Fin.ofNat 256 k :: le n (k / 256) := Rust.le_succ n k
@[simp] theorem le_length (n k : ℕ) : (le n k).length = n := by simp [le]
theorem le_add (n m : ℕ) : ∀ a b, a < 256 ^ n → le (n + m) (a + 256 ^ n * b) = le n a ++ le m b := by
  induction n with
  | zero => intro a b h; obtain rfl : a = 0 := by simpa using h
            simp [le]
  | succ n ih =>
    intro a b h
    have e : (a + 256 ^ (n + 1) * b) / 256 = a / 256 + 256 ^ n * b := by
      rw [pow_succ', Nat.mul_assoc, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [show n + 1 + m = n + m + 1 by omega, le_succ, le_succ, e, ih _ _ (by rw [pow_succ'] at h; omega), List.cons_append]
    congr 1
    apply Fin.ext
    show (a + 256 ^ (n + 1) * b) % 256 = a % 256
    rw [pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
theorem le_byte (x : U8) : le 1 x.val = [byte x] := Rust.le_one x
theorem or_shift {a k : ℕ} (b : ℕ) (h : a < 2 ^ k) : a ||| 2 ^ k * b = a + 2 ^ k * b := by
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h, Nat.add_comm]

@[simp] theorem bytesOf_nil : bytesOf [] = [] := rfl
theorem bytesOf_append (a b : List Word) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := List.flatMap_append
theorem bytesOf_one (w : Word) : bytesOf [w] = le 8 w.val := by simp [bytesOf]
@[simp] theorem bytesOf_length (l : List Word) : (bytesOf l).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [← List.singleton_append, bytesOf_append, List.length_append, ih, bytesOf_one]; simp; omega
theorem bytes_append (a b : List U8) : bytes (a ++ b) = bytes a ++ bytes b := List.map_append
theorem wds_append (a b : List U64) : wds (a ++ b) = wds a ++ wds b := List.map_append
theorem ofFn_fn {n : Usize} {k : ℕ} (a : Array U64 n) (hk : n.val = k) : List.ofFn (fn (k := k) a) = wds a.val := by
  subst hk
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < a.val.length := by simpa using h2
  simp [fn, wds, List.getElem?_eq_getElem hi]

theorem slice_eq {s : Slice U8} {b : Bytes} (e : bytes s.val = b) (h : b.length ≤ 2 ^ 31) : slice b = s := by
  subst e
  rw [Slice.eq_iff, slice, Slice.from_val, List.take_of_length_le h, bytes, List.map_map]
  conv_rhs => rw [← List.map_id s.val]
  refine List.map_congr_left fun x _ => UScalar.eq_of_val_eq ?_
  show (BitVec.ofNat 8 x.val).toNat = x.val
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]

theorem chunks8_getD : ∀ (i : ℕ) (b : Bytes), 8 * i < b.length →
    (chunks8 b).getD i 0 = leWord ((b.drop (8 * i)).take 8)
  | _, [], h => by simp at h
  | 0, _ :: _, _ => by rw [chunks8]; rfl
  | i + 1, a :: b, h => by
    rw [chunks8, List.getD_cons_succ, chunks8_getD i _ (by rw [List.length_drop]; omega), List.drop_drop]
    congr 3
    omega
theorem leWord_number (c : Bytes) : leWord c = BitVec.ofNat 64 (Rust.number c) := by
  rw [leWord]
  congr 1
  induction c with
  | nil => rfl
  | cons a c ih =>
    rw [List.length_cons, Finset.sum_range_succ', Rust.number_cons, ← ih, Finset.mul_sum, Nat.add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, Nat.mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
theorem wordAt_eq (d : Block) (i : ℕ) (h : i < 8) (a : Array U8 8#usize) (e : a.val = (d.val.drop (8 * i)).take 8) :
    wd (core.num.U64.from_le_bytes a) = wordAt d i := by
  have hd : d.val.length = 64 := by simp
  have z : (0 : Word) = BitVec.toFin (0 : W) := rfl
  rw [wordAt, wordsOf, z, List.getD_map, chunks8_getD i _ (by simp [hd]; omega), leWord_number]
  apply Fin.ext
  show (core.num.U64.from_le_bytes a).val = (BitVec.ofNat 64 _).toNat
  have t : ((bytes d.val).drop (8 * i)).take 8 = Rust.bytes a.val := by
    rw [e, Rust.bytes_take, Rust.bytes_drop]; rfl
  rw [t, BitVec.toNat_ofNat, ← Rust.u64_from_le, Nat.mod_eq_of_lt (by scalar_tac)]

@[step] theorem put_spec (input : alloc.vec.Vec U8) (words : Slice U64)
    (h : input.val.length + 8 * words.val.length ≤ 2 ^ 31) :
    oracle.plain.put input words ⦃ r => bytes r.val = bytes input.val ++ bytesOf (wds words.val) ⦄ := by
  have := Rust.usize_big
  unfold oracle.plain.put oracle.plain.put_loop
  refine Rust.range_loop _ words.val.length
    (fun i s => bytes s.val = bytes input.val ++ bytesOf (wds (words.val.take i))) _ _ _ (by simp) (by simp) (by simp [wds])
    ?_ ?_
  · intro i it it' s hi e hI
    have hl := congrArg List.length hI
    simp only [bytes_length, List.length_append, bytesOf_length, wds_length, List.length_take] at hl
    simp only [oracle.plain.put_loop.body, e, bind_tc_ok]
    step as ⟨w, hw⟩
    simp only [lift, bind_tc_ok]
    step with Rust.extend_spec as ⟨v, hv⟩
    refine ⟨_, rfl, ?_⟩
    rw [hv, bytes_append, hI, List.take_succ_eq_append_getElem hi, wds_append, bytesOf_append, List.append_assoc, ← hw]
    congr 2
    rw [Rust.to_slice_val]
    exact (Rust.u64_to_le w).trans (bytesOf_one (wd w)).symm
  · intro it s e hI
    simp only [oracle.plain.put_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hI⟩

theorem begun_spec (label : Slice U8) (text : String) (hl : (bytes label.val).rightpad 64 0 =
      (text.toList.map fun c => Fin.ofNat 256 c.toNat).rightpad 64 0) (h64 : label.val.length ≤ 64)
    (key : Array U64 8#usize) (head : U64) :
    oracle.plain.begun label key head ⦃ r => bytes r.val = begun text (fn key) ++ le 8 head.val ∧ r.val.length = 136 ⦄ := by
  have := Rust.usize_big
  unfold oracle.plain.begun
  step with Rust.extend_spec as ⟨v, hv⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 v 64#usize 0#u8 rfl as ⟨v1, h1⟩
  have e1 : bytes v1.val = (bytes label.val).rightpad 64 0 := by
    rw [h1, hv, List.resize, if_pos (Nat.zero_le _)]
    simp only [alloc.vec.Vec.new, List.rightpad, bytes, List.map_append, List.map_replicate, List.length_map]
    rw [List.take_of_length_le (by simpa using h64)]
    simp
    exact .inr rfl
  have l1 : v1.val.length = 64 := by
    have := congrArg List.length e1
    simp only [bytes_length, List.rightpad, List.length_append, List.length_replicate] at this
    omega
  simp only [lift, bind_tc_ok]
  step as ⟨v2, h2⟩
  have l2 := congrArg List.length h2
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length, Array.val_to_slice] at l2
  refine spec_mono (put_spec _ _ (by simp at l2 ⊢; omega)) fun r hr => ?_
  have e : bytes r.val = begun text (fn key) ++ le 8 head.val := by
    rw [hr, h2, e1, hl, begun, ofFn_fn (k := 8) key rfl]
    simp only [Array.val_to_slice]
    congr 1
  refine ⟨e, ?_⟩
  have l3 := congrArg List.length hr
  simp at l2 l3
  omega

variable [X : aggregate_verify.Ext]

def Gives (b : Bytes) (d : Array U64 8#usize) : Prop := ∀ i < 8, wd d.val[i]! = wordAt (X.sha512 (slice b)) i

theorem hashed_spec (input : Slice U8) {b : Bytes} (e : bytes input.val = b) (h : b.length ≤ 2 ^ 31) :
    oracle.plain.hashed input ⦃ d => Gives b d ⦄ := by
  unfold oracle.plain.hashed oracle.plain.hashed_loop ext.sha512
  simp only [bind_tc_ok, Gives, slice_eq e h]
  generalize X.sha512 input = d
  have hd : d.val.length = 64 := by simp
  refine spec_mono (Rust.fill_loop _ (fun i x => wd x = wordAt d i) 0#usize 8#usize _ (by simp) (by simp) ?_ ?_)
    fun r hr i hi => hr.1 i (by simp) (by simpa using hi)
  · intro i it it' x _ hi e _ _
    have hi : i.val < 8 := by simpa using hi
    simp only [oracle.plain.hashed_loop.body, e, bind_tc_ok, lift]
    step*
    refine ⟨_, wordAt_eq d i.val hi _ ?_, by rw [a_post]⟩
    refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
    have hj : j < 8 := by simpa using h1
    simp only [List.getElem_take, List.getElem_drop]
    interval_cases j <;> simp [*]
  · intro it it' x e
    simp only [oracle.plain.hashed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem call_spec (label : Slice U8) (text : String) (hl : (bytes label.val).rightpad 64 0 =
      (text.toList.map fun c => Fin.ofNat 256 c.toNat).rightpad 64 0) (h64 : label.val.length ≤ 64)
    (key : Array U64 8#usize) (head : U64) (body : Slice U64) (h : body.val.length ≤ 2 ^ 20) :
    oracle.plain.call label key head body ⦃ d =>
      Gives (begun text (fn key) ++ le 8 head.val ++ bytesOf (wds body.val)) d ⦄ := by
  unfold oracle.plain.call
  step with begun_spec label text hl h64 as ⟨v, hv, lv⟩
  step as ⟨v1, h1⟩
  have l1 := congrArg List.length h1
  simp only [bytes_length, List.length_append, bytesOf_length, wds_length] at l1
  refine hashed_spec _ (by rw [Rust.deref_val, h1, hv]) ?_
  rw [← hv, ← h1, bytes_length]
  omega

theorem output_spec (last : Slice U8) (j : U32) (h : last.val.length ≤ 2 ^ 30) :
    oracle.plain.output last j ⦃ d => Gives (bytes last.val ++ le 4 j.val) d ⦄ := by
  have := Rust.usize_big
  unfold oracle.plain.output
  step with Rust.to_vec_spec as ⟨v, hv⟩
  simp only [lift, bind_tc_ok]
  step with Rust.extend_spec as ⟨v1, h1⟩
  refine hashed_spec _ ?_ (by simp; omega)
  rw [Rust.deref_val, h1, hv, bytes_append, Rust.to_slice_val]
  exact congrArg _ (Rust.u32_to_le j)

omit X in
theorem from8 (x : U8) : (core.convert.num.FromU64U8.from x).val = x.val := by
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]
omit X in
theorem from16 (x : U16) : (core.convert.num.FromU64U16.from x).val = x.val := by
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]
omit X in
theorem from32 (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  show (x.bv.setWidth 64).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.bv.isLt.trans_le (by decide))]
omit X in
theorem cast64 (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  have := Rust.usize_small
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; scalar_tac)]
omit X in
theorem shift_spec (x : U64) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 64) (h : 2 ^ n * x.val < 2 ^ 64) :
    x <<< k ⦃ y => y.val = 2 ^ n * x.val ⦄ := by
  step as ⟨y, hy⟩
  have e : k.val.toNat = n := by rw [hk]; rfl
  rw [hy, e, Nat.shiftLeft_eq, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by simpa [U64.size, U64.numBits] using h)

omit X in
theorem counted_spec (words : Usize) (number : U16) (b : U8) (h : words.val < 2 ^ 32) :
    oracle.plain.counted words number b ⦃ r => le 8 r.val = le 4 words.val ++ le 2 number.val ++ [byte b, 0] ⦄ := by
  unfold oracle.plain.counted
  have h1 : number.val < 2 ^ 16 := by scalar_tac
  have h2 : b.val < 2 ^ 8 := by scalar_tac
  step
  simp only [lift, bind_tc_ok]
  step with shift_spec (core.convert.num.FromU64U16.from number) 32#i32 32 rfl (by norm_num) (by rw [from16]; omega) as ⟨i2, e2⟩
  step with shift_spec (core.convert.num.FromU64U8.from b) 48#i32 48 rfl (by norm_num) (by rw [from8]; omega) as ⟨i5, e5⟩
  rw [UScalar.val_or, UScalar.val_or, e2, e5, cast64, from16, from8, or_shift _ h, or_shift (k := 48) _ (by omega),
    show words.val + 2 ^ 32 * number.val + 2 ^ 48 * b.val = words.val + 256 ^ 4 * (number.val + 256 ^ 2 * (b.val + 256 ^ 1 * 0))
      by ring, show 8 = 4 + (2 + (1 + 1)) from rfl, le_add 4 _ words.val _ (by omega), le_add 2 _ number.val _ (by omega),
    le_add 1 _ b.val _ (by omega), le_byte, List.append_assoc]
  rfl

omit X in
theorem zero_words_spec (m : Usize) : oracle.plain.zero_words m ⦃ r => r.val = zeros m.val ⦄ := by
  unfold oracle.plain.zero_words
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  have e : (9 + m.val) % 16 = i2.val := by omega
  rw [zeros, e]
  split <;> simp_all

omit X in
theorem first_spec (N : Usize) (hN : N.val ≤ 8) (d : Array U64 8#usize) :
    oracle.plain.first N d ⦃ r => ∀ i < N.val, r.val[i]! = d.val[i]! ⦄ := by
  unfold oracle.plain.first oracle.plain.first_loop
  refine spec_mono (Rust.fill_loop _ (fun i x => x = d.val[i]!) 0#usize N _ (by simp) le_rfl ?_ ?_)
    fun r hr i hi => hr.1 i (by simp) hi
  · intro i it it' x _ hi e _ _
    simp only [oracle.plain.first_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨a, ha⟩
    rw [ha, hy, getElem!_pos]
  · intro it it' x e
    simp only [oracle.plain.first_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

end Refine.Aggregate.Oracle
