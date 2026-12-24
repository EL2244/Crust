import Refine.MoulinCore.Proof.Encode.Loop
import Refine.MoulinCore.Proof.Encode.Std
open MoulinMajority
/-! # encode and encode_owned write each part after its length -/
namespace Refine.Moulin
open Rust hiding span_loop slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core Refine.Moulin.Code
open Common (Bytes)

theorem Code.leading (x : U64) : (core.num.U64.leading_zeros x).val = 64 - Nat.size x.val := by
  have hs : Nat.size x.val ≤ 64 := Nat.size_le.2 x.bv.isLt
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
  · next h =>
    have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
    have e : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
    show (64 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
    omega
/-- left_encode of SP 800-185. -/
@[step] theorem left_encode_spec (x : U64) : hash.left_encode x ⦃ r => Rust.bytes r.val = leftEncode x.val ⦄ := by
  have hs : Nat.size x.val ≤ 64 := Nat.size_le.2 x.bv.isLt
  have hz := leading x
  unfold hash.left_encode
  step as ⟨z, hz'⟩
  step as ⟨z', hz''⟩
  step as ⟨d, hd⟩
  step as ⟨skip, hk⟩
  have hk' : skip.val = 8 - digits x.val := by rw [digits_size]; scalar_tac
  have := one_le_digits x.val
  have := digits_le (x := x.val) x.bv.isLt
  step as ⟨k, hk8⟩
  step as ⟨m, hm⟩
  step as ⟨out, hout⟩
  · have := usize_big; rw [with_capacity_val, List.length_nil]; omega
  step as ⟨a, ha⟩
  have hl : a.val.length = 8 := a.property
  have ea : Rust.bytes a.val = (MoulinMajority.le 8 x.val).reverse := by
    rw [ha, BitVec.toBEBytes, List.map_reverse, Rust.bytes, List.map_reverse]
    exact congrArg _ (toLE_vb 8 x.bv)
  step as ⟨s, es, ls⟩
  step as ⟨r, er⟩
  · have := usize_big; rw [hout, es]; simp; omega
  rw [er, hout, es, leftEncode_cons, Rust.bytes_append, Rust.bytes_drop, to_slice_val, ea, List.drop_reverse, little_take _ _ _ (by simp)]
  simp only [with_capacity_val, List.nil_append, Rust.bytes_cons, Rust.bytes_nil, List.cons_append, little_length]
  rw [show 8 - skip.val = digits x.val by omega]
  exact congrArg (· :: _) (Fin.ext (by simp only [byte_val, Fin.val_ofNat]; scalar_tac))
/-- The prefix of a part is its length in bits. -/
@[step] theorem prefix_spec (n : Usize) (h : n.val < 2 ^ 61) : hash.prefix n ⦃ r => Rust.bytes r.val = leftEncode (8 * n.val) ⦄ := by
  unfold hash.prefix
  step as ⟨i, hi⟩
  have := usize_small
  have e : i.val = n.val := by scalar_tac
  step as ⟨j, hj⟩
  step as ⟨r, er⟩
  rw [er, hj, e]

theorem Code.roomOf_cons (s : Bytes) (p : List Bytes) : roomOf (s :: p) = s.length + 9 + roomOf p := by simp [roomOf]
theorem Code.roomOf_append (p q : List Bytes) : roomOf (p ++ q) = roomOf p + roomOf q := by simp [roomOf]
theorem Code.encode_le_room {p : List Bytes} (h : ShortParts p) : (encode p).length ≤ roomOf p := by
  induction p with
  | nil => simp
  | cons s p ih =>
    have := digits_le (x := 8 * s.length) (by have := (short_cons.1 h).1; omega)
    have := ih (short_cons.1 h).2
    rw [encode_cons, roomOf_cons, List.length_append, one_length]; omega
theorem Code.short_of_room {p : List Bytes} (h : roomOf p < 2 ^ 61) : ShortParts p := by
  induction p with
  | nil => exact short_nil
  | cons s p ih => rw [roomOf_cons] at h; exact short_cons.2 ⟨by omega, ih (by omega)⟩
theorem Code.parts_drop {p : List (Slice U8)} {k : ℕ} (h : k < p.length) :
    (parts p).drop k = Rust.bytes p[k].val :: (parts p).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa [parts] using h)]; simp [parts]
theorem Code.parts_done {p : List (Slice U8)} {k : ℕ} (h : p.length ≤ k) : (parts p).drop k = [] :=
  List.drop_eq_nil_of_le (by simpa [parts] using h)
theorem Code.room_spec (p : Slice (Slice U8)) (first : Usize) (h : roomOf ((parts p.val).drop first.val) ≤ Usize.max) :
    hash.room_for p first ⦃ r => r.val = roomOf ((parts p.val).drop first.val) ⦄ := by
  rw [hash.room_for]
  split
  · next lt =>
    have lt' : first.val < p.val.length := by scalar_tac
    rw [parts_drop lt', roomOf_cons, Rust.bytes_length] at h ⊢
    step as ⟨s, es⟩
    subst es
    step as ⟨_, _⟩
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    refine spec_bind (room_spec p j (by rw [hj]; omega)) fun k hk => ?_
    rw [hj] at hk
    step as ⟨r, er⟩
    scalar_tac
  · next ge => rw [parts_done (by scalar_tac)]; exact (spec_ok _).2 rfl
termination_by p.val.length - first.val
decreasing_by scalar_tac
theorem Code.append_spec (out : alloc.vec.Vec U8) (p : Slice (Slice U8)) (first : Usize) (hs : ShortParts ((parts p.val).drop first.val))
    (h : out.val.length + roomOf ((parts p.val).drop first.val) ≤ Usize.max) :
    hash.append out p first ⦃ r => Rust.bytes (alloc.vec.Vec.val r) = Rust.bytes out.val ++ encode ((parts p.val).drop first.val) ⦄ := by
  rw [hash.append]
  split
  · next lt =>
    have lt' : first.val < p.val.length := by scalar_tac
    rw [parts_drop lt'] at h hs ⊢
    rw [roomOf_cons, Rust.bytes_length] at h
    obtain ⟨h1, h2⟩ := short_cons.1 hs
    rw [Rust.bytes_length] at h1
    step as ⟨s, es⟩
    subst es
    step as ⟨_, _⟩
    step as ⟨v, ev⟩
    have lv : v.val.length ≤ 9 := by
      have := digits_le (x := 8 * p.val[first.val].val.length) (by omega)
      have := congrArg List.length ev
      simp only [Rust.bytes_length, leftEncode_length, Slice.len_val, Slice.length] at this
      omega
    refine spec_bind (secret_extend_spec _ _ (by rw [deref_val]; omega)) fun o1 e1 => ?_
    step as ⟨s, es⟩
    subst es
    step as ⟨_, _⟩
    refine spec_bind (secret_extend_spec _ _ (by rw [e1, List.length_append, deref_val]; omega)) fun o2 e2 => ?_
    step as ⟨j, hj⟩
    refine spec_mono (append_spec o2 p j (by rwa [hj])
      (by rw [hj, e2, e1]; simp only [List.length_append, deref_val]; omega)) fun r er => ?_
    rw [er, hj, e2, e1, encode_cons, one]
    simp [ev]
  · next ge => rw [parts_done (by scalar_tac)]; simp
termination_by p.val.length - first.val
decreasing_by scalar_tac
/-- encode gives the protocol's encoding of the parts. -/
theorem encode_spec' (p : Slice (Slice U8)) (hs : ShortParts (parts p.val)) (h : roomOf (parts p.val) ≤ Usize.max) :
    hash.encode p ⦃ r => Rust.bytes (alloc.vec.Vec.val r) = encode (parts p.val) ⦄ := by
  unfold hash.encode
  refine spec_bind (room_spec p 0#usize h) fun i _ => ?_
  simp only [secret_new, bind_tc_ok]
  exact spec_mono (append_spec _ p 0#usize hs (by simpa using h)) fun r er => by simpa using er
@[step] theorem encode_spec (p : Slice (Slice U8)) (h : roomOf (parts p.val) < 2 ^ 32) :
    hash.encode p ⦃ r => Rust.bytes (alloc.vec.Vec.val r) = encode (parts p.val) ⦄ :=
  encode_spec' p (short_of_room (by omega)) (by have := usize_big; omega)
/-- The same for owned parts. -/
theorem encode_owned_spec' (p : Slice (alloc.vec.Vec U8)) (hs : ShortParts (owned p.val)) (h : roomOf (owned p.val) ≤ Usize.max) :
    hash.encode_owned p ⦃ r => Rust.bytes (alloc.vec.Vec.val r) = encode (owned p.val) ⦄ := by
  unfold hash.encode_owned hash.encode_owned_loop
  simp only [secret_new, bind_tc_ok]
  refine Turns.span_loop _ (fun k (x : alloc.vec.Vec U8) => Rust.bytes x.val = encode ((owned p.val).take k)) _ _ _ _ (Nat.zero_le _) rfl ?_ ?_
  · intro i it it' x hi e hx
    have hi' : i.val < p.val.length := hi
    have hk : i.val < (owned p.val).length := by simpa [owned] using hi'
    have ek : (owned p.val)[i.val] = Rust.bytes p.val[i.val].val := by simp [owned]
    have h1 := hs _ (List.getElem_mem hk)
    have h2 : (encode ((owned p.val).take (i.val + 1))).length ≤ Usize.max := by
      have a := encode_le_room hs
      rw [← List.take_append_drop (i.val + 1) (owned p.val), encode_append, List.length_append, List.take_append_drop] at a
      omega
    rw [List.take_succ_eq_append_getElem hk, encode_snoc, ← hx, ek] at h2 ⊢
    rw [ek, Rust.bytes_length] at h1
    simp only [List.length_append, one_length, Rust.bytes_length] at h2
    simp only [hash.encode_owned_loop.body, e, bind_tc_ok]
    step as ⟨s, es⟩
    subst es
    step as ⟨v, ev⟩
    have lv := congrArg List.length ev
    simp only [Rust.bytes_length, leftEncode_length, vec_len_val] at lv
    refine spec_bind (secret_extend_spec _ _ (by rw [deref_val]; omega)) fun o1 e1 => ?_
    step as ⟨s, es⟩
    subst es
    refine spec_bind (secret_extend_spec _ _ (by rw [e1, List.length_append, deref_val, deref_val]; omega)) fun o2 e2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e2, e1, one]
    simp [ev]
  · intro it it' x e hx
    simp only [hash.encode_owned_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [owned])] at hx⟩
@[step] theorem encode_owned_spec (p : Slice (alloc.vec.Vec U8)) (h : roomOf (owned p.val) < 2 ^ 32) :
    hash.encode_owned p ⦃ r => Rust.bytes (alloc.vec.Vec.val r) = encode (owned p.val) ⦄ :=
  encode_owned_spec' p (short_of_room (by omega)) (by have := usize_big; omega)
end Refine.Moulin
