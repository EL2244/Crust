import Refine.NilasRoot.Statement
import Refine.Nilas.Proof.Strings
/-! # The X.509 writer: tags, names and extensions, as the model writes them -/
namespace Refine.NilasRoot
open Aeneas Aeneas.Std Result ControlFlow Common Rust nilas nilas_root Refine.Nilas Classical
local notation "mTlv" => _root_.NilasRoot.X509.tlv
local notation "mAlgorithm" => _root_.NilasRoot.X509.algorithm
local notation "mBits" => _root_.NilasRoot.X509.bits
local notation "mHexDigit" => _root_.NilasRoot.X509.hexDigit
local notation "mHex" => _root_.NilasRoot.X509.hex
local notation "mName" => _root_.NilasRoot.X509.name
local notation "mExtension" => _root_.NilasRoot.X509.extension
local notation "mTwoDigits" => _root_.NilasRoot.X509.twoDigits
local notation "mByte" => _root_.NilasRoot.X509.byte

@[simp] theorem mbyte_zero : _root_.NilasRoot.X509.byte 0 = 0 := rfl
@[simp] theorem mbyte_one : _root_.NilasRoot.X509.byte 1 = 1 := rfl
theorem big : 4294967295 ≤ Usize.max := usize_big
theorem byte_eq (x : U8) : byte x = mByte x.val := Fin.ext (Nat.mod_eq_of_lt (byte x).isLt).symm
theorem cast_byte {ty : UScalarTy} (x : UScalar ty) : byte (UScalar.cast .U8 x) = mByte x.val := by
  have := byte_cast x
  rw [Refine.Nilas.le_one] at this
  exact List.head_eq_of_cons_eq this

@[step] theorem push_bytes (v : alloc.vec.Vec U8) (x : U8) (h : v.val.length + 1 ≤ Usize.max) :
    alloc.vec.Vec.push v x ⦃ r => bytes r.val = bytes v.val ++ [byte x] ∧ r.val.length = v.val.length + 1 ⦄ := by
  step as ⟨r, hr⟩
  simp [hr]
@[step] theorem extend_bytes (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r =>
      bytes r.val = bytes v.val ++ bytes s.val ∧ r.val.length = v.val.length + s.val.length ⦄ := by
  step as ⟨r, hr⟩
  simp [hr]
theorem new_val : (alloc.vec.Vec.new U8).val = [] := by simp

@[step] theorem tlv_spec (tag : U8) (v : Slice U8) (h : v.val.length + 4 ≤ Usize.max) :
    x509.tlv tag v ⦃ r => bytes r.val = mTlv (byte tag) (bytes v.val) ∧ r.val.length ≤ v.val.length + 4 ∧
      (v.val.length < 128 → r.val.length = v.val.length + 2) ⦄ := by
  have := big
  unfold x509.tlv
  step as ⟨o, ho, lo⟩
  replace lo : o.val.length = 1 := by simpa using lo
  split
  · have c : 256 ≤ v.val.length := by scalar_tac
    step*
    · rcases System.Platform.numBits_eq with e | e <;> simp [e]
    refine ⟨?_, by scalar_tac, by omega⟩
    simp [*, _root_.NilasRoot.X509.tlv, cast_byte, Nat.shiftRight_eq_div_pow]
    decide
  have c : ¬ 256 ≤ v.val.length := by scalar_tac
  split
  · have c : 128 ≤ v.val.length := by scalar_tac
    step*
    refine ⟨?_, by scalar_tac, by omega⟩
    simp [*, _root_.NilasRoot.X509.tlv, cast_byte]; rfl
  · have c : ¬ 128 ≤ v.val.length := by scalar_tac
    step*
    refine ⟨?_, by scalar_tac, by scalar_tac⟩
    simp [*, _root_.NilasRoot.X509.tlv, cast_byte]

@[step] theorem pair_spec (a b : Slice U8) (h : a.val.length + b.val.length ≤ Usize.max) :
    x509.pair a b ⦃ r => bytes r.val = bytes a.val ++ bytes b.val ∧ r.val.length = a.val.length + b.val.length ⦄ := by
  unfold x509.pair
  step*

/-- The last arc of the algorithm of a parameter set. -/
def lastArc : mldsa.params.Set → Fin 256 | .MlDsa44 => 17 | .MlDsa65 => 18 | .MlDsa87 => 19
@[step] theorem algorithm_spec (s : mldsa.params.Set) :
    x509.algorithm s ⦃ r => bytes r.val = mAlgorithm (lastArc s) ∧ r.val.length = 13 ⦄ := by
  have := big
  unfold x509.algorithm x509.SEQUENCE
  cases s <;> step* <;> refine ⟨?_, by scalar_tac⟩ <;> simp [*, _root_.NilasRoot.X509.algorithm, lastArc] <;> rfl

@[step] theorem bits_spec (d : Slice U8) (h : d.val.length + 5 ≤ Usize.max) :
    x509.bits d ⦃ r => bytes r.val = mBits (bytes d.val) ∧ r.val.length ≤ d.val.length + 5 ⦄ := by
  unfold x509.bits x509.BIT_STRING
  step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  refine ⟨?_, by scalar_tac⟩
  simp [*, _root_.NilasRoot.X509.bits]; rfl

@[step] theorem hex_digit_spec (x : U8) (h : x.val < 16) : x509.hex_digit x ⦃ r => byte r = mHexDigit x.val ⦄ := by
  unfold x509.hex_digit _root_.NilasRoot.X509.hexDigit
  split <;> step* <;> rw [byte_eq] <;> congr 1 <;> split_ifs <;> scalar_tac

@[step] theorem two_digits_spec (out : alloc.vec.Vec U8) (x : U64) (h : x.val < 100) (hl : out.val.length + 2 ≤ Usize.max) :
    x509.two_digits out x ⦃ r => bytes r.val = bytes out.val ++ mTwoDigits x.val ∧ r.val.length = out.val.length + 2 ⦄ := by
  unfold x509.two_digits
  step*
  have e1 : i1.val = x.val / 10 := by scalar_tac
  have e4 : i4.val = x.val % 10 := by scalar_tac
  refine ⟨?_, by omega⟩
  rw [r_post, out1_post, byte_eq, byte_eq, i2_post, i5_post, e1, e4]; simp [_root_.NilasRoot.X509.twoDigits]

@[step] theorem extension_spec (arc : U8) (critical : Bool) (v : Slice U8) (h : v.val.length + 20 ≤ Usize.max) :
    x509.extension arc critical v ⦃ r => bytes r.val = mExtension (byte arc) critical (bytes v.val) ∧
      r.val.length ≤ v.val.length + 16 ⦄ := by
  have := big
  unfold x509.extension x509.OCTET_STRING x509.SEQUENCE x509.BOOLEAN
  step as ⟨s, hs⟩
  step as ⟨o, ho, lo⟩
  split <;> step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  all_goals refine ⟨?_, by scalar_tac⟩
  all_goals simp [*, _root_.NilasRoot.X509.extension, _root_.NilasRoot.X509.tlv]
  all_goals decide

theorem name_loop_spec (d : Slice U8) (h : 2 * d.val.length ≤ Usize.max) :
    x509.name_loop ⟨0#usize, d.len⟩ d (alloc.vec.Vec.new U8) ⦃ r => r.val.length = 2 * d.val.length ∧
      bytes r.val = mHex (bytes d.val) ⦄ := by
  unfold x509.name_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = 2 * k ∧ bytes x.val = mHex ((bytes d.val).take k))
    _ _ _ _ (by simp) (by simp [_root_.NilasRoot.X509.hex]) ?_ ?_
  · intro i it it' x hi e ⟨hx, hb⟩
    unfold x509.name_loop.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < d.val.length := by simpa using hi
    step as ⟨u, hu⟩
    step as ⟨u1, h1, _⟩
    have e1 : u1.val = u.val / 16 := by rw [h1, Nat.shiftRight_eq_div_pow]
    have b1 : u1.val < 16 := by scalar_tac
    step as ⟨u2, h2⟩
    step as ⟨y, hy, ly⟩
    step as ⟨w, hw⟩
    step as ⟨w1, h3, _⟩
    have e3 : w1.val = w.val % 16 := by rw [h3, UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
    have b3 : w1.val < 16 := by omega
    step as ⟨w2, h4⟩
    step as ⟨z, hz, lz⟩
    refine ⟨z, rfl, by omega, ?_⟩
    rw [List.take_add_one, _root_.NilasRoot.X509.hex, List.flatMap_append, hz, hy, hb, h2, h4, e1, e3, hu, hw, _root_.NilasRoot.X509.hex]
    simp [bytes, hi']
  · intro it it' x e ⟨hx, hb⟩
    unfold x509.name_loop.body
    simp only [e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨x, rfl, by simpa using hx, ?_⟩
    rw [hb, List.take_of_length_le (by simp)]

/-- One part of a Name, as the crate writes it. -/
def mPart (arc : Fin 256) (text : Bytes) : Bytes := mTlv 0x31 (mTlv 0x30 ([0x06, 0x03, 0x55, 0x04, arc] ++ mTlv 0x13 text))
/-- The subject: a unit, if there is one, and then the data in hexadecimal digits. -/
def mSubject (unit data : Bytes) : Bytes := mTlv 0x30 ((if unit = [] then [] else mPart 11 unit) ++ mPart 46 (mHex data))
theorem mSubject_nil (d : Bytes) : mSubject [] d = mName d := by simp [mSubject, mPart, _root_.NilasRoot.X509.name]

@[step] theorem part_spec (arc : U8) (text : Slice U8) (h : text.val.length ≤ 200) :
    x509.part arc text ⦃ r => bytes r.val = mPart (byte arc) (bytes text.val) ∧ r.val.length ≤ text.val.length + 17 ⦄ := by
  have := big
  unfold x509.part x509.SEQUENCE x509.SET x509.PRINTABLE_STRING
  step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  refine ⟨?_, by scalar_tac⟩
  simp [*, mPart, _root_.NilasRoot.X509.tlv]
  decide

@[step] theorem name_spec (u d : Slice U8) (hu : u.val.length ≤ 16) (h : d.val.length ≤ 64) :
    x509.name u d ⦃ r => bytes r.val = mSubject (bytes u.val) (bytes d.val) ∧
      r.val.length ≤ 2 * d.val.length + u.val.length + 40 ⦄ := by
  have := big
  unfold x509.name x509.SEQUENCE x509.UNIT x509.DN_QUALIFIER
  step with name_loop_spec as ⟨g, lg, hg⟩
  step as ⟨b, hb⟩
  apply WP.spec_bind (Pₘ := fun first : alloc.vec.Vec U8 =>
    bytes first.val = (if bytes u.val = [] then [] else mPart 11 (bytes u.val)) ∧ first.val.length ≤ u.val.length + 17)
  · split
    · have e : u.val = [] := by simpa [hb] using ‹b = true›
      exact (WP.spec_ok _).2 ⟨by simp [e], by simp⟩
    · have e : u.val ≠ [] := by simpa [hb] using ‹¬ b = true›
      refine WP.spec_mono (part_spec 11#u8 u (by omega)) fun r hr => ⟨?_, hr.2⟩
      rw [if_neg (by simpa [bytes] using e), hr.1]; rfl
  intro first ⟨hf, lf⟩
  step*
  all_goals try simp only [deref_val] at *
  all_goals try (show _ ≤ _; scalar_tac)
  refine ⟨?_, by scalar_tac⟩
  simp only [*, mSubject, byte_eq]
  rfl

end Refine.NilasRoot
