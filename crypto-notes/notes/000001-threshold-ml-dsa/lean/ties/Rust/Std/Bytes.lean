import Aeneas
import Common.Basic
import Mathlib.Data.Nat.Digits.Defs
/-! # Rust's bytes and words as plain values

A vector, a slice or an array is read through its list val. Specifications speak of Bytes, of numbers, of integers and
of residues, and these readings join the two sides. -/
namespace Rust
open Aeneas Aeneas.Std Result Aeneas.Std.WP
open Common (Bytes)

/-! ## Bytes -/
def byte (x : U8) : Fin 256 := ⟨x.val, by scalar_tac⟩
def unbyte (b : Fin 256) : U8 := ⟨BitVec.ofFin b⟩
/-- Rust's bytes as the specification's. -/
def bytes (l : List U8) : Bytes := l.map byte
def unbytes (l : Bytes) : List U8 := l.map unbyte
/-- The first n bytes, with zeros where there are fewer. It reads a digest, a seed or a key. -/
def fix (n : ℕ) (x : Bytes) : Fin n → Fin 256 := fun i => x.getD i 0
def fixed (n : ℕ) (l : List U8) : Fin n → Fin 256 := fix n (bytes l)
/-- An array of N bytes. -/
def arr (N : Usize) (f : Fin N.val → Fin 256) : Array U8 N := .from (unbytes (.ofFn f)) (by simp [unbytes])
/-- The parts of a hash input. -/
def parts (p : List (Slice U8)) : List Bytes := p.map fun s => bytes s.val
def owned (p : List (alloc.vec.Vec U8)) : List Bytes := p.map fun s => bytes s.val

/-! ## Numbers -/
/-- Unsigned words as numbers, and signed words as integers. -/
def nats {ty : UScalarTy} (l : List (UScalar ty)) : List ℕ := l.map (·.val)
def ints {ty : IScalarTy} (l : List (IScalar ty)) : List ℤ := l.map (·.val)
/-- The words l hold the n values x below the modulus m, each as its residue in [0, m). -/
def Below {ty : UScalarTy} (m : ℕ) {n : ℕ} (l : List (UScalar ty)) (x : Fin n → ZMod m) : Prop :=
  nats l = List.ofFn fun i => (x i).val
/-- The words l hold the n integers x. -/
def IntsAre {ty : IScalarTy} {n : ℕ} (l : List (IScalar ty)) (x : Fin n → ℤ) : Prop := ints l = List.ofFn x
/-- A vector of words from numbers. It fails unless each number and the length fit. -/
def words (ty : UScalarTy) (l : List ℕ) : Result (alloc.vec.Vec (UScalar ty)) :=
  if h : l.length ≤ Usize.max ∧ ∀ x ∈ l, x < 2 ^ ty.numBits then
    .ok (.from (l.map fun x => ⟨BitVec.ofNat _ x⟩) (by simpa using h.1)) else .fail .panic
/-- A vector of bytes. It fails unless the length fits. -/
def vec (l : Bytes) : Result (alloc.vec.Vec U8) :=
  if h : l.length ≤ Usize.max then .ok (.from (unbytes l) (by simpa [unbytes] using h)) else .fail .panic

/-! ## Facts -/
@[simp] theorem byte_val (x : U8) : (byte x).val = x.val := rfl
@[simp] theorem unbyte_val (b : Fin 256) : (unbyte b).val = b.val := rfl
@[simp] theorem byte_unbyte (b : Fin 256) : byte (unbyte b) = b := rfl
@[simp] theorem unbyte_byte (x : U8) : unbyte (byte x) = x := rfl
theorem byte_injective : Function.Injective byte := fun a b h => by rw [← unbyte_byte a, h, unbyte_byte]
@[simp] theorem bytes_unbytes (l : Bytes) : bytes (unbytes l) = l := by simp [bytes, unbytes, Function.comp_def]
@[simp] theorem unbytes_bytes (l : List U8) : unbytes (bytes l) = l := by simp [bytes, unbytes, Function.comp_def]
theorem bytes_injective : Function.Injective bytes := fun a b h => by rw [← unbytes_bytes a, h, unbytes_bytes]
@[simp] theorem bytes_inj {a b : List U8} : bytes a = bytes b ↔ a = b := bytes_injective.eq_iff
@[simp] theorem bytes_length (l : List U8) : (bytes l).length = l.length := by simp [bytes]
@[simp] theorem unbytes_length (l : Bytes) : (unbytes l).length = l.length := by simp [unbytes]
@[simp] theorem bytes_nil : bytes [] = [] := rfl
@[simp] theorem bytes_cons (x : U8) (l : List U8) : bytes (x :: l) = byte x :: bytes l := rfl
@[simp] theorem bytes_append (a b : List U8) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]
theorem bytes_take (n : ℕ) (l : List U8) : bytes (l.take n) = (bytes l).take n := by simp [bytes, List.map_take]
theorem bytes_drop (n : ℕ) (l : List U8) : bytes (l.drop n) = (bytes l).drop n := by simp [bytes, List.map_drop]
theorem ofFn_fix (n : ℕ) (x : Bytes) (h : x.length = n) : List.ofFn (fix n x) = x := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [fix, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem ofFn_fixed (n : ℕ) (l : List U8) (h : l.length = n) : List.ofFn (fixed n l) = bytes l := ofFn_fix n _ (by simpa)
@[simp] theorem fix_ofFn {n : ℕ} (f : Fin n → Fin 256) : fix n (List.ofFn f) = f :=
  List.ofFn_injective (ofFn_fix n _ (by simp))
@[simp] theorem bytes_arr (N : Usize) (f : Fin N.val → Fin 256) : bytes (arr N f).val = .ofFn f := by simp [arr]
@[simp] theorem fixed_arr (N : Usize) (f : Fin N.val → Fin 256) : fixed N.val (arr N f).val = f := by simp [fixed]
theorem fixed_inj {n : ℕ} {a b : List U8} (ha : a.length = n) (hb : b.length = n) : fixed n a = fixed n b ↔ a = b :=
  ⟨fun h => bytes_injective (by rw [← ofFn_fixed n a ha, ← ofFn_fixed n b hb, h]), fun h => h ▸ rfl⟩
@[simp] theorem nats_length {ty} (l : List (UScalar ty)) : (nats l).length = l.length := by simp [nats]
@[simp] theorem ints_length {ty} (l : List (IScalar ty)) : (ints l).length = l.length := by simp [ints]
@[simp] theorem nats_append {ty} (a b : List (UScalar ty)) : nats (a ++ b) = nats a ++ nats b := by simp [nats]
theorem Below.length {ty m n} {l : List (UScalar ty)} {x : Fin n → ZMod m} (h : Below m l x) : l.length = n := by
  simpa using congrArg List.length h
theorem IntsAre.length {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : IntsAre l x) : l.length = n := by
  simpa using congrArg List.length h
theorem words_spec (ty : UScalarTy) (l : List ℕ) (h : l.length ≤ Usize.max) (hx : ∀ x ∈ l, x < 2 ^ ty.numBits) :
    words ty l ⦃ v => nats v.val = l ⦄ := by
  rw [words, dif_pos ⟨h, hx⟩]
  simp only [WP.spec_ok, nats, alloc.vec.Vec.from_val]
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hm => by
    show (BitVec.ofNat _ x).toNat = x
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx x hm)]
theorem vec_spec (l : Bytes) (h : l.length ≤ Usize.max) : vec l ⦃ v => bytes v.val = l ⦄ := by
  rw [vec, dif_pos h]
  simp only [WP.spec_ok, alloc.vec.Vec.from_val]
  exact bytes_unbytes l

theorem bytes_getD {l : List U8} {i : ℕ} (h : i < l.length) : ((bytes l).getD i 0).val = l[i].val := by
  simp [bytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-! ## Little-endian numbers -/
/-- The number that bytes hold, least significant byte first. -/
def number (x : Bytes) : ℕ := Nat.ofDigits 256 (x.map Fin.val)
/-- The n low bytes of k, least significant byte first. -/
def le (n k : ℕ) : Bytes := (List.range n).map fun i => .ofNat 256 (k / 256 ^ i)
@[simp] theorem le_length (n k : ℕ) : (le n k).length = n := by simp [le]
theorem le_succ (n k : ℕ) : le (n + 1) k = Fin.ofNat 256 k :: le n (k / 256) := by
  simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Nat.succ_eq_add_one, pow_succ', Nat.div_div_eq_div_mul]
theorem number_cons (a : Fin 256) (x : Bytes) : number (a :: x) = a.val + 256 * number x := by
  simp [number, Nat.ofDigits_cons]
theorem number_lt (x : Bytes) : number x < 256 ^ x.length := by
  induction x with
  | nil => simp [number]
  | cons a x ih => rw [number_cons, List.length_cons, pow_succ']; have := a.isLt; omega
theorem number_le (n k : ℕ) : number (le n k) = k % 256 ^ n := by
  induction n generalizing k with
  | zero => simp [le, number, Nat.mod_one]
  | succ n ih => rw [le_succ, number_cons, ih, pow_succ', Nat.mod_mul]; rfl
theorem fromLE_toNat (l : List U8) : (BitVec.fromLEBytes (l.map U8.bv)).toNat = number (bytes l) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hF := number_lt (bytes l)
    rw [bytes_length, show 256 = 2 ^ 8 by norm_num, ← pow_mul] at hF
    have hb : b.bv.toNat < 2 ^ 8 := b.bv.isLt
    rw [List.map_cons, BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, ih, bytes_cons, number_cons]
    simp only [List.length_cons, List.length_map]
    have p : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 2 ^ 8 := by rw [← pow_add]; rfl
    have q : 0 < 2 ^ (8 * l.length) := by positivity
    rw [Nat.mod_eq_of_lt (by rw [p]; nlinarith), Nat.mod_eq_of_lt (a := number _) (by rw [p]; nlinarith),
      Nat.mod_eq_of_lt (by rw [p, Nat.shiftLeft_eq]; nlinarith), Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt hb, Nat.add_comm]
    rfl
theorem toLE_bytes (n : ℕ) (x : BitVec (8 * n)) : bytes (x.toLEBytes.map (@UScalar.mk .U8)) = le n x.toNat := by
  induction n with
  | zero => unfold BitVec.toLEBytes; simp [le]
  | succ n ih =>
    unfold BitVec.toLEBytes
    rw [if_pos (by omega), List.map_cons, bytes_cons, le_succ]
    have hx := x.isLt
    refine List.cons_eq_cons.2 ⟨Fin.ext (by simp [byte, UScalar.val]), ?_⟩
    have := ih ((x >>> 8).setWidth (8 * n))
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt
      (by rw [Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add]; exact hx)] at this
    exact this
theorem u16_from_le (a : Array U8 2#usize) : (core.num.U16.from_le_bytes a).val = number (bytes a.val) := fromLE_toNat a.val
theorem u32_from_le (a : Array U8 4#usize) : (core.num.U32.from_le_bytes a).val = number (bytes a.val) := fromLE_toNat a.val
theorem u64_from_le (a : Array U8 8#usize) : (core.num.U64.from_le_bytes a).val = number (bytes a.val) := fromLE_toNat a.val
theorem u128_from_le (a : Array U8 16#usize) : (core.num.U128.from_le_bytes a).val = number (bytes a.val) := fromLE_toNat a.val
theorem u16_to_le (x : U16) : bytes (core.num.U16.to_le_bytes x).val = le 2 x.val := by
  simpa [core.num.U16.to_le_bytes] using toLE_bytes 2 x.bv
theorem u32_to_le (x : U32) : bytes (core.num.U32.to_le_bytes x).val = le 4 x.val := by
  simpa [core.num.U32.to_le_bytes] using toLE_bytes 4 x.bv
theorem u64_to_le (x : U64) : bytes (core.num.U64.to_le_bytes x).val = le 8 x.val := by
  simpa [core.num.U64.to_le_bytes] using toLE_bytes 8 x.bv
theorem le_one (x : U8) : le 1 x.val = [byte x] := by
  rw [le_succ]; simp only [le, List.range_zero, List.map_nil, List.cons.injEq, and_true]
  exact Fin.ext (Nat.mod_eq_of_lt (byte x).isLt)
theorem number_zeros (x : Bytes) (n : ℕ) : number (x ++ List.replicate n 0) = number x := by
  induction x with
  | nil => induction n with
    | zero => rfl
    | succ n ih => rw [List.nil_append] at ih ⊢; rw [List.replicate_succ, number_cons, ih]; rfl
  | cons a x ih => simp [number_cons, ih]
theorem number_one (x : U8) : number [byte x] = x.val := by simp [number]

end Rust
