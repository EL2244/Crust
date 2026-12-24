import Proof.Twin.DsaBounds
import Spec.Real
import Proof.Twin.Fips202
import Proof.Twin.Fips204
/-!
# Packing as arithmetic

A packed polynomial is the number `join c fields` = Σ fieldᵢ·2^(c·i), written in bytes or in words.
-/
namespace PQ.Math.Dsa
open PQ.Spec PQ.Spec.Dsa PQ.Spec.Keccak

/-- The number whose digits to the base 2^c are l. -/
def join (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x + 2 ^ c * join c l

/-- Digit i of x to the base 2^c. -/
def digit (c x i : Nat) : Nat := x / 2 ^ (c * i) % 2 ^ c

def digits (c x k : Nat) : List Nat := (List.range k).map (digit c x)

theorem digit_lt (c x i : Nat) : digit c x i < 2 ^ c := Nat.mod_lt _ (Nat.two_pow_pos c)

theorem digit_succ (c x i : Nat) : digit c x (i + 1) = digit c (x / 2 ^ c) i := by
  rw [digit, digit, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm c]

theorem digits_succ (c x k : Nat) : digits c x (k + 1) = x % 2 ^ c :: digits c (x / 2 ^ c) k := by
  simp only [digits, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp [digit]
  · exact List.map_congr_left fun i _ => digit_succ c x i

@[simp] theorem length_digits (c x k : Nat) : (digits c x k).length = k := by simp [digits]

theorem join_digits (c : Nat) : ∀ k x, join c (digits c x k) = x % 2 ^ (c * k)
  | 0, x => by simp [digits, join, Nat.mod_one]
  | k + 1, x => by
    rw [digits_succ, join, join_digits c k, Nat.mul_succ, Nat.add_comm (c * k), Nat.pow_add, Nat.mod_mul]

theorem join_append (c : Nat) : ∀ a b : List Nat, join c (a ++ b) = join c a + 2 ^ (c * a.length) * join c b
  | [], b => by simp [join]
  | x :: a, b => by
    rw [List.cons_append, join, join, join_append c a b, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_add,
      Nat.add_assoc, Nat.mul_comm (2 ^ (c * a.length)) (2 ^ c), Nat.mul_assoc]

theorem join_lt {c : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x < 2 ^ c) → join c l < 2 ^ (c * l.length)
  | [], _ => by simp [join]
  | x :: l, h => by
    have a := h x (List.mem_cons_self ..)
    have b : join c l + 1 ≤ _ := join_lt fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := Nat.mul_le_mul_left (2 ^ c) b
    rw [join, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2 ^ c)]
    rw [Nat.mul_add] at this; omega

theorem digit_join {c : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, x < 2 ^ c) → ∀ i, digit c (join c l) i = l.getD i 0
  | [], _, i => by simp [join, digit]
  | x :: l, h, 0 => by
    simp [join, digit, Nat.mod_eq_of_lt (h x (List.mem_cons_self ..))]
  | x :: l, h, i + 1 => by
    rw [digit_succ, join, Nat.add_mul_div_left _ _ (Nat.two_pow_pos c), Nat.div_eq_of_lt (h x (List.mem_cons_self ..)),
      Nat.zero_add, digit_join fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rfl

theorem digits_join {c : Nat} {l : List Nat} (h : ∀ x ∈ l, x < 2 ^ c) : digits c (join c l) l.length = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [digits, digit_join h, h2]

theorem join_take_drop {c : Nat} {l : List Nat} (h : ∀ x ∈ l, x < 2 ^ c) (n : Nat) :
    join c (l.take n) = join c l % 2 ^ (c * n) ∧ join c (l.drop n) = join c l / 2 ^ (c * n) := by
  by_cases hn : n ≤ l.length
  · have e := join_append c (l.take n) (l.drop n)
    have b : join c (l.take n) < _ := join_lt fun x hx => h x (List.mem_of_mem_take hx)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at e
    rw [List.length_take, Nat.min_eq_left hn] at b
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt b,
      Nat.zero_add]
    exact ⟨rfl, rfl⟩
  · have b : join c l < 2 ^ (c * n) := Nat.lt_of_lt_of_le (join_lt h)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left c (by omega)))
    rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), Nat.mod_eq_of_lt b, Nat.div_eq_of_lt b]
    exact ⟨rfl, rfl⟩

/-! ## The conversions of section 7.1 -/

theorem integerToBits_eq : ∀ α x, integerToBits x α = digits 1 x α
  | 0, _ => rfl
  | α + 1, x => by rw [integerToBits, digits_succ, integerToBits_eq α]

theorem bitsToInteger_eq : ∀ y, bitsToInteger y = join 1 y
  | [] => rfl
  | b :: y => by rw [join, ← bitsToInteger_eq y, Nat.add_comm]; rfl

theorem integerToBytes_eq : ∀ α x, integerToBytes x α = (digits 8 x α).map (BitVec.ofNat 8)
  | 0, _ => rfl
  | α + 1, x => by rw [integerToBytes, digits_succ, integerToBytes_eq α]; rfl

@[simp] theorem length_integerToBytes (x α : Nat) : (integerToBytes x α).length = α := by simp [integerToBytes_eq]

theorem little_eq : ∀ b : List Byte, little b = join 8 (b.map (·.toNat))
  | [] => rfl
  | x :: b => by rw [List.map_cons, join, ← little_eq b]; rfl

theorem little_lt (b : List Byte) : little b < 2 ^ (8 * b.length) := by
  rw [little_eq, ← List.length_map (f := BitVec.toNat)]
  exact join_lt fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt

theorem little_integerToBytes (x α : Nat) : little (integerToBytes x α) = x % 2 ^ (8 * α) := by
  rw [little_eq, integerToBytes_eq, List.map_map, ← join_digits]
  congr 1
  conv => rhs; rw [← List.map_id (digits 8 x α)]
  refine List.map_congr_left fun y hy => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
  exact Nat.mod_eq_of_lt (digit_lt ..)

theorem integerToBytes_little (b : List Byte) : integerToBytes (little b) b.length = b := by
  have := digits_join (c := 8) (l := b.map (·.toNat)) fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt
  rw [List.length_map] at this
  rw [integerToBytes_eq, little_eq, this, List.map_map]
  conv => rhs; rw [← List.map_id b]
  exact List.map_congr_left fun y _ => by simp

/-- Byte strings of one length are equal if their numbers are. -/
theorem eq_of_little {a b : List Byte} (hl : a.length = b.length) (h : little a = little b) : a = b := by
  rw [← integerToBytes_little a, h, hl, integerToBytes_little]

theorem pieces_join {y : List Nat} (c : Nat) (h : ∀ x ∈ y, x < 2 ^ 1) :
    ∀ k, (pieces c k y).map bitsToInteger = digits c (join 1 y) k := by
  intro k
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have := join_take_drop h c
    rw [Nat.one_mul] at this
    rw [pieces, List.map_cons, digits_succ, ih fun x hx => h x (List.mem_of_mem_drop hx), bitsToInteger_eq, this.1, this.2]

theorem join_flatMap {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, join 1 (l.flatMap fun x => integerToBits (f x) c) = join c (l.map fun x => f x % 2 ^ c)
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, join_append, join_flatMap c f l, integerToBits_eq, join_digits, length_digits, Nat.one_mul]; rfl

theorem bits_flatMap {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    ∀ b ∈ l.flatMap fun x => integerToBits (f x) c, b < 2 ^ 1 := by
  intro b hb
  obtain ⟨x, _, hb⟩ := List.mem_flatMap.1 hb
  rw [integerToBits_eq] at hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hb
  exact digit_lt ..

theorem length_bits {α : Type} (c : Nat) (f : α → Nat) :
    ∀ l : List α, (l.flatMap fun x => integerToBits (f x) c).length = c * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, length_bits c f l, integerToBits_eq, length_digits, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

theorem join_bytesToBits (z : List Byte) : join 1 (bytesToBits z) = little z := by
  rw [bytesToBits, join_flatMap, little_eq]
  exact congrArg _ (List.map_congr_left fun b _ => Nat.mod_eq_of_lt b.isLt)

/-- Bit i of a byte string. -/
theorem bytesToBits_getD (z : List Byte) (i : Nat) : (bytesToBits z).getD i 0 = little z / 2 ^ i % 2 := by
  have := digit_join (c := 1) (bits_flatMap 8 BitVec.toNat z) i
  rw [← bytesToBits, join_bytesToBits, digit, Nat.one_mul] at this
  exact this.symm

/-! ## Polynomials -/

theorem at_poly (f : Nat → Int) {j : Nat} (h : j < 256) : (poly f).at j = f j := by
  simp [Poly.at, poly, h]

theorem at_eq (w : Poly) {j : Nat} (h : j < 256) : w.at j = w[j] := by simp [Poly.at, h]

theorem poly_ext {a b : Poly} (h : ∀ j < 256, a.at j = b.at j) : a = b :=
  Vector.ext fun j hj => by rw [← at_eq a hj, ← at_eq b hj, h j hj]

theorem toList_eq (w : Poly) : w.toList = (List.range 256).map w.at := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have : i < 256 := by simpa using h1
  simp [at_eq w this]

theorem pack_eq (c : Nat) (f : Int → Nat) (w : Poly) :
    bitsToBytes (w.toList.flatMap fun x => integerToBits (f x) c) =
      integerToBytes (join c ((List.range 256).map fun i => f (w.at i) % 2 ^ c)) (32 * c) := by
  have := pieces_join 8 (bits_flatMap c f w.toList) (32 * c)
  rw [bitsToBytes, integerToBytes_eq, length_bits, Vector.length_toList, show (c * 256 + 7) / 8 = 32 * c by omega,
    ← join_flatMap c (fun i => f (w.at i)), ← List.flatMap_map (f := w.at) (g := fun x => integerToBits (f x) c), ← toList_eq,
    ← this, List.map_map]
  rfl

/-- Algorithm 16, for fields xᵢ that fit. -/
theorem simpleBitPack_eq {w : Poly} {b : Nat} {x : Nat → Nat} (h : ∀ i < 256, w.at i = x i ∧ x i < 2 ^ bitlen b) :
    simpleBitPack w b = integerToBytes (join (bitlen b) ((List.range 256).map x)) (32 * bitlen b) := by
  rw [simpleBitPack, pack_eq]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have := h i (List.mem_range.1 hi)
  rw [this.1, Int.toNat_natCast, Nat.mod_eq_of_lt this.2]

/-- Algorithm 17, for fields xᵢ = b − wᵢ that fit. -/
theorem bitPack_eq {w : Poly} {a b : Nat} {x : Nat → Nat} (h : ∀ i < 256, b - w.at i = x i ∧ x i < 2 ^ bitlen (a + b)) :
    bitPack w a b = integerToBytes (join (bitlen (a + b)) ((List.range 256).map x)) (32 * bitlen (a + b)) := by
  rw [bitPack, pack_eq]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have := h i (List.mem_range.1 hi)
  rw [this.1, Int.toNat_natCast, Nat.mod_eq_of_lt this.2]

theorem length_simpleBitPack (w : Poly) (b : Nat) : (simpleBitPack w b).length = 32 * bitlen b := by
  rw [simpleBitPack, pack_eq, length_integerToBytes]

theorem length_bitPack (w : Poly) (a b : Nat) : (bitPack w a b).length = 32 * bitlen (a + b) := by
  rw [bitPack, pack_eq, length_integerToBytes]

theorem unpack_eq (c : Nat) (v : List Byte) {i : Nat} (h : i < 256) :
    bitsToInteger ((pieces c 256 (bytesToBits v)).toArray.getD i []) = digit c (little v) i := by
  have e := pieces_join c (bits_flatMap 8 BitVec.toNat v) 256
  rw [← bytesToBits, join_bytesToBits] at e
  have l : (pieces c 256 (bytesToBits v)).length = 256 := by simpa using congrArg List.length e
  have := congrArg (·[i]?) e
  simp only [digits, List.getElem?_map, List.getElem?_range h, Option.map_some,
    List.getElem?_eq_getElem (l.symm ▸ h : i < (pieces c 256 (bytesToBits v)).length), Option.some.injEq] at this
  simpa [l, h] using this

/-- Algorithm 18 -/
theorem simpleBitUnpack_at (v : List Byte) (b : Nat) {i : Nat} (h : i < 256) :
    (simpleBitUnpack v b).at i = digit (bitlen b) (little v) i := by
  rw [simpleBitUnpack, at_poly _ h, unpack_eq _ _ h]

/-- Algorithm 19 -/
theorem bitUnpack_at (v : List Byte) (a b : Nat) {i : Nat} (h : i < 256) :
    (bitUnpack v a b).at i = b - (digit (bitlen (a + b)) (little v) i : Nat) := by
  rw [bitUnpack, at_poly _ h, unpack_eq _ _ h]

theorem simpleBitUnpack_range (v : List Byte) (b : Nat) {i : Nat} (h : i < 256) :
    0 ≤ (simpleBitUnpack v b).at i ∧ (simpleBitUnpack v b).at i < (2 ^ bitlen b : Nat) := by
  have := digit_lt (bitlen b) (little v) i
  rw [simpleBitUnpack_at _ _ h]; omega

theorem bitUnpack_range (v : List Byte) (a b : Nat) {i : Nat} (h : i < 256) :
    (b : Int) - (2 ^ bitlen (a + b) : Nat) < (bitUnpack v a b).at i ∧ (bitUnpack v a b).at i ≤ b := by
  have := digit_lt (bitlen (a + b)) (little v) i
  rw [bitUnpack_at _ _ _ h]; omega

theorem digit_pack {c : Nat} {x : Nat → Nat} (h : ∀ i < 256, x i < 2 ^ c) {i : Nat} (hi : i < 256) :
    digit c (little (integerToBytes (join c ((List.range 256).map x)) (32 * c))) i = x i := by
  have f : ∀ y ∈ (List.range 256).map x, y < 2 ^ c := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy; exact h j (List.mem_range.1 hj)
  have b := join_lt f
  rw [List.length_map, List.length_range] at b
  rw [little_integerToBytes, show 8 * (32 * c) = c * 256 by omega, Nat.mod_eq_of_lt b, digit_join f]
  simp [hi]

theorem simpleBitUnpack_pack {w : Poly} {b : Nat} (h : ∀ i < 256, 0 ≤ w.at i ∧ w.at i < (2 ^ bitlen b : Nat)) :
    simpleBitUnpack (simpleBitPack w b) b = w := by
  have g : ∀ i < 256, w.at i = (w.at i).toNat ∧ (w.at i).toNat < 2 ^ bitlen b := fun i hi => by have := h i hi; omega
  refine poly_ext fun i hi => ?_
  rw [simpleBitUnpack_at _ _ hi, simpleBitPack_eq g, digit_pack (fun i hi => (g i hi).2) hi, ← (g i hi).1]

theorem bitUnpack_pack {w : Poly} {a b : Nat} (h : ∀ i < 256, (b : Int) - (2 ^ bitlen (a + b) : Nat) < w.at i ∧ w.at i ≤ b) :
    bitUnpack (bitPack w a b) a b = w := by
  have g : ∀ i < 256, b - w.at i = ((b : Int) - w.at i).toNat ∧ ((b : Int) - w.at i).toNat < 2 ^ bitlen (a + b) :=
    fun i hi => by have := h i hi; omega
  refine poly_ext fun i hi => ?_
  rw [bitUnpack_at _ _ _ hi, bitPack_eq g, digit_pack (fun i hi => (g i hi).2) hi, ← (g i hi).1]; omega

/-! ## Buffers of 64-bit words -/

/-- The number that a buffer of words holds. -/
def value (ws : List (BitVec 64)) : Nat := join 64 (ws.map (·.toNat))

/-- Its first n bytes (the machine's `bytesOf`). -/
def wordBytes (ws : List (BitVec 64)) (n : Nat) : List Byte :=
  (List.range n).map fun j => BitVec.ofNat 8 ((ws.getD (j / 8) 0).toNat >>> (8 * (j % 8)))

theorem digit_value (ws : List (BitVec 64)) (k : Nat) : digit 64 (value ws) k = (ws.getD k 0).toNat := by
  rw [value, digit_join fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact y.isLt]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ws[k]? <;> rfl

/-- A field of c bits that lies in one word, at bit o of word k. -/
theorem field_value (ws : List (BitVec 64)) {k o c : Nat} (h : o + c ≤ 64) :
    value ws / 2 ^ (64 * k + o) % 2 ^ c = (ws.getD k 0).toNat / 2 ^ o % 2 ^ c := by
  rw [← digit_value, digit, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize value ws / 2 ^ (64 * k) = x
  have : 2 ^ 64 = 2 ^ o * (2 ^ c * 2 ^ (64 - o - c)) := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [this, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem wordBytes_eq (ws : List (BitVec 64)) (n : Nat) : wordBytes ws n = integerToBytes (value ws) n := by
  rw [integerToBytes_eq, wordBytes, digits, List.map_map]
  refine List.map_congr_left fun j _ => BitVec.eq_of_toNat_eq ?_
  have := field_value ws (k := j / 8) (o := 8 * (j % 8)) (c := 8) (by omega)
  rw [show 64 * (j / 8) + 8 * (j % 8) = 8 * j by omega] at this
  simp only [Function.comp, BitVec.toNat_ofNat, digit, Nat.mod_mod, this, Nat.shiftRight_eq_div_pow]

theorem little_wordBytes (ws : List (BitVec 64)) (n : Nat) : little (wordBytes ws n) = value ws % 2 ^ (8 * n) := by
  rw [wordBytes_eq, little_integerToBytes]

theorem digit_mod {c x i n : Nat} (h : c * (i + 1) ≤ n) : digit c (x % 2 ^ n) i = digit c x i := by
  have : 2 ^ n = 2 ^ (c * i) * (2 ^ c * 2 ^ (n - c * (i + 1))) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; rw [Nat.mul_succ] at *; omega
  rw [digit, digit, this, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- The fields of the first 32c bytes of a buffer. -/
theorem digit_wordBytes (ws : List (BitVec 64)) (c : Nat) {i : Nat} (h : i < 256) :
    digit c (little (wordBytes ws (32 * c))) i = digit c (value ws) i := by
  have := Nat.mul_le_mul_left c (show i + 1 ≤ 256 from h)
  rw [little_wordBytes, digit_mod (by omega)]

theorem integerToBytes_mod (x n : Nat) : integerToBytes (x % 2 ^ (8 * n)) n = integerToBytes x n :=
  eq_of_little (by simp) (by simp [little_integerToBytes])

/-- A buffer holds the first n bytes of x if its number equals x modulo 2^(8n). -/
theorem wordBytes_of_value {ws : List (BitVec 64)} {n x : Nat} (h : value ws % 2 ^ (8 * n) = x % 2 ^ (8 * n)) :
    wordBytes ws n = integerToBytes x n := by
  rw [wordBytes_eq, ← integerToBytes_mod, h, integerToBytes_mod]

/-! ## Pieces of keys and signatures -/

/-- n elements from position o on. -/
theorem pieces_eq {α : Type} (n : Nat) : ∀ (k : Nat) (l : List α), pieces n k l = (List.range k).map fun i => part l (n * i) n
  | 0, _ => rfl
  | k + 1, l => by
    rw [pieces, pieces_eq n k, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => by simp [part, Nat.mul_succ, Nat.add_comm]

theorem pieces_drop {α : Type} (n k o : Nat) (l : List α) :
    pieces n k (l.drop o) = (List.range k).map fun i => part l (o + n * i) n := by
  rw [pieces_eq]; exact List.map_congr_left fun i _ => by simp [part]

theorem pieces_flatMap {α β : Type} {n : Nat} (f : β → List α) (h : ∀ x, (f x).length = n) (r : List α) :
    ∀ l : List β, pieces n l.length (l.flatMap f ++ r) = l.map f
  | [] => rfl
  | x :: l => by
    rw [List.length_cons, pieces, List.flatMap_cons, List.append_assoc, List.take_left' (h x), List.drop_left' (h x),
      pieces_flatMap f h r l]; rfl

theorem length_flatMap {α β : Type} {n : Nat} (f : β → List α) (h : ∀ x, (f x).length = n) :
    ∀ l : List β, (l.flatMap f).length = n * l.length
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, List.length_append, length_flatMap f h l, h, List.length_cons, Nat.mul_succ, Nat.add_comm]

/-- A string made of k parts of n elements. -/
theorem flatMap_part {α : Type} (n : Nat) : ∀ (k : Nat) (l : List α), ((List.range k).flatMap fun i => part l (n * i) n) = l.take (n * k)
  | 0, _ => by simp
  | k + 1, l => by rw [List.range_succ, List.flatMap_append, flatMap_part n k, List.flatMap_singleton, Nat.mul_succ, List.take_add]; rfl

theorem pkDecode_eq (P : Params) (pk : List Byte) :
    pkDecode P pk = (part pk 0 32, (List.range P.k).map fun i => simpleBitUnpack (part pk (32 + 320 * i) 320) 1023) := by
  rw [pkDecode, pieces_drop, List.map_map]; rfl

theorem skDecode_eq (P : Params) (sk : List Byte) {n : Nat} (hn : n = 32 * bitlen (2 * P.η)) :
    skDecode P sk =
      { ρ := part sk 0 32, K := part sk 32 32, tr := part sk 64 64
        s1 := (List.range P.l).map fun i => bitUnpack (part sk (128 + n * i) n) P.η P.η
        s2 := (List.range P.k).map fun i => bitUnpack (part sk (128 + P.l * n + n * i) n) P.η P.η
        t0 := (List.range P.k).map fun i => bitUnpack (part sk (128 + (P.l + P.k) * n + 416 * i) 416) 4095 4096 } := by
  subst hn; simp only [skDecode, pieces_drop, List.map_map]; rfl

theorem sigDecode_eq (P : Params) (σ : List Byte) {n : Nat} (hn : n = 32 * (1 + bitlen (P.γ1 - 1))) :
    sigDecode P σ = (part σ 0 (P.lam / 4),
      ((List.range P.l).map fun i => bitUnpack (part σ (P.lam / 4 + n * i) n) (P.γ1 - 1) P.γ1),
      hintBitUnpack P (σ.drop (P.lam / 4 + P.l * n))) := by
  subst hn; simp only [sigDecode, pieces_drop, List.map_map]; rfl

/-- The widths of the fields. -/
theorem widths : bitlen t1Max = 10 ∧ t1Max = 1023 ∧ bitlen (2 ^ (d - 1) - 1 + 2 ^ (d - 1)) = 13 ∧ bitlen (2 + 2) = 3 ∧ bitlen (4 + 4) = 4 ∧
    bitlen (2 ^ 17 - 1 + 2 ^ 17) = 18 ∧ bitlen (2 ^ 19 - 1 + 2 ^ 19) = 20 ∧ 1 + bitlen (2 ^ 17 - 1) = 18 ∧ 1 + bitlen (2 ^ 19 - 1) = 20 ∧
    bitlen ((q - 1) / (2 * ((q - 1) / 88)) - 1) = 6 ∧ bitlen ((q - 1) / (2 * ((q - 1) / 32)) - 1) = 4 := by decide

end PQ.Math.Dsa
