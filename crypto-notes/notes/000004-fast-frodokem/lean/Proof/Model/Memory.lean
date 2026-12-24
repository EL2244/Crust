import Proof.Model.Small

/-!
# Loads and stores

A memory is a function from addresses to bytes, as in the shared processor model. A load reads
bytes from an address upwards as a number, least significant byte first, and a store puts the bytes
of a number there. Addresses are counted modulo `2 ^ 64`.
-/

namespace FrodoAsm

/-- Byte `i` of the number `n`. -/
def byte_digit (n i : Nat) : Nat := n >>> (8 * i) % 256

/-- The number that the `k` bytes at `a` hold. -/
def load_nat (a : BitVec 64) (k : Nat) (m : Memory) : Nat := m.readNat a k

/-- The memory `m` with the `k` low bytes of `n` at `a`. -/
def store_nat (a : BitVec 64) (k n : Nat) (m : Memory) : Memory :=
  fun b => if (b - a).toNat < k then BitVec.ofNat 8 (byte_digit n (b - a).toNat) else m b

/-- The word of 16 bits at `a`. -/
def load16 (a : BitVec 64) (m : Memory) : BitVec 16 := BitVec.ofNat 16 (load_nat a 2 m)

/-- The word of 32 bits at `a`. -/
def load32 (a : BitVec 64) (m : Memory) : BitVec 32 := BitVec.ofNat 32 (load_nat a 4 m)

/-- The word of 64 bits at `a`. -/
def load64 (a : BitVec 64) (m : Memory) : BitVec 64 := BitVec.ofNat 64 (load_nat a 8 m)

/-- The word of 128 bits at `a`. -/
def load128 (a : BitVec 64) (m : Memory) : BitVec 128 := BitVec.ofNat 128 (load_nat a 16 m)

/-- The word of 256 bits at `a`. -/
def load256 (a : BitVec 64) (m : Memory) : BitVec 256 := BitVec.ofNat 256 (load_nat a 32 m)

/-- The word of 512 bits at `a`. -/
def load512 (a : BitVec 64) (m : Memory) : BitVec 512 := BitVec.ofNat 512 (load_nat a 64 m)

/-- The word of `n` bits at `a`, for `n` a multiple of eight. -/
def load_bits {n : Nat} (a : BitVec 64) (m : Memory) : BitVec n :=
  BitVec.ofNat n (load_nat a (n / 8) m)

/-- The memory `m` with the word `v` of 16 bits at `a`. -/
def store16 (a : BitVec 64) (v : BitVec 16) (m : Memory) : Memory := store_nat a 2 v.toNat m

/-- The memory `m` with the word `v` of 32 bits at `a`. -/
def store32 (a : BitVec 64) (v : BitVec 32) (m : Memory) : Memory := store_nat a 4 v.toNat m

/-- The memory `m` with the word `v` of 64 bits at `a`. -/
def store64 (a : BitVec 64) (v : BitVec 64) (m : Memory) : Memory := store_nat a 8 v.toNat m

/-- The memory `m` with the word `v` of 128 bits at `a`. -/
def store128 (a : BitVec 64) (v : BitVec 128) (m : Memory) : Memory := store_nat a 16 v.toNat m

/-- The memory `m` with the word `v` of 256 bits at `a`. -/
def store256 (a : BitVec 64) (v : BitVec 256) (m : Memory) : Memory := store_nat a 32 v.toNat m

/-- The memory `m` with the word `v` of 512 bits at `a`. -/
def store512 (a : BitVec 64) (v : BitVec 512) (m : Memory) : Memory := store_nat a 64 v.toNat m

/-- The memory `m` with the word `v` of `n` bits at `a`, for `n` a multiple of eight. -/
def store_bits {n : Nat} (a : BitVec 64) (v : BitVec n) (m : Memory) : Memory :=
  store_nat a (n / 8) v.toNat m

/-- The `n` bytes at `a`. -/
def load_list (a : BitVec 64) (n : Nat) (m : Memory) : List (BitVec 8) := m.bytes a n

/-- The number whose bytes, least significant first, are `l`. -/
def le_value (l : List (BitVec 8)) : Nat := l.foldr (fun b n => b.toNat + 256 * n) 0

theorem le_value_nil : le_value [] = 0 := rfl

theorem le_value_cons (b : BitVec 8) (l : List (BitVec 8)) :
    le_value (b :: l) = b.toNat + 256 * le_value l := rfl

/-- The memory `m` with the first `n` bytes of `l` at `a`, and zeros past the end of `l`. -/
def store_list (a : BitVec 64) (n : Nat) (l : List (BitVec 8)) (m : Memory) : Memory :=
  store_nat a n (le_value l) m

/-- The address `a` is a multiple of `n`. -/
def aligned (n : Nat) (a : BitVec 64) : Prop := a.toNat % n = 0

instance (n : Nat) (a : BitVec 64) : Decidable (aligned n a) := inferInstanceAs (Decidable (_ = _))

/-! ## Regions -/

theorem ne_of_no_overlap {a b : BitVec 64} {k l i j : Nat} (h : no_overlap (a, k) (b, l))
    (hi : i < k) (hj : j < l) : a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j :=
  h i hi j hj

theorem no_overlap_symm {r1 r2 : BitVec 64 × Nat} (h : no_overlap r1 r2) : no_overlap r2 r1 :=
  fun j hj i hi e => h i hi j hj e.symm

/-- A region that misses an address has fewer than `2 ^ 64` bytes. -/
theorem no_overlap_length_lt {a b : BitVec 64} {k n : Nat} (h : no_overlap (a, k) (b, n))
    (hk : 0 < k) : n < 2 ^ 64 := by
  apply Nat.lt_of_not_le
  intro hn
  refine h 0 hk (a - b).toNat (Nat.lt_of_lt_of_le (a - b).isLt hn) ?_
  show a + BitVec.ofNat 64 0 = b + BitVec.ofNat 64 (a - b).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_zero, BitVec.add_comm,
    BitVec.sub_add_cancel]

theorem no_overlap_of_offsets_le {a : BitVec 64} {i j k l : Nat} (h : i + k ≤ j)
    (hl : j + l ≤ 2 ^ 64) :
    no_overlap (a + BitVec.ofNat 64 i, k) (a + BitVec.ofNat 64 j, l) := by
  intro p hp q hq e
  simp only [Arm.add_ofNat_add_ofNat] at e hp hq
  have := congrArg BitVec.toNat ((BitVec.add_right_inj a).1 e)
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem inside_refl (a : BitVec 64) (n : Nat) : inside (a, n) (a, n) :=
  fun i hi => ⟨i, hi, rfl⟩

theorem inside_prefix (a : BitVec 64) (k n : Nat) (h : k ≤ n) : inside (a, k) (a, n) :=
  fun i hi => ⟨i, Nat.lt_of_lt_of_le hi h, rfl⟩

theorem inside_offset (a : BitVec 64) (off k n : Nat) (h : off + k ≤ n) :
    inside ((a + BitVec.ofNat 64 off), k) (a, n) :=
  fun i (hi : i < k) => ⟨off + i, show off + i < n by omega, Arm.add_ofNat_add_ofNat a off i⟩

/-! ## Loads -/

theorem readNat_eq (m : Memory) (n : Nat) (a : BitVec 64) : m.readNat a n = load_nat a n m := rfl

theorem bytes_eq_load (m : Memory) (a : BitVec 64) (n : Nat) : m.bytes a n = load_list a n m := rfl

theorem load128_def (a : BitVec 64) (s : Memory) :
    load128 a s = BitVec.ofNat 128 (load_nat a 16 s) := rfl

theorem load_nat_zero (a : BitVec 64) (s : Memory) : load_nat a 0 s = 0 := rfl

theorem load_nat_add (a : BitVec 64) (k l : Nat) (m : Memory) :
    load_nat a (k + l) m =
      load_nat a k m + 2 ^ (8 * k) * load_nat (a + BitVec.ofNat 64 k) l m := by
  unfold load_nat
  induction k generalizing a with
  | zero => simp [Isa.Core.Mem.readNat]
  | succ k ih =>
    rw [Nat.add_right_comm, Isa.Core.Mem.readNat, Isa.Core.Mem.readNat, ih, show a + 1 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) from
        (Arm.add_ofNat_add_ofNat a 1 k).trans (by rw [Nat.add_comm]),
      Nat.mul_add 8, Nat.pow_add, Nat.mul_add 256, Nat.add_assoc, Nat.mul_comm (2 ^ (8 * k)) (2 ^ (8 * 1)),
      Nat.mul_assoc]

theorem load_nat_succ (a : BitVec 64) (k : Nat) (s : Memory) :
    load_nat a (k + 1) s = load_nat a k s + 2 ^ (8 * k) * (s (a + BitVec.ofNat 64 k)).toNat := by
  rw [load_nat_add]; rfl

theorem load_nat_lt (a : BitVec 64) (k : Nat) (s : Memory) : load_nat a k s < 2 ^ (8 * k) := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih =>
    have hb : (s (a + BitVec.ofNat 64 k)).toNat ≤ 255 := Nat.le_of_lt_succ (BitVec.isLt _)
    have := Nat.mul_le_mul_left (2 ^ (8 * k)) hb
    rw [load_nat_succ, Nat.mul_succ, Nat.pow_add]
    omega

theorem load_nat_congr (a : BitVec 64) (k : Nat) (s s' : Memory)
    (h : ∀ i, i < k → s (a + BitVec.ofNat 64 i) = s' (a + BitVec.ofNat 64 i)) :
    load_nat a k s = load_nat a k s' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [load_nat_succ, load_nat_succ, ih fun i hi => h i (by omega), h k (by omega)]

theorem load_nat_add_div (a : BitVec 64) (k l : Nat) (m : Memory) :
    load_nat a (k + l) m / 2 ^ (8 * k) = load_nat (a + BitVec.ofNat 64 k) l m := by
  rw [load_nat_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (load_nat_lt a k m), Nat.zero_add]

theorem load_nat_mod (a : BitVec 64) (k n : Nat) (m : Memory) :
    load_nat a k m % 2 ^ (8 * n) = load_nat a (min k n) m := by
  rcases Nat.le_total k n with h | h
  · rw [Nat.min_eq_left h]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (load_nat_lt a k m)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.min_eq_right h, load_nat_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (load_nat_lt a n m)]

/-- A part of a region holds a part of the number that the region holds. -/
theorem load_nat_of_inside (a : BitVec 64) (off k n : Nat) (m : Memory) (h : off + k ≤ n) :
    load_nat (a + BitVec.ofNat 64 off) k m = load_nat a n m / 2 ^ (8 * off) % 2 ^ (8 * k) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = off + l := ⟨n - off, by omega⟩
  rw [load_nat_add_div, load_nat_mod, Nat.min_eq_right (by omega)]

/-- Byte `i` of the number that a region holds is the byte at offset `i`. -/
theorem byte_digit_load_nat (a : BitVec 64) (k : Nat) (m : Memory) (i : Nat) (hi : i < k) :
    BitVec.ofNat 8 (byte_digit (load_nat a k m) i) = m (a + BitVec.ofNat 64 i) := by
  have h := load_nat_of_inside a i 1 k m hi
  rw [show load_nat (a + BitVec.ofNat 64 i) 1 m = (m (a + BitVec.ofNat 64 i)).toNat from rfl] at h
  rw [byte_digit, Nat.shiftRight_eq_div_pow, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem load_nat_of_limbs (a : BitVec 64) (k n : Nat) (s : Memory)
    (h : ∀ i, i < k → s (a + BitVec.ofNat 64 i) = BitVec.ofNat 8 (byte_digit n i)) :
    load_nat a k s = n % 2 ^ (8 * k) := by
  induction k with
  | zero => simp [load_nat_zero, Nat.mod_one]
  | succ k ih =>
    rw [load_nat_succ, ih fun i hi => h i (by omega), h k (by omega), Nat.mul_add 8,
      Nat.pow_add, Nat.mod_mul, byte_digit, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_mod]

theorem memory_words_def (a : BitVec 64) (k : Nat) (mem : Memory) :
    memory_words a k mem =
      (List.range k).map fun i => load64 (a + BitVec.ofNat 64 (8 * i)) mem := by
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [Isa.Core.Mem.word, Nat.min_eq_left (by omega)]
  rfl

/-! ## Stores -/

theorem store_nat_apply_of_lt (a : BitVec 64) (k n : Nat) (s : Memory) (i : Nat) (hi : i < k)
    (hk : k ≤ 2 ^ 64) :
    store_nat a k n s (a + BitVec.ofNat 64 i) = BitVec.ofNat 8 (byte_digit n i) := by
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [store_nat, e, ite_eq_left hi]

theorem store_nat_apply_of_not_mem (a : BitVec 64) (k n : Nat) (s : Memory) (b : BitVec 64)
    (h : ∀ i, i < k → b ≠ a + BitVec.ofNat 64 i) : store_nat a k n s b = s b := by
  refine ite_eq_right fun hlt => h _ hlt ?_
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem load_store_same (a : BitVec 64) (k n : Nat) (s : Memory) (hk : k ≤ 2 ^ 64) :
    load_nat a k (store_nat a k n s) = n % 2 ^ (8 * k) :=
  load_nat_of_limbs a k n _ fun i hi => store_nat_apply_of_lt a k n s i hi hk

theorem load_store_nat_of_no_overlap (a b : BitVec 64) (k l n : Nat) (s : Memory)
    (h : no_overlap (a, k) (b, l)) : load_nat a k (store_nat b l n s) = load_nat a k s :=
  load_nat_congr a k _ _ fun i hi => store_nat_apply_of_not_mem b l n s _ (h i hi)

theorem load_store_bits {n : Nat} (a : BitVec 64) (v : BitVec n) (s : Memory)
    (hn : 8 * (n / 8) = n) (hk : n / 8 ≤ 2 ^ 64) : load_bits a (store_bits a v s) = v := by
  rw [load_bits, store_bits, load_store_same _ _ _ _ hk, hn, Nat.mod_eq_of_lt v.isLt,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem load_store128 (a : BitVec 64) (v : BitVec 128) (s : Memory) :
    load128 a (store128 a v s) = v :=
  load_store_bits a v s rfl (by decide)

/-! ## Lists of bytes -/

theorem load_list_range (a : BitVec 64) (k : Nat) (s : Memory) :
    load_list a k s = (List.range k).map fun i => s (a + BitVec.ofNat 64 i) := rfl

theorem ofNat_byte_digit (n i : Nat) :
    BitVec.ofNat 8 (byte_digit n i) = BitVec.ofNat 8 (n >>> (8 * i)) :=
  BitVec.eq_of_toNat_eq (Nat.mod_mod _ _)

theorem load_list_def (a : BitVec 64) (k : Nat) (s : Memory) :
    load_list a k s = le_bytes k (load_nat a k s) :=
  List.map_congr_left fun i hi => by
    rw [← ofNat_byte_digit, byte_digit_load_nat a k s i (List.mem_range.1 hi)]

theorem length_load_list (a : BitVec 64) (k : Nat) (s : Memory) : (load_list a k s).length = k := by
  simp [load_list_range]

theorem length_le_bytes (k n : Nat) : (le_bytes k n).length = k := by
  simp [le_bytes]

theorem load_list_eq_iff (a : BitVec 64) (l : List (BitVec 8)) (s : Memory) :
    load_list a l.length s = l ↔
      ∀ i (h : i < l.length), s (a + BitVec.ofNat 64 i) = l[i] := by
  constructor
  · intro e i h
    rw [← List.getElem_of_eq e (by simpa [length_load_list] using h)]
    simp [load_list_range]
  · intro h
    refine List.ext_getElem (length_load_list ..) fun i _ hi => ?_
    simpa [load_list_range] using h i hi

theorem load_list_add (a : BitVec 64) (k l : Nat) (s : Memory) :
    load_list a (k + l) s = load_list a k s ++ load_list (a + BitVec.ofNat 64 k) l s := by
  simp only [load_list_range, List.range_add, List.map_append, List.map_map, Function.comp_def,
    Arm.add_ofNat_add_ofNat]

theorem load_list_append (a : BitVec 64) (l1 l2 : List (BitVec 8)) (s : Memory) :
    load_list a (l1 ++ l2).length s = l1 ++ l2 ↔
      load_list a l1.length s = l1 ∧
        load_list (a + BitVec.ofNat 64 l1.length) l2.length s = l2 := by
  rw [List.length_append, load_list_add]
  exact ⟨fun e => List.append_inj e (length_load_list ..), fun ⟨e1, e2⟩ => by rw [e1, e2]⟩

theorem le_bytes_succ (k n : Nat) :
    le_bytes (k + 1) n = BitVec.ofNat 8 n :: le_bytes k (n / 256) := by
  simp only [le_bytes, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
    Nat.mul_zero, Nat.shiftRight_zero, List.cons.injEq, true_and]
  refine List.map_congr_left fun i _ => ?_
  rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow n 8]

theorem le_value_le_bytes (k n : Nat) : le_value (le_bytes k n) = n % 2 ^ (8 * k) := by
  induction k generalizing n with
  | zero => simp [le_bytes, le_value_nil, Nat.mod_one]
  | succ k ih =>
    rw [le_bytes_succ, le_value_cons, ih, Nat.mul_succ, Nat.add_comm (8 * k), Nat.pow_add,
      Nat.mod_mul, BitVec.toNat_ofNat]

theorem le_bytes_le_value (l : List (BitVec 8)) : le_bytes l.length (le_value l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have := b.isLt
    rw [List.length_cons, le_bytes_succ, le_value_cons,
      show (b.toNat + 256 * le_value l) / 256 = le_value l by omega, ih]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]; omega

end FrodoAsm
