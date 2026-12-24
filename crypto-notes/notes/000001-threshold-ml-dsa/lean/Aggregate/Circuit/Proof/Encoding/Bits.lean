import Aggregate.Circuit.Proof.Encoding.Twin

namespace Aggregate.Circuit

@[simp] theorem integerToBits_length (x α : ℕ) : (integerToBits x α).length = α := by
  induction α generalizing x with
  | zero => rfl
  | succ n ih => simp [integerToBits, ih]

@[simp] theorem bitsToInteger_nil : bitsToInteger [] = 0 := rfl

@[simp] theorem bitsToInteger_cons (b : Bool) (y : List Bool) :
    bitsToInteger (b :: y) = 2 * bitsToInteger y + b.toNat := rfl

theorem bitsToInteger_lt (y : List Bool) : bitsToInteger y < 2 ^ y.length := by
  induction y with
  | nil => simp
  | cons b y ih =>
    have : b.toNat ≤ 1 := Bool.toNat_le b
    simp only [bitsToInteger_cons, List.length_cons, pow_succ]
    omega

theorem bitsToInteger_integerToBits (x α : ℕ) (hx : x < 2 ^ α) :
    bitsToInteger (integerToBits x α) = x := by
  induction α generalizing x with
  | zero => simp at hx; simp [integerToBits, hx]
  | succ n ih =>
    have h2 : x / 2 < 2 ^ n := by rw [pow_succ] at hx; omega
    simp only [integerToBits, bitsToInteger_cons, ih _ h2]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

theorem integerToBits_bitsToInteger (y : List Bool) :
    integerToBits (bitsToInteger y) y.length = y := by
  induction y with
  | nil => rfl
  | cons b y ih =>
    have h1 : (2 * bitsToInteger y + b.toNat) / 2 = bitsToInteger y := by
      have : b.toNat ≤ 1 := Bool.toNat_le b
      omega
    have h2 : decide ((2 * bitsToInteger y + b.toNat) % 2 = 1) = b := by
      cases b <;> simp
    simp only [bitsToInteger_cons, List.length_cons, integerToBits, h1, h2, ih]

theorem bitsToInteger_append_singleton (y : List Bool) (b : Bool) :
    bitsToInteger (y ++ [b]) = bitsToInteger y + b.toNat * 2 ^ y.length := by
  induction y with
  | nil => simp
  | cons a y ih => simp only [List.cons_append, bitsToInteger_cons, ih, List.length_cons, pow_succ]; ring

theorem slice_length {α : Type} (s : List α) (a n : ℕ) (h : a + n ≤ s.length) :
    (slice s a n).length = n := by
  simp [slice]; omega

theorem slice_length_le {α : Type} (s : List α) (a n : ℕ) : (slice s a n).length ≤ n := by
  simp [slice]

theorem slice_flatMap {α ι : Type} (l : List ι) (f : ι → List α) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) (i : ℕ) (hi : i < l.length) :
    slice (l.flatMap f) (i * c) c = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha : (f a).length = c := hf a (by simp)
    cases i with
    | zero => simp [slice, ← ha]
    | succ i =>
      have := ih (fun x hx => hf x (by simp [hx])) i (by simpa using hi)
      simp only [List.flatMap_cons, List.getElem_cons_succ, ← this, slice]
      rw [show (i + 1) * c = (f a).length + i * c by rw [ha]; ring, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _)]
      simp

theorem flatMap_length_const {α ι : Type} (l : List ι) (f : ι → List α) (c : ℕ)
    (hf : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      ih (fun x hx => hf x (by simp [hx])), hf a (by simp)]
    ring

theorem flatMap_slice_range {α : Type} (s : List α) (c n : ℕ) :
    (List.range n).flatMap (fun i => slice s (i * c) c) = s.take (n * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, slice]
    rw [show (n + 1) * c = n * c + c by ring, List.take_add]

theorem finRange_flatMap {α : Type} (n : ℕ) (f : ℕ → List α) :
    (List.finRange n).flatMap (fun i => f i.val) = (List.range n).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

theorem flatMap_slice_finRange {α : Type} (s : List α) (c n : ℕ) (h : s.length = n * c) :
    (List.finRange n).flatMap (fun i => slice s (i.val * c) c) = s := by
  rw [finRange_flatMap n (fun i => slice s (i * c) c), flatMap_slice_range, ← h, List.take_length]

theorem bitsToBytesLoop_succ (y : List Bool) (m n : ℕ) :
    bitsToBytesLoop y m (n + 1) = (bitsToBytesLoop y m n).set (n / 8)
      ((bitsToBytesLoop y m n).getD (n / 8) 0 + (y.getD n false).toNat * 2 ^ (n % 8)) := by
  simp only [bitsToBytesLoop, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem bitsToBytesLoop_length (y : List Bool) (m n : ℕ) : (bitsToBytesLoop y m n).length = m := by
  induction n with
  | zero => simp [bitsToBytesLoop]
  | succ n ih => rw [bitsToBytesLoop_succ, List.length_set, ih]

theorem bitsToBytesLoop_eq (y : List Bool) (m n : ℕ) (hn : n ≤ y.length) (j : ℕ) (hj : j < m) :
    (bitsToBytesLoop y m n).getD j 0 = bitsToInteger (slice y (j * 8) (min 8 (n - j * 8))) := by
  induction n generalizing j with
  | zero => simp [bitsToBytesLoop, slice, hj]
  | succ n ih =>
    have ih' := ih (by omega)
    have hl0 := bitsToBytesLoop_length y m n
    rw [bitsToBytesLoop_succ, List.getD_eq_getElem _ _ (by rw [List.length_set, hl0]; exact hj)]
    by_cases hjn : j = n / 8
    · subst hjn
      rw [List.getElem_set_self, ih' _ hj]
      have e1 : min 8 (n - n / 8 * 8) = n % 8 := by omega
      have e2 : min 8 (n + 1 - n / 8 * 8) = n % 8 + 1 := by omega
      have hlt : n < y.length := by omega
      have hl : n % 8 < (y.drop (n / 8 * 8)).length := by simp; omega
      have e3 : (y.drop (n / 8 * 8))[n % 8] = y.getD n false := by
        have : n / 8 * 8 + n % 8 = n := by omega
        simp [List.getElem_drop, this, hlt]
      rw [e1, e2, slice, slice, List.take_succ_eq_append_getElem hl, bitsToInteger_append_singleton,
        e3, List.length_take, Nat.min_eq_left hl.le]
    · rw [List.getElem_set_ne (Ne.symm hjn), ← List.getD_eq_getElem _ 0, ih' _ hj]
      congr 2
      omega

theorem bitsToBytes_length (y : List Bool) : (bitsToBytes y).length = (y.length + 7) / 8 := by
  simp [bitsToBytes, bitsToBytesLoop_length]

theorem bitsToBytes_eq (y : List Bool) (m : ℕ) (h : y.length = m * 8) :
    bitsToBytes y = (List.range m).map (fun j => Fin.ofNat 256 (bitsToInteger (slice y (j * 8) 8))) := by
  have hm : (y.length + 7) / 8 = m := by omega
  refine List.ext_getElem (by rw [bitsToBytes_length, hm]; simp) (fun j h1 h2 => ?_)
  have hj : j < m := by simpa using h2
  simp only [bitsToBytes, List.getElem_map, List.getElem_range]
  rw [← List.getD_eq_getElem _ 0, bitsToBytesLoop_eq y _ _ le_rfl j (by omega),
    Nat.min_eq_left (by omega)]

theorem bytesToBits_length (z : List Octet) : (bytesToBits z).length = z.length * 8 :=
  bytesToBits_form z ▸ flatMap_length_const _ _ 8 (fun _ _ => integerToBits_length _ _)

theorem bytesToBits_bitsToBytes (y : List Bool) (m : ℕ) (h : y.length = m * 8) :
    bytesToBits (bitsToBytes y) = y := by
  rw [bitsToBytes_eq y m h, bytesToBits, List.flatMap_map]
  have : ∀ j ∈ List.range m,
      integerToBits (Fin.ofNat 256 (bitsToInteger (slice y (j * 8) 8))).val 8 = slice y (j * 8) 8 := by
    intro j hj
    have hj' : j < m := List.mem_range.mp hj
    have hl : (slice y (j * 8) 8).length = 8 := slice_length _ _ _ (by omega)
    have hlt := bitsToInteger_lt (slice y (j * 8) 8)
    rw [hl] at hlt
    have := integerToBits_bitsToInteger (slice y (j * 8) 8)
    rw [hl] at this
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (show bitsToInteger (slice y (j * 8) 8) < 256 from hlt), this]
  rw [List.flatMap_congr this, flatMap_slice_range, ← h, List.take_length]

theorem bitsToBytes_bytesToBits (z : List Octet) : bitsToBytes (bytesToBits z) = z := by
  rw [bitsToBytes_eq _ z.length (bytesToBits_length z)]
  refine List.ext_getElem (by simp) (fun j h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, bytesToBits]
  rw [slice_flatMap z _ 8 (fun _ _ => integerToBits_length _ _) j h2,
    bitsToInteger_integerToBits _ 8 (z[j]).isLt]
  simp

def packNat (f : Fin 256 → ℕ) (c : ℕ) : List Octet :=
  bitsToBytes ((List.finRange 256).flatMap (fun i => integerToBits (f i) c))

def unpackNat (v : List Octet) (c : ℕ) : Fin 256 → ℕ :=
  fun i => bitsToInteger (slice (bytesToBits v) (i.val * c) c)

theorem packBits_length (f : Fin 256 → ℕ) (c : ℕ) :
    ((List.finRange 256).flatMap (fun i => integerToBits (f i) c)).length = 32 * c * 8 := by
  rw [flatMap_length_const _ _ c (fun _ _ => integerToBits_length _ _), List.length_finRange]; ring

theorem packNat_length (f : Fin 256 → ℕ) (c : ℕ) : (packNat f c).length = 32 * c := by
  rw [packNat, bitsToBytes_length, packBits_length]; omega

theorem unpackNat_lt (v : List Octet) (c : ℕ) (i : Fin 256) : unpackNat v c i < 2 ^ c :=
  lt_of_lt_of_le (bitsToInteger_lt _) (Nat.pow_le_pow_right (by norm_num) (slice_length_le _ _ _))

theorem unpackNat_packNat (f : Fin 256 → ℕ) (c : ℕ) (hf : ∀ i, f i < 2 ^ c) :
    unpackNat (packNat f c) c = f := by
  funext i
  rw [unpackNat, packNat, bytesToBits_bitsToBytes _ _ (packBits_length f c),
    slice_flatMap _ _ c (fun _ _ => integerToBits_length _ _) i.val (by simp)]
  simp [bitsToInteger_integerToBits _ _ (hf i)]

theorem packNat_unpackNat (v : List Octet) (c : ℕ) (hv : v.length = 32 * c) :
    packNat (unpackNat v c) c = v := by
  have hl : (bytesToBits v).length = 256 * c := by rw [bytesToBits_length, hv]; ring
  have : ∀ i ∈ List.finRange 256,
      integerToBits (unpackNat v c i) c = slice (bytesToBits v) (i.val * c) c := by
    intro i _
    have hs : (slice (bytesToBits v) (i.val * c) c).length = c := by
      refine slice_length _ _ _ ?_
      rw [hl]
      have := i.isLt
      nlinarith
    have := integerToBits_bitsToInteger (slice (bytesToBits v) (i.val * c) c)
    rwa [hs] at this
  rw [packNat, List.flatMap_congr this, flatMap_slice_finRange _ _ _ hl, bitsToBytes_bytesToBits]

theorem bitlen_z : bitlen (2 ^ 19 - 1 + 2 ^ 19) = 20 := by decide +kernel
theorem bitlen_15 : bitlen 15 = 4 := by decide +kernel

def ZRange (w : Poly) : Prop := ∀ j, -γ1 + 1 ≤ w j ∧ w j ≤ γ1

theorem bitPack_z_eq (w : Poly) :
    bitPack w (2 ^ 19 - 1) (2 ^ 19) = packNat (fun i => (524288 - w i).toNat) 20 := by
  simp only [bitPack, packNat, bitlen_z]; norm_num

theorem bitUnpack_z_eq (v : List Octet) :
    bitUnpack v (2 ^ 19 - 1) (2 ^ 19) = fun i => 524288 - (unpackNat v 20 i : ℤ) := by
  simp only [bitUnpack, unpackNat, bitlen_z]; norm_num

theorem bitPack_z_length (w : Poly) : (bitPack w (2 ^ 19 - 1) (2 ^ 19)).length = 640 := by
  rw [bitPack_z_eq, packNat_length]

theorem bitUnpack_z_range (v : List Octet) : ZRange (bitUnpack v (2 ^ 19 - 1) (2 ^ 19)) := by
  intro j
  have := unpackNat_lt v 20 j
  rw [bitUnpack_z_eq]
  simp only [γ1]
  omega

theorem bitUnpack_bitPack_z (w : Poly) (hw : ZRange w) :
    bitUnpack (bitPack w (2 ^ 19 - 1) (2 ^ 19)) (2 ^ 19 - 1) (2 ^ 19) = w := by
  rw [bitUnpack_z_eq, bitPack_z_eq, unpackNat_packNat]
  · funext i
    have := hw i
    simp only [γ1] at this
    omega
  · intro i
    have := hw i
    simp only [γ1] at this
    omega

theorem bitPack_bitUnpack_z (v : List Octet) (hv : v.length = 640) :
    bitPack (bitUnpack v (2 ^ 19 - 1) (2 ^ 19)) (2 ^ 19 - 1) (2 ^ 19) = v := by
  rw [bitUnpack_z_eq, bitPack_z_eq]
  simp only [sub_sub_cancel, Int.toNat_natCast]
  exact packNat_unpackNat v 20 hv

theorem simpleBitPack_15_eq (w : Poly) : simpleBitPack w 15 = packNat (fun i => (w i).toNat) 4 := by
  simp only [simpleBitPack, packNat, bitlen_15]

theorem simpleBitPack_15_length (w : Poly) : (simpleBitPack w 15).length = 128 := by
  rw [simpleBitPack_15_eq, packNat_length]

end Aggregate.Circuit
