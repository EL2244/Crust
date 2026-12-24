import OnLists.Base
/-! Packing on lists of numbers, in the form in which proofs compute. -/
namespace Sig.Encode

abbrev Bytes := List Nat

/-- FIPS 204, Algorithm 9, IntegerToBits(x, α). -/
def intToBits : Nat → Nat → List Nat
  | _, 0 => []
  | x, a + 1 => x % 2 :: intToBits (x / 2) a

/-- Algorithm 10, BitsToInteger. -/
def bitsToInt : List Nat → Nat
  | [] => 0
  | b :: l => b + 2 * bitsToInt l

/-- n consecutive pieces of c entries. -/
def chunks (c : Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | n + 1, l => l.take c :: chunks c n (l.drop c)

/-- Algorithm 12, BitsToBytes: byte i collects the bits 8i, …, 8i + 7, low bit first. -/
def bitsToBytes (y : List Nat) : Bytes := (chunks 8 ((y.length + 7) / 8) y).map bitsToInt

/-- Algorithm 13, BytesToBits. -/
def bytesToBits (z : Bytes) : List Nat := z.flatMap (fun b => intToBits b 8)

/-- Algorithm 16, SimpleBitPack, with c = bitlen b. -/
def simpleBitPack (c : Nat) (w : Nat → Nat) : Bytes :=
  bitsToBytes ((List.range 256).flatMap (fun i => intToBits (w i) c))

/-- Algorithm 18, SimpleBitUnpack. -/
def simpleBitUnpack (c : Nat) (v : Bytes) (i : Nat) : Nat := bitsToInt (((bytesToBits v).drop (i * c)).take c)

/-- Algorithm 17, BitPack(w, a, b), with c = bitlen(a + b). -/
def bitPack (c : Nat) (b : Int) (w : Nat → Int) : Bytes := simpleBitPack c (fun i => (b - w i).toNat)

/-- Algorithm 19, BitUnpack. -/
def bitUnpack (c : Nat) (b : Int) (v : Bytes) (i : Nat) : Int := b - simpleBitUnpack c v i

def Bits (l : List Nat) : Prop := ∀ b ∈ l, b < 2

theorem length_intToBits (x a : Nat) : (intToBits x a).length = a := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => simp [intToBits, ih]

theorem bits_intToBits (x a : Nat) : Bits (intToBits x a) := by
  induction a generalizing x with
  | zero => intro b hb; simp [intToBits] at hb
  | succ a ih =>
    intro b hb
    simp only [intToBits, List.mem_cons] at hb
    rcases hb with rfl | hb
    · omega
    · exact ih _ b hb

theorem bitsToInt_intToBits (x a : Nat) : bitsToInt (intToBits x a) = x % 2 ^ a := by
  induction a generalizing x with
  | zero => simp [intToBits, bitsToInt, Nat.mod_one]
  | succ a ih =>
    simp only [intToBits, bitsToInt, ih]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mod_mul]

theorem intToBits_bitsToInt (l : List Nat) (h : Bits l) : intToBits (bitsToInt l) l.length = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb := h b (by simp)
    simp only [List.length_cons, intToBits, bitsToInt]
    rw [show (b + 2 * bitsToInt l) % 2 = b by omega, show (b + 2 * bitsToInt l) / 2 = bitsToInt l by omega,
      ih (fun x hx => h x (by simp [hx]))]

theorem bitsToInt_lt (l : List Nat) (h : Bits l) : bitsToInt l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToInt]
  | cons b l ih =>
    have hb := h b (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, bitsToInt, Nat.pow_succ]; omega

theorem Bits.take {l : List Nat} (h : Bits l) (n : Nat) : Bits (l.take n) :=
  fun b hb => h b (List.mem_of_mem_take hb)
theorem Bits.drop {l : List Nat} (h : Bits l) (n : Nat) : Bits (l.drop n) :=
  fun b hb => h b (List.mem_of_mem_drop hb)

theorem bits_flatMap (L : List Nat) (f : Nat → Nat) (c : Nat) : Bits (L.flatMap (fun i => intToBits (f i) c)) := by
  intro b hb
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 hb
  exact bits_intToBits _ _ b hi

theorem length_chunks (c n : Nat) (l : List Nat) : (chunks c n l).length = n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => simp [chunks, ih]

theorem chunks_roundtrip (n : Nat) (y : List Nat) (hl : y.length = 8 * n) (hb : Bits y) :
    bytesToBits ((chunks 8 n y).map bitsToInt) = y := by
  induction n generalizing y with
  | zero => simp [chunks, bytesToBits, List.eq_nil_of_length_eq_zero hl]
  | succ n ih =>
    have h8 : (y.take 8).length = 8 := by rw [List.length_take]; omega
    have a := intToBits_bitsToInt (y.take 8) (hb.take 8)
    rw [h8] at a
    have b := ih (y.drop 8) (by rw [List.length_drop]; omega) (hb.drop 8)
    unfold bytesToBits at b ⊢
    simp only [chunks, List.map_cons, List.flatMap_cons, a, b, List.take_append_drop]

theorem bytesToBits_bitsToBytes (n : Nat) (y : List Nat) (hl : y.length = 8 * n) (hb : Bits y) :
    bytesToBits (bitsToBytes y) = y := by
  unfold bitsToBytes
  rw [show (y.length + 7) / 8 = n by omega]
  exact chunks_roundtrip n y hl hb

theorem bitsToBytes_lt (y : List Nat) (hb : Bits y) : ∀ b ∈ bitsToBytes y, b < 256 := by
  have : ∀ n (y : List Nat), Bits y → ∀ b ∈ (chunks 8 n y).map bitsToInt, b < 256 := by
    intro n
    induction n with
    | zero => intro y _ b hb; simp [chunks] at hb
    | succ n ih =>
      intro y hy b hb
      simp only [chunks, List.map_cons, List.mem_cons] at hb
      rcases hb with rfl | hb
      · have h1 := bitsToInt_lt _ (hy.take 8)
        have h2 : 2 ^ (y.take 8).length ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) (by rw [List.length_take]; omega)
        omega
      · exact ih _ (hy.drop 8) b hb
  exact this _ y hb

theorem block_of_flatMap {α : Type} (L : List Nat) (f : Nat → List α) (c : Nat) (hc : ∀ i, (f i).length = c)
    (rest : List α) (i : Nat) (hi : i < L.length) :
    ((L.flatMap f ++ rest).drop (i * c)).take c = f L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, List.drop_zero, List.getElem_cons_zero, List.append_assoc]
      rw [List.take_left' (hc a)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ, List.append_assoc]
      rw [show (i + 1) * c = c + i * c by rw [Nat.succ_mul]; omega, ← List.drop_drop, List.drop_left' (hc a)]
      exact ih i (by simpa using hi)

theorem length_flatMap_const {α : Type} (L : List Nat) (f : Nat → List α) (c : Nat) (hc : ∀ i, (f i).length = c) :
    (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, ih, hc, List.length_cons, Nat.succ_mul]; omega

theorem length_simpleBitPack (c : Nat) (w : Nat → Nat) : (simpleBitPack c w).length = 32 * c := by
  unfold simpleBitPack bitsToBytes
  rw [List.length_map, length_chunks, length_flatMap_const _ _ c (fun i => length_intToBits _ _), List.length_range]
  omega

theorem simpleBitUnpack_pack (c : Nat) (w : Nat → Nat) (i : Nat) (hi : i < 256) :
    simpleBitUnpack c (simpleBitPack c w) i = w i % 2 ^ c := by
  unfold simpleBitUnpack simpleBitPack
  rw [bytesToBits_bitsToBytes (32 * c) _
    (by rw [length_flatMap_const _ _ c (fun i => length_intToBits _ _), List.length_range]; omega) (bits_flatMap _ _ _)]
  have := block_of_flatMap (List.range 256) (fun i => intToBits (w i) c) c (fun i => length_intToBits _ _) [] i
    (by simpa using hi)
  rw [List.append_nil, List.getElem_range] at this
  rw [this, bitsToInt_intToBits]

theorem simpleBitUnpack_lt (c : Nat) (v : Bytes) (i : Nat) : simpleBitUnpack c v i < 2 ^ c := by
  unfold simpleBitUnpack
  have h1 := bitsToInt_lt _ (((bits_flatMap v id 8).drop (i * c)).take c)
  have h2 : 2 ^ (((bytesToBits v).drop (i * c)).take c).length ≤ 2 ^ c :=
    Nat.pow_le_pow_right (by omega) (by rw [List.length_take]; omega)
  exact Nat.lt_of_lt_of_le h1 h2
theorem simpleBitPack_lt (c : Nat) (w : Nat → Nat) : ∀ b ∈ simpleBitPack c w, b < 256 :=
  bitsToBytes_lt _ (bits_flatMap _ _ _)
end Sig.Encode
