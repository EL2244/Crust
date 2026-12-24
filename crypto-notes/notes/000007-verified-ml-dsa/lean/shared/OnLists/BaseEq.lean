import OnLists.Bits
import Forms.MlDsaMod
import Standards.Fips204.Lemmas.Bits
/-! The conversions, and packing by note 000014 against packing on lists of numbers. -/
namespace OnLists
open Standards Standards.Fips204 Sig.Encode
open Agree.MlDsa (toList_IntegerToBits toList_flatMap field part)

theorem nats_append (x y : Standards.Bytes) : nats (x ++ y) = nats x ++ nats y := List.map_append
theorem bytes_append (x y : List Nat) : bytes (x ++ y) = bytes x ++ bytes y := List.map_append
@[simp] theorem length_nats (x : Standards.Bytes) : (nats x).length = x.length := List.length_map _
@[simp] theorem length_bytes (x : List Nat) : (bytes x).length = x.length := List.length_map _
theorem bytes_nats (x : Standards.Bytes) : bytes (nats x) = x := by simp [bytes, nats, Function.comp_def]
theorem nats_inj {x y : Standards.Bytes} : nats x = nats y ↔ x = y := ⟨fun h => by rw [← bytes_nats x, h, bytes_nats], congrArg _⟩
theorem nats_lt (x : Standards.Bytes) : ∀ b ∈ nats x, b < 256 := fun _ h => by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; exact c.isLt
theorem nats_bytes_mod (x : List Nat) : nats (bytes x) = x.map (· % 256) := by simp [bytes, nats]
theorem nats_bytes {x : List Nat} (h : ∀ b ∈ x, b < 256) : nats (bytes x) = x := by
  rw [nats_bytes_mod, List.map_congr_left fun b m => Nat.mod_eq_of_lt (h b m), List.map_id']
theorem toList_fit {n : Nat} {x : List Nat} (h : n ≤ x.length) : (fit n x).toList = bytes (x.take n) :=
  List.ext_getElem (by simp [h]) fun i a _ => by
    have : i < n := by simpa using a
    simp [fit, bytes, show i < x.length by omega]
theorem nats_fit {n : Nat} {x : List Nat} (l : x.length = n) (h : ∀ b ∈ x, b < 256) : nats (fit n x).toList = x := by
  rw [toList_fit (by omega), ← l, List.take_length, nats_bytes h]
theorem fit_nats {n : Nat} (v : Vector Byte n) : fit n (nats v.toList) = v := by ext1 i h; simp [fit, nats, h]
theorem fit_congr {n : Nat} {x y : List Nat} (h : x.take n = y.take n) : fit n x = fit n y := by
  ext1 i hi; simpa [fit, List.getElem?_take, hi] using congrArg (fun l => BitVec.ofNat 8 (l.getD i 0)) h
theorem getD_fit {n i : Nat} (x : List Nat) (h : i < n) : (fit n x).toList.getD i 0 = .ofNat 8 (x.getD i 0) := by simp [fit, h]
theorem getD_bytes (x : List Nat) (i : Nat) : (bytes x).getD i 0 = .ofNat 8 (x.getD i 0) := by
  simp only [bytes, List.getD_eq_getElem?_getD, List.getElem?_map]; cases x[i]? <;> rfl

variable {α : Type} {m : Nat}
theorem cell_eq (z : α) (v : Vector (Vector α 256) m) {i j : Nat} (hi : i < m) (hj : j < 256) : cell z v i j = v[i][j] := by
  simp [cell, hi, hj]
theorem cell_out (z : α) (v : Vector (Vector α 256) m) {i j : Nat} (h : ¬ (i < m ∧ j < 256)) : cell z v i j = z := by
  by_cases hi : i < m <;> simp [cell, hi, show i < m → 256 ≤ j by omega]
theorem cell_rows (z : α) (f : Nat → Nat → α) {i j : Nat} (hi : i < m) (hj : j < 256) : cell z (rows m f) i j = f i j := by
  simp [cell_eq, rows, hi, hj]
theorem rows_eq {f : Nat → Nat → α} {v : Vector (Vector α 256) m} (h : ∀ i j (_ : i < m) (_ : j < 256), f i j = v[i][j]) :
    rows m f = v := by ext1 i hi; ext1 j hj; simp [rows, h i j hi hj]
theorem rows_cell (z : α) (v : Vector (Vector α 256) m) : rows m (cell z v) = v := rows_eq fun _ _ hi hj => cell_eq z v hi hj
theorem rows_congr {f g : Nat → Nat → α} (h : ∀ i j, i < m → j < 256 → f i j = g i j) : rows m f = rows m g :=
  rows_eq fun i j hi hj => by simp [rows, h i j hi hj]

theorem intToBits_eq (x a : Nat) : intToBits x a = ((List.range a).map x.testBit).map Bool.toNat := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih => simp [intToBits, ih, List.range_succ_eq_map, Nat.testBit_succ, Nat.toNat_testBit, -Nat.testBit_zero]
theorem bitsToInt_eq (X : Bits) : bitsToInt (X.map Bool.toNat) = natOfBitsLsb X := by
  induction X <;> simp_all [bitsToInt, natOfBitsLsb]
theorem bytesToBits_eq (x : List Nat) : bytesToBits x = (bitsOfBytesLsb (bytes x)).map Bool.toNat := by
  have (c : Nat) : intToBits c 8 = (bitsLsb (BitVec.ofNat 8 c)).toList.map Bool.toNat := by
    rw [intToBits_eq]
    exact congrArg _ (List.ext_getElem (by simp) fun i a _ => by
      have : i < 8 := by simpa using a
      simp [bitsLsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, this])
  simp [bytesToBits, bytes, bitsOfBytesLsb, this, List.map_flatMap, List.flatMap_map]
theorem getElem_chunks (c n : Nat) (l : List Nat) (i : Nat) (h) : (chunks c n l)[i] = (l.drop (c * i)).take c := by
  induction n generalizing l i with
  | zero => cases h
  | succ n ih => cases i <;> simp [chunks, ih, Nat.mul_succ, Nat.add_comm]
theorem nats_BitsToBytes {a : Nat} (y : Vector Bool a) : nats (BitsToBytes y).toList = bitsToBytes (y.toList.map Bool.toNat) :=
  List.ext_getElem (by simp only [length_nats, Vector.length_toList, bitsToBytes, List.length_map, length_chunks]; rfl) fun i h _ => Nat.eq_of_testBit_eq fun j => by
    have hi : i < ceilDiv a 8 := by simpa using h
    simp only [nats, bitsToBytes, List.getElem_map, getElem_chunks, ← List.map_drop, ← List.map_take, bitsToInt_eq,
      Standards.testBit_natOfBitsLsb, Vector.getElem_toList, BitVec.testBit_toNat]
    by_cases c : j < 8
    · rw [BitVec.getLsbD_eq_getElem c, getElem_BitsToBytes _ _ _ hi c]; split <;> simp [*]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [List.getElem?_take, c]

theorem pack_eq (c n : Nat) (f : Nat → Nat) : pack c n f = bitsToBytes ((List.range n).flatMap fun i => intToBits (f i) c) := by
  simp only [pack, nats_BitsToBytes, toList_flatMap, toList_IntegerToBits, intToBits_eq, List.map_flatMap, Vector.toList_range]
theorem pack_lt (c n : Nat) (f : Nat → Nat) : ∀ b ∈ pack c n f, b < 256 := by rw [pack]; exact nats_lt _
theorem field_bytes (c : Nat) (v : List Nat) (i : Nat) : field c (bytes v) i = simpleBitUnpack c v i := by
  rw [simpleBitUnpack, bytesToBits_eq, ← List.map_drop, ← List.map_take, bitsToInt_eq, field]
theorem testBit_field (c : Nat) (v : Standards.Bytes) (i j : Nat) :
    (field c v i).testBit j = (j < c && (v.getD ((i * c + j) / 8) 0).getLsbD ((i * c + j) % 8)) := by
  rw [field, Standards.testBit_natOfBitsLsb, ← Agree.Keccak.getD_bits]
  by_cases h : j < c <;> simp [h, List.getElem?_take]
theorem unpack_eq (c : Nat) (v : List Nat) (i : Nat) : unpack c v i = simpleBitUnpack c v i := Nat.eq_of_testBit_eq fun j => by
  rw [← field_bytes, testBit_field, unpack, testBit_BitsToInteger, ← Agree.Keccak.getD_bits, ← BytesToBits_eq]
  split <;> simp [*]
/-- A piece of a string that was cut or filled to N bytes reads as the piece of the string. -/
theorem field_fit {N a n : Nat} (h : a + n ≤ N) (c : Nat) (x : List Nat) (i : Nat) :
    field c (part (fit N x).toList a n) i = simpleBitUnpack c ((x.drop a).take n) i := Nat.eq_of_testBit_eq fun j => by
  rw [← field_bytes, testBit_field, testBit_field, getD_bytes, part]
  generalize (i * c + j) / 8 = p
  by_cases e : p < n <;> simp [fit, List.getElem?_take, e, show p < n → a + p < N by omega]

theorem bits_eq (c : Nat) (f : Nat → Nat) (w : R) (g : Int → Nat) (h : ∀ j (_ : j < 256), g w[j] % 2 ^ c = f j % 2 ^ c) :
    nats (BitsToBytes (w.flatMap fun x => IntegerToBits (g x) c)).toList = simpleBitPack c f := by
  rw [nats_BitsToBytes, toList_flatMap, simpleBitPack, List.map_flatMap]
  refine congrArg _ (Agree.MlKem.flatMap_eq fun i => ?_).symm
  rw [intToBits_eq, toList_IntegerToBits]
  refine congrArg _ (List.map_congr_left fun t m => ?_)
  have := congrArg (·.testBit t) (h i i.isLt)
  simpa [List.mem_range.1 m] using this.symm
theorem nats_SimpleBitPack {w : R} {b c : Nat} {h} {f : Nat → Nat} (e : bitlen b = c)
    (r : ∀ j (_ : j < 256), w[j].toNat % 2 ^ c = f j % 2 ^ c) : nats (SimpleBitPack w b h).toList = simpleBitPack c f := by
  subst e; rw [← bits_eq _ f w Int.toNat r]; simp only [SimpleBitPack, Vector.toList_cast]
theorem nats_BitPack {w : R} {a b c : Nat} {h} {f : Nat → Int} (e : bitlen (a + b) = c)
    (r : ∀ j (_ : j < 256), ((b : Int) - w[j]).toNat % 2 ^ c = (b - f j).toNat % 2 ^ c) : nats (BitPack w a b h).toList = bitPack c b f := by
  subst e; rw [bitPack, ← bits_eq _ _ w (fun x => ((b : Int) - x).toNat) r]; simp only [BitPack, Vector.toList_cast]
theorem nats_flatten {n : Nat} (g : Fin m → Vector Byte n) {f : Nat → List Nat} (h : ∀ i, nats (g i).toList = f i) :
    nats (Vector.ofFn g).flatten.toList = (List.range m).flatMap f := by
  rw [Agree.MlDsa.toList_flatten, nats, List.map_flatMap, Agree.MlDsa.range_eq, List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext h)
end OnLists
