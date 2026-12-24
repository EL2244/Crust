import Prog.Math.Big
import Calls.Bytes
/-! Packing: lengths, round trips, and the encodings of FIPS 204 as packings of flat vectors. -/
namespace Threshold.Pm
open Threshold.Spec Sig.Encode
open E2E (Y bytesOf Rho Wv ofFin tab rhoBytes)
variable {c n : Nat} {f g : Nat → Nat} {b : List Nat}

theorem length_pack (h : c * n % 8 = 0) : (pack c n f).length = c * n / 8 := by
  rw [pack_eq, List.length_map, List.length_range, Nat.mul_comm n]; omega
theorem pack_bytes : Threshold.IsBytes (pack c n f) := OnLists.pack_lt _ _ _
theorem pack_congr (h : ∀ i, i < n → f i = g i) : pack c n f = pack c n g := by
  rw [OnLists.pack_eq, OnLists.pack_eq, flatMap_congr' fun i hi => by rw [h i (List.mem_range.1 hi)]]
theorem unpack_lt (o k : Nat) : unpack c b o k < 2 ^ c := unpack_bits .. ▸ simpleBitUnpack_lt ..
theorem unpack_pack (h : c * n % 8 = 0) {i : Nat} (hi : i < n) : unpack c (pack c n f) 0 i = f i % 2 ^ c := by
  rw [unpack_bits, List.drop_zero, simpleBitUnpack, OnLists.pack_eq,
    bytesToBits_bitsToBytes (c * n / 8) _ (by rw [length_bits, Nat.mul_comm n]; omega) (bits_flatMap _ _ _)]
  have := block_of_flatMap (List.range n) (fun i => intToBits (f i) c) c (fun i => length_intToBits _ _) [] i
    (by simpa using hi)
  rw [List.append_nil, List.getElem_range] at this
  rw [this, bitsToInt_intToBits]
theorem pack_unpack (h : 8 * b.length = c * n) (hb : Threshold.IsBytes b) : pack c n (unpack c b 0) = b := by
  have l : (bytesToBits b).length = n * c := by rw [length_bytesToBits, Nat.mul_comm n]; omega
  rw [OnLists.pack_eq, flatMap_congr' (g := fun i => ((bytesToBits b).drop (i * c)).take c) fun i hi => by
    have m : (i + 1) * c ≤ n * c := Nat.mul_le_mul_right _ (List.mem_range.1 hi)
    have len : (((bytesToBits b).drop (i * c)).take c).length = c := by
      rw [List.length_take, List.length_drop, l]; rw [Nat.succ_mul] at m; omega
    have := intToBits_bitsToInt _ (((bits_flatMap b id 8).drop (i * c)).take c)
    rw [unpack_bits]; exact (congrArg (intToBits _) len.symm).trans this,
    flatMap_blocks c n _ l, bitsToBytes_bytesToBits b hb]
/-- Value k depends only on the bytes that hold it. -/
theorem unpack_slice {o m k : Nat} (h : c * (k + 1) ≤ 8 * m) : unpack c ((b.drop o).take m) 0 k = unpack c b o k := by
  have e : k * c + c ≤ m * 8 := by rw [Nat.mul_succ, Nat.mul_comm c k] at h; omega
  rw [unpack_eq, unpack_eq, List.length_take, List.length_drop, Nat.sub_zero]
  by_cases l : m ≤ b.length - o
  · rw [Nat.min_eq_left l, big_stable l e]
    congr 2
    exact big_congr fun p hp => by simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hp]
  · rw [Nat.min_eq_right (by omega)]
    congr 2
    exact big_congr fun p hp => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show p < m by omega)]
theorem chunks_append (k m : Nat) (a b : List Nat) (h : a.length = 8 * k) :
    chunks 8 (k + m) (a ++ b) = chunks 8 k a ++ chunks 8 m b := by
  induction k generalizing a with
  | zero => rw [List.eq_nil_of_length_eq_zero h, Nat.zero_add]; rfl
  | succ k ih =>
    rw [show k + 1 + m = k + m + 1 by omega, chunks, chunks, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih _ (by rw [List.length_drop]; omega)]; rfl
theorem pack_add (m : Nat) (h : c * n % 8 = 0) : pack c (n + m) f = pack c n f ++ pack c m fun i => f (n + i) := by
  rw [OnLists.pack_eq, OnLists.pack_eq, OnLists.pack_eq, List.range_add, List.flatMap_append, List.flatMap_map, bitsToBytes, bitsToBytes, bitsToBytes,
    List.length_append, length_bits, length_bits, ← List.map_append, Nat.mul_comm n,
    ← chunks_append _ _ _ _ (by rw [length_bits, Nat.mul_comm n]; omega),
    show (c * n + m * c + 7) / 8 = (c * n + 7) / 8 + (m * c + 7) / 8 by omega]
theorem pack_rows (c k : Nat) (f : Nat → Nat) :
    (List.range k).flatMap (fun i => simpleBitPack c fun j => f (256 * i + j)) = pack c (256 * k) f := by
  induction k with
  | zero => simp [pack_eq]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.mul_succ,
      pack_add 256 (by rw [Nat.mul_left_comm]; omega), OnLists.pack_eq c 256]; rfl
theorem rows_eq (c k : Nat) (F : Nat → Nat → Nat) :
    (List.range k).flatMap (fun i => simpleBitPack c (F i)) = pack c (256 * k) fun n => F (n / 256) (n % 256) := by
  rw [← pack_rows]
  exact flatMap_congr' fun i _ => (OnLists.pack_eq ..).symm.trans ((pack_congr (c := c) (n := 256) fun j hj => by
    rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]).trans (OnLists.pack_eq ..))
theorem w1Encode_eq (w : Nat → Nat → Int) : w1Encode w = pack 6 1024 fun n => (w (n / 256) (n % 256)).toNat % 44 :=
  (Sig.Encode.w1Encode_rows w).trans (rows_eq 6 4 _)
theorem w1Encode_high (A : Nat → Nat → Sig.Assemble.Rq) (wt : Nat → Nat → Int) (k : Nat) : w1Encode (Sig.Assemble.w1Of A wt k) =
    pack 6 1024 fun n => (Sig.Assemble.w1Of A wt k (n / 256) (n % 256)).toNat :=
  (w1Encode_eq _).trans (pack_congr fun n _ => Nat.mod_eq_of_lt (by
    have := Sig.Pack.high_range (Sig.Assemble.pk A wt k (n / 256) (n % 256)); unfold Sig.Assemble.w1Of; omega))
theorem sigEncode_eq {ct : List Nat} (hc : ct.length = 32) (hb : Threshold.IsBytes ct) (z : Nat → Nat → Int) {h : Nat → Nat → Bool}
    (hw : weight h ≤ 80) : sigEncode ct z h =
    ct ++ (pack 18 1024 (fun n => (131072 - z (n / 256) (n % 256)).toNat) ++ hintBitPack h) := by
  rw [Sig.Encode.sigEncode_rows hc hb z hw, ← rows_eq 18 4 fun i j => (131072 - z i j).toNat]; rfl
theorem length_rho (ρ : Rho) : (rhoBytes ρ).length = 32 := by simp [rhoBytes, tab]
theorem rho_bytes (ρ : Rho) : Threshold.IsBytes (rhoBytes ρ) := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; omega
end Threshold.Pm
