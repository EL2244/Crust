import Bridge.Base
/-! The encodings of sections 7.1 and 7.2, without hints. -/
namespace Bridge
open MlDsa PQ.Spec Sig

theorem intToBits_eq : ∀ a x, Encode.intToBits x a = Dsa.integerToBits x a
  | 0, _ => rfl
  | a + 1, x => by rw [Encode.intToBits, Dsa.integerToBits, intToBits_eq a]
theorem bitsToInt_eq : ∀ l, Encode.bitsToInt l = Dsa.bitsToInteger l
  | [] => rfl
  | b :: l => by rw [Encode.bitsToInt, bitsToInt_eq l, Nat.add_comm]; rfl
theorem chunks_eq (c : Nat) : ∀ n l, Encode.chunks c n l = Dsa.pieces c n l
  | 0, _ => rfl
  | n + 1, l => by rw [Encode.chunks, Dsa.pieces, chunks_eq c n]
theorem bitsToBytes_eq {y : List Nat} (h : Encode.Bits y) : Encode.bitsToBytes y = nat (Dsa.bitsToBytes y) := by
  rw [← nat_byt (Encode.bitsToBytes_lt y h)]
  simp only [Encode.bitsToBytes, Dsa.bitsToBytes, byt, List.map_map, chunks_eq, Function.comp_def, bitsToInt_eq]
theorem bytesToBits_eq (v : List Byte) : Encode.bytesToBits (nat v) = Dsa.bytesToBits v := by
  simp only [Encode.bytesToBits, Dsa.bytesToBits, nat, List.flatMap_map, intToBits_eq]

theorem pack_eq' (c : Nat) {f : Nat → Nat} (g : Int → Nat) {w : Dsa.Poly} (h : ∀ j < 256, f j = g (w.at j)) :
    Encode.simpleBitPack c f = nat (Dsa.bitsToBytes (w.toList.flatMap fun x => Dsa.integerToBits (g x) c)) := by
  rw [Encode.simpleBitPack, bitsToBytes_eq (Encode.bits_flatMap _ _ _), toList_eq, List.flatMap_map,
    Encode.flatMap_congr' fun j hj => by rw [intToBits_eq, h j (List.mem_range.1 hj)]]
theorem unpack_eq' (c : Nat) (v : List Byte) {j : Nat} (hj : j < 256) :
    Encode.simpleBitUnpack c (nat v) j = Dsa.bitsToInteger ((Dsa.pieces c 256 (Dsa.bytesToBits v)).toArray.getD j []) := by
  rw [Encode.simpleBitUnpack, bitsToInt_eq, bytesToBits_eq, pieces_eq, Nat.mul_comm]
  simp [hj, part]

theorem simpleBitPack_eq {c b : Nat} (hc : c = Dsa.bitlen b) {f : Nat → Nat} {w : Dsa.Poly} (h : ∀ j < 256, f j = (w.at j).toNat) :
    Encode.simpleBitPack c f = nat (Dsa.simpleBitPack w b) := hc ▸ pack_eq' _ Int.toNat h
theorem bitPack_eq {c a b : Nat} {b' : Int} (hc : c = Dsa.bitlen (a + b)) (hb : b' = b) {f : Nat → Int} {w : Dsa.Poly}
    (h : ∀ j < 256, f j = w.at j) : Encode.bitPack c b' f = nat (Dsa.bitPack w a b) :=
  hc ▸ hb ▸ pack_eq' _ (fun x => ((b : Int) - x).toNat) fun j hj => by rw [h j hj]
theorem simpleBitUnpack_eq {c b : Nat} (hc : c = Dsa.bitlen b) (v : List Byte) {j : Nat} (hj : j < 256) :
    (Encode.simpleBitUnpack c (nat v) j : Int) = (Dsa.simpleBitUnpack v b).at j := by
  rw [hc, unpack_eq' _ _ hj, Dsa.simpleBitUnpack, at_poly _ hj]
theorem bitUnpack_eq {c a b : Nat} {b' : Int} (hc : c = Dsa.bitlen (a + b)) (hb : b' = b) (v : List Byte) {j : Nat} (hj : j < 256) :
    Encode.bitUnpack c b' (nat v) j = (Dsa.bitUnpack v a b).at j := by
  rw [hc, hb, Encode.bitUnpack, unpack_eq' _ _ hj, Dsa.bitUnpack, at_poly _ hj]

theorem w1Encode_eq {f : Nat → Nat → Int} {w : Nat → Dsa.Poly} (h : ∀ i < P.k, ∀ j < 256, f i j = (w i).at j)
    (r : ∀ i j, f i j < (8380417 - 1) / (2 * P.γ2)) :
    Encode.w1Encode f = nat (Dsa.w1Encode P ((List.range P.k).map w)) := by
  rw [Dsa.w1Encode, List.flatMap_map, nat_flatMap, Encode.w1Encode_rows]
  exact Encode.flatMap_congr' fun i hi => simpleBitPack_eq (by decide) fun j hj => by
    have := r i j
    rw [← h i (List.mem_range.1 hi) j hj]
    simp only [P, Dsa.mldsa44, Dsa.mldsa65, Dsa.mldsa87, Dsa.q] at this; omega
theorem pkEncode_eq {ρ : List Byte} (l : ρ.length = 32) {f : Nat → Nat → Nat} {w : Nat → Dsa.Poly} (h : ∀ i < P.k, ∀ j < 256, f i j = ((w i).at j).toNat) :
    Codec.pkEncode (nat ρ) f = nat (Dsa.pkEncode ρ ((List.range P.k).map w)) := by
  rw [Dsa.pkEncode, List.flatMap_map, nat_append, nat_flatMap, Codec.pkEncode_eq (by rwa [length_nat]) (nat_lt _)]
  exact congrArg _ (Encode.flatMap_congr' fun i hi => simpleBitPack_eq (by decide) (h i (List.mem_range.1 hi)))

end Bridge
