import NistP.Protocol.Standards.BitsThm
import NistP.Protocol.Keccak
import Forms.KeccakLanes

/-!
# The executable SHAKE256 is that of FIPS 202

`Hash.shake256` works on bytes and on words of 64 bits, with tables for the offsets of ρ and the round constants. The text works on bits and
computes these tables. They give the same strings. Bytes are read as bits with the lowest bit first (`bitsOfBytesLsb`), which is the rule of
appendix B.1 (`Standards.Fips202.h2b_eq` in note 000014).
-/
namespace NistP.Tie
open Hash Standards Standards.Fips202 Agree.Lanes

private theorem getD_range {α : Type} {n i : ℕ} (h : i < n) (f : ℕ → α) (d : α) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD, h]

private theorem getD_zipWith (f : UInt64 → UInt64 → UInt64) {a b : List UInt64} {i : ℕ} (ha : i < a.length) (hb : i < b.length) :
    (List.zipWith f a b).getD i 0 = f (a.getD i 0) (b.getD i 0) := by
  simp [List.getD, List.getElem?_zipWith, ha, hb]

/-! ## The permutation -/

private theorem ubit_rotl (x : UInt64) (r : ℕ) (hr : r < 64) (z : ℕ) (hz : z < 64) :
    ubit (Keccak.rotl x (.ofNat r)) z = ubit x ((z + 64 - r) % 64) := by
  rw [← ubit_rot_ofNat x hr (toNat_sub hr) hz, Keccak.rotl]
  split
  next h => simp [h, show x >>> 64 = x from UInt64.toBitVec_inj.1 (by simp)]
  · rfl

private theorem round_eq (a : Keccak.State) (k : UInt64) : let o := Keccak.iota k (Keccak.chi (Keccak.pi (Keccak.rho (Keccak.theta a))))
    o.length = 25 ∧ ∀ j < 25, ∀ z < 64, ubit (o.getD j 0) z = round (fun j => ubit (a.getD j 0)) k.toNat j z := by
  have build (f) (j) (h : j < 25) : (Keccak.build f).getD j 0 = f (j % 5) (j / 5) := getD_range h ..
  have len (f) : (Keccak.build f).length = 25 := by simp [Keccak.build]
  have offsets : ∀ i < 25, Keccak.offsets.getD i 0 = .ofNat (Agree.Keccak.offsets.getD i 0) := by decide
  have iota (c : Keccak.State) (h : c.length = 25) : (Keccak.iota k c).length = 25 ∧
      ∀ j, (Keccak.iota k c).getD j 0 = c.getD j 0 ^^^ if j = 0 then k else 0 := by
    cases c with
    | nil => cases h
    | cons w c => exact ⟨h, fun j => by cases j <;> simp [Keccak.iota]⟩
  refine ⟨(iota _ (len _)).1, word_round (b := ((Keccak.pi (Keccak.rho (Keccak.theta a))).getD · 0)) (fun x r => Keccak.rotl x (.ofNat r)) ubit_rotl
    (fun _ _ => rfl) (fun j hj => ?_) fun j hj => ?_⟩
  · have := source_lt j
    rw [Keccak.pi, build _ _ hj, Keccak.lane, Nat.mod_mod, ← source, Keccak.rho, Keccak.theta, getD_zipWith _ (by rwa [len]) this, offsets _ this,
      build _ _ this, getD_range (Nat.mod_lt _ (by decide)), getD_range (Nat.mod_lt _ (by decide)), getD_range (Nat.mod_lt _ (by decide))]
    simp only [Keccak.lane, Nat.mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt (show source j / 5 < 5 by omega), Nat.mod_add_div, UInt64.xor_assoc]
    rfl
  · rw [Keccak.chi, (iota _ (len _)).2, build _ _ hj]
    simp only [Keccak.lane, Nat.mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt (show j / 5 < 5 by omega), Nat.mod_add_div, Nat.mul_comm 5, Nat.add_comm (j / 5 * 5),
      Nat.mod_add_div']

private theorem permute_eq {a : Keccak.State} (h : a.length = 25) :
    (Keccak.permute a).length = 25 ∧ lanes (bv (Keccak.permute a)) = KECCAK_p 1600 24 (lanes (bv a)) := by
  simp only [lanes_bv]
  exact foldl_eq (fun a j => ubit (a.getD j 0)) UInt64.toNat _ (·.length = 25) (fun a k _ _ => round_eq a k) le_rfl (cs := Keccak.roundConstants) (by decide) a h

private theorem toLib_bytes (a : Keccak.State) : toLib (Keccak.bytes a) = bytes (bv a) := by
  have word (w : UInt64) : toLib (beBytes 8 w.toNat).reverse = (bytesLE (n := 8) w.toBitVec).toList := by
    rw [toLib, List.map_reverse, ← toLib, toLib_beBytes, bytesBE, Vector.toList_reverse, List.reverse_reverse]; simp
  simp only [← word, Keccak.bytes, bytes, toLib, List.map_flatMap, List.flatMap_map]

private theorem bits_bytes {a : Keccak.State} (h : a.length = 25) : bitsOfBytesLsb (toLib (Keccak.bytes a)) = (lanes (bv a)).toList :=
  List.ext_getElem (by simp [toLib_bytes, length_bytes, h]) fun i _ hi => by
    rw [List.getElem_eq_getD false, Agree.Keccak.getD_bits, toLib_bytes, Vector.getElem_toList, getElem_lanes]

/-- STATUS: On a state of 25 words, read as 1600 bits with the lowest bit of the first word first, the
executable permutation is `KECCAK-p[1600, 24]` of FIPS 202. -/
theorem keccakP_eq {a : Keccak.State} (h : a.length = 25) : ∃ S : Vector Bool 1600, S.toList = bitsOfBytesLsb (toLib (Keccak.bytes a)) ∧
    (KECCAK_p 1600 24 S).toList = bitsOfBytesLsb (toLib (Keccak.bytes (Keccak.permute a))) :=
  ⟨_, (bits_bytes h).symm, by rw [bits_bytes (permute_eq h).1, (permute_eq h).2]⟩

/-! ## The sponge -/

private theorem add_eq {a : Keccak.State} (h : a.length = 25) (X : Bytes) : let b := List.zipWith (· ^^^ ·) a (Keccak.lanes X)
    b.length = 25 ∧ ∀ i (hi : i < 1600), (lanes (bv b))[i] = ((lanes (bv a))[i] ^^ ((toLib X).getD (i / 8) 0).getLsbD (i % 8)) := by
  have len : (Keccak.lanes X).length = 25 := by simp [Keccak.lanes, pieces_eq]
  refine ⟨by simp [h, len], fun i hi => ?_⟩
  simp only [lanes_bv, getElem_str]
  rw [getD_zipWith _ (by omega) (by omega), ubit_xor, Keccak.lanes, pieces_eq, List.map_map, getD_range (by omega), ubit_eq (Function.comp ..),
    Function.comp, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow, ← natOfBytesBE_toLib, natOfBytesBE, toLib, List.map_reverse, List.reverse_reverse,
    testBit_natOfBytesLE, show i / 8 = 8 * (i / 64) + i % 64 / 8 by omega]
  simp [toLib, List.getElem?_take, show i % 64 / 8 < 8 by omega, show i % 64 < 64 by omega]

/-- The state from which byte `i` of the output is taken. -/
private def state (m : Bytes) (i : ℕ) : Keccak.State := Nat.repeat Keccak.permute (i / 136) (Keccak.absorb 136 (Keccak.pad 136 0x1f m))

private theorem state_eq (m : Bytes) (i : ℕ) : (state m i).length = 25 ∧ ∀ n (hi : i < n) j (hj : j < 8),
    (lanes (bv (state m i)))[8 * (i % 136) + j] = (SHAKE256 (bitsOfBytesLsb (toLib m)) (8 * n))[8 * i + j] := by
  have zero : lanes (bv (.replicate 25 0)) = Standards.zeros 1600 := Vector.ext fun i _ => by
    rw [lanes_bv, getElem_str, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp [ubit]
  rw [state, Keccak.absorb, pieces_eq, List.foldl_map]
  simp only [SHAKE256, KECCAK]
  refine Agree.Keccak.sponge_eq (F := KECCAK_p 1600 24) (r := 136) (by decide) UInt8.toBitVec (fun a => lanes (bv a)) (·.length = 25) ⟨rfl, zero⟩
    (fun _ => permute_eq) (fun _ h X _ => add_eq h X) (d := 0x1f) (t := [true, true, true, true]) (by decide +kernel) (toLib m) _ ?_ i
  have := Nat.mod_lt m.length (show 0 < 136 by decide)
  simp only [Keccak.pad, Agree.Keccak.pad, length_toLib, show 136 - m.length % 136 = 1 ↔ 136 - 1 - m.length % 136 = 0 by omega,
    show 136 - m.length % 136 - 2 = 136 - 1 - m.length % 136 - 1 by omega]
  split <;> simp [toLib, zeros]

private theorem squeeze_eq (k : ℕ) (a : Keccak.State) (h : a.length = 25) : Keccak.squeeze 136 k a =
    (List.range (136 * k)).map fun i => (Keccak.bytes (Nat.repeat Keccak.permute (i / 136) a)).getD (i % 136) 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have len : (Keccak.bytes a).length = 200 := by rw [← length_toLib, toLib_bytes, length_bytes, List.length_map, h]
    have again (n) : Nat.repeat Keccak.permute n (Keccak.permute a) = Nat.repeat Keccak.permute (n + 1) a := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Nat.repeat, ih]; rfl
    rw [Keccak.squeeze, ih _ (permute_eq h).1, Nat.mul_succ, Nat.add_comm, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.ext_getElem (by simp [len]) fun i hi _ => ?_
      have : i < 136 := by simp at hi; omega
      simp [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.repeat, show i < (Keccak.bytes a).length by omega]
    · exact List.map_congr_left fun i _ => by rw [again, Function.comp, Nat.add_div_left _ (by decide), Nat.add_mod_left]

private theorem shake256_range (m : Bytes) (n : ℕ) : shake256 m n = (List.range n).map fun i => (Keccak.bytes (state m i)).getD (i % 136) 0 := by
  rw [shake256, squeeze_eq _ (Keccak.absorb ..) (state_eq m 0).1, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]; rfl

/-- STATUS: For every byte string `m` and every length `len`, SHAKE256 as FIPS 202 writes it on bits, on the bits of `m` and for `8 len` bits
of output, gives the bits of `Hash.shake256 m len`. Bytes are read as bits by the rule of its appendix B.1. -/
theorem shake256_eq (m : Bytes) (len : ℕ) :
    bitsOfBytesLsb (toLib (shake256 m len)) = (SHAKE256 (bitsOfBytesLsb (toLib m)) (8 * len)).toList := by
  rw [← bitsOfBytesLsb_bytesOfBitsLsb, shake256_range, toLib, List.map_map]
  refine congrArg _ (Agree.Keccak.take_eq _ _ fun i hi j hj => ?_)
  rw [← (state_eq m i).2 len hi j hj, getElem_lanes, ← toLib_bytes, show (8 * (i % 136) + j) / 8 = i % 136 by omega,
    show (8 * (i % 136) + j) % 8 = j by omega]
  simp only [Function.comp, toLib, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (Keccak.bytes _)[i % 136]? <;> rfl

/-- STATUS: `shake256 m len` has `len` bytes, and shorter outputs are prefixes of longer ones. -/
theorem shake256_prefix (m : Bytes) {len len' : ℕ} (h : len ≤ len') :
    (shake256 m len).length = len ∧ shake256 m len = (shake256 m len').take len := by
  simp only [shake256_range, ← List.map_take, List.take_range, Nat.min_eq_left h, List.length_map, List.length_range, and_self]

end NistP.Tie
