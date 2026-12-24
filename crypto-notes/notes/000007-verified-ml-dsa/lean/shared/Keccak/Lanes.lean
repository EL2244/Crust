import Keccak.Bytes
import Forms.Keccak
import Standards.Fips203.Lemmas
/-! Keccak on lanes, the form in which proofs on code compute, and its equality with FIPS 202. A state has 25 lanes of 64 bits;
byte p of the state string is byte p mod 8 of lane ⌊p / 8⌋, low byte first. -/
namespace Keccak

abbrev State := Array Nat
/-- A[x, y], with x and y read modulo 5. -/
def lane (A : State) (x y : Nat) : Nat := A.getD (x % 5 + 5 * (y % 5)) 0
def lanes (f : Nat → Nat → Nat) : State := Array.ofFn (n := 25) fun i => f (i % 5) (i / 5)
def rotl (v n : Nat) : Nat := v <<< n % 2 ^ 64 ||| v >>> (64 - n)

/-- Algorithm 1. -/
def theta (A : State) : State :=
  let C := fun x => lane A x 0 ^^^ lane A x 1 ^^^ lane A x 2 ^^^ lane A x 3 ^^^ lane A x 4
  lanes fun x y => lane A x y ^^^ (C (x + 4) ^^^ rotl (C (x + 1)) 1)
/-- Algorithm 2, the offsets: 0 at (0, 0), and (t + 1)(t + 2)/2 at step t of the walk from (1, 0). -/
def offsets : State :=
  ((List.range 24).foldl (fun (r, x, y) t => (r.setIfInBounds (x + 5 * y) ((t + 1) * (t + 2) / 2 % 64), y, (2 * x + 3 * y) % 5))
    (Array.replicate 25 0, 1, 0)).1
def rho (A : State) : State := lanes fun x y => rotl (lane A x y) (lane offsets x y)
/-- Algorithms 3 and 4. -/
def pi (A : State) : State := lanes fun x y => lane A (x + 3 * y) x
def chi (A : State) : State := lanes fun x y => lane A x y ^^^ ((lane A (x + 1) y ^^^ (2 ^ 64 - 1)) &&& lane A (x + 2) y)
/-- Algorithm 5; bit i of the number is R[i]. -/
def rc (t : Nat) : Nat := Nat.repeat (fun R => if 2 * R < 256 then 2 * R else 2 * R ^^^ 0x171) (t % 255) 1 % 2
/-- Algorithm 6. -/
def roundConstant (i : Nat) : Nat := ((List.range 7).map fun j => rc (j + 7 * i) * 2 ^ (2 ^ j - 1)).sum
def iota (i : Nat) (A : State) : State := lanes fun x y => if x = 0 ∧ y = 0 then lane A 0 0 ^^^ roundConstant i else lane A x y
/-- Algorithm 7 at b = 1600 with 24 rounds. -/
def round (A : State) (i : Nat) : State := iota i (chi (pi (rho (theta A))))
def f (A : State) : State := (List.range 24).foldl round A

def byte (A : State) (p : Nat) : Nat := A.getD (p / 8) 0 >>> (8 * (p % 8)) % 256
def xorByte (A : State) (p b : Nat) : State := A.modify (p / 8) (· ^^^ (b % 256) <<< (8 * (p % 8)))
def xorBlock (A : State) (P : List Nat) : State := P.zipIdx.foldl (fun A (b, p) => xorByte A p b) A
/-- Algorithm 8, steps 5 and 6, on n blocks. -/
def absorb (rate : Nat) : Nat → State → List Nat → State
  | 0, A, _ => A
  | n + 1, A, P => absorb rate n (f (xorBlock A (P.take rate))) (P.drop rate)
/-- Algorithm 8: byte p of the output. -/
def sponge (rate d : Nat) (M : List Nat) (p : Nat) : Nat :=
  let P := pad rate d M
  byte (Nat.repeat f (p / rate) (absorb rate (P.length / rate) (Array.replicate 25 0) P)) (p % rate)


/-! ## Equality with the standard -/
namespace Lanes
open Standards OnLists
open Fips202 hiding absorb rc
open Agree.Keccak (Cube arr arr_congr string constants Suffix)

def view (A : State) : Cube := fun x y z => (lane A x y).testBit z

def Fits (A : State) : Prop := A.size = 25 ∧ ∀ i, A.getD i 0 < 2 ^ 64

theorem lane_lanes (g) {x y : Nat} (hx : x < 5) (hy : y < 5) : lane (lanes g) x y = g x y := by
  have : x + 5 * y < 25 := by omega
  simp [lane, lanes, Nat.mod_eq_of_lt, hx, hy, this, Nat.add_mul_div_left, Nat.div_eq_of_lt hx]

theorem fits_lanes {g} (h : ∀ x < 5, ∀ y < 5, g x y < 2 ^ 64) : Fits (lanes g) :=
  ⟨by simp [lanes], fun i => by
    by_cases c : i < 25 <;> simp [lanes, c]
    exact h _ (by omega) _ (by omega)⟩

theorem testBit_rotl {v : Nat} (hv : v < 2 ^ 64) {n z : Nat} (hn : n < 64) (hz : z < 64) :
    (rotl v n).testBit z = v.testBit ((z + 64 - n) % 64) := by
  rw [rotl, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : z < n
  · simp [show ¬ n ≤ z by omega]; congr 1; omega
  · rw [Nat.testBit_lt_two_pow (i := 64 - n + z) (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [show n ≤ z by omega, hz]; congr 1; omega

theorem rotl_lt {v : Nat} (hv : v < 2 ^ 64) (n : Nat) : rotl v n < 2 ^ 64 :=
  Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) hv)

theorem round_eq (A : State) (hA : Fits A) (i : Nat) (hi : i < 24) :
    Fits (round A i) ∧ arr (view (round A i)) = Rnd (arr (view A)) i := by
  have X {x y} := @Nat.xor_lt_two_pow x y 64
  have m (A x y) : lane A (x % 5) y = lane A x y := by simp [lane]
  have θ (A) (h : Fits A) : Fits (theta A) ∧ arr (view (theta A)) = θ (arr (view A)) := by
    have c (x) : lane A x 0 ^^^ lane A x 1 ^^^ lane A x 2 ^^^ lane A x 3 ^^^ lane A x 4 < 2 ^ 64 :=
      X (X (X (X (h.2 _) (h.2 _)) (h.2 _)) (h.2 _)) (h.2 _)
    refine ⟨by simp only [theta]; exact fits_lanes fun _ _ _ _ => X (h.2 _) (X (c _) (rotl_lt (c _) 1)), ?_⟩
    rw [← Agree.Keccak.theta_eq]
    refine arr_congr fun x hx y hy z hz => ?_
    simp only [view, theta, lane_lanes _ hx hy, Nat.testBit_xor, testBit_rotl (c _) (by decide : 1 < 64) hz,
      Agree.Keccak.theta, Agree.Keccak.parity, m]
  have o : ∀ x < 5, ∀ y < 5, lane offsets x y = Agree.Keccak.offsets.getD (x + 5 * y) 0 := by decide +kernel
  have ρ (A) (h : Fits A) : Fits (rho A) ∧ arr (view (rho A)) = ρ (arr (view A)) :=
    ⟨fits_lanes fun _ _ _ _ => rotl_lt (h.2 _) _, Agree.Keccak.rho_eq _ ▸ arr_congr fun x hx y hy z hz => by
      rw [view, rho, lane_lanes _ hx hy, o x hx y hy]
      exact testBit_rotl (h.2 _) (Agree.Keccak.offsets_lt _ (by omega)) hz⟩
  have π (A) (h : Fits A) : Fits (pi A) ∧ arr (view (pi A)) = π (arr (view A)) :=
    ⟨fits_lanes fun _ _ _ _ => h.2 _, Agree.Keccak.pi_eq _ ▸ arr_congr fun x hx y hy z hz => by
      simp only [view, pi, lane_lanes _ hx hy, Agree.Keccak.pi, m]⟩
  have χ (A) (h : Fits A) : Fits (chi A) ∧ arr (view (chi A)) = χ (arr (view A)) :=
    ⟨fits_lanes fun _ _ _ _ => X (h.2 _) (Nat.and_lt_two_pow _ (h.2 _)),
      Agree.Keccak.chi_eq _ ▸ arr_congr fun x hx y hy z hz => by
        simp only [view, chi, lane_lanes _ hx hy, Agree.Keccak.chi, m, Nat.testBit_xor, Nat.testBit_and,
          Nat.testBit_two_pow_sub_one, hz, decide_true, Bool.xor_true]⟩
  have c : ∀ i < 24, roundConstant i = constants.getD i 0 ∧ roundConstant i < 2 ^ 64 := by decide +kernel
  obtain ⟨h1, e1⟩ := θ A hA; obtain ⟨h2, e2⟩ := ρ _ h1; obtain ⟨h3, e3⟩ := π _ h2; obtain ⟨h4, e4⟩ := χ _ h3
  rw [Rnd, ← e1, ← e2, ← e3, ← e4, ← Agree.Keccak.iota_eq _ hi, round]
  generalize chi _ = A at h4
  refine ⟨fits_lanes fun x _ y _ => by split; exact X (h4.2 _) (c i hi).2; exact h4.2 _,
    arr_congr fun x hx y hy z hz => ?_⟩
  simp only [view, iota, lane_lanes _ hx hy, Agree.Keccak.iota, (c i hi).1]
  split
  next h => rw [h.1, h.2, Nat.testBit_xor]
  next => rfl

theorem getElem_view (A : State) (i : Nat) (h : i < 1600) :
    (string (view A))[i] = (A.getD (i / 64) 0).testBit (i % 64) := by
  rw [Agree.Keccak.getElem_string, view, lane]; congr 2; omega

/-- On states of 25 numbers below `2 ^ 64`; bit `i` of the string is bit `i mod 64` of entry `⌊i / 64⌋`. -/
theorem f_eq (A : State) (h : Fits A) : Fits (f A) ∧ string (view (f A)) = KECCAK_p 1600 24 (string (view A)) := by
  simpa only [Nat.sub_self, Nat.zero_add, f] using Agree.Keccak.rounds_eq view Fits round round_eq (Nat.le_refl 24) A h

theorem xorByte_eq (A : State) (h : Fits A) (b p : Nat) (hp : p < 200) : Fits (xorByte A p b) ∧ ∀ i (hi : i < 1600),
    (string (view (xorByte A p b)))[i] = ((string (view A))[i] ^^ (i / 8 = p && (BitVec.ofNat 8 b).getLsbD (i % 8))) := by
  have e (i) : (xorByte A p b).getD i 0 =
      if i = p / 8 then A.getD i 0 ^^^ (b % 2 ^ 8) <<< (8 * (p % 8)) else A.getD i 0 := by
    have := h.1
    simp only [xorByte, Array.getD_eq_getD_getElem?, Array.getElem?_modify, @eq_comm _ i]
    split
    · rw [Array.getElem?_eq_getElem (by omega)]; rfl
    · rfl
  refine ⟨⟨by simpa [xorByte] using h.1, fun i => ?_⟩, fun i hi => ?_⟩
  · rw [e]; split
    · refine Nat.xor_lt_two_pow (h.2 i) (Nat.lt_pow_two_of_testBit _ fun j hj => ?_)
      rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, decide_eq_false (p := _ < 8) (by omega)]; simp
    · exact h.2 i
  · rw [getElem_view, getElem_view, e, BitVec.getLsbD_ofNat]
    by_cases c : i / 8 = p
    · simp [c, show i / 64 = p / 8 by omega, Nat.testBit_mod_two_pow, show i % 64 - 8 * (p % 8) = i % 8 by omega,
        show 8 * (p % 8) ≤ i % 64 by omega, -Nat.reducePow]
    · split <;> simp [c, Nat.testBit_mod_two_pow, -Nat.reducePow]
      by_cases 8 * (p % 8) ≤ i % 64 <;> simp [*, show 8 * (p % 8) ≤ i % 64 → ¬ i % 64 - 8 * (p % 8) < 8 by omega]

theorem absorb_eq (r n : Nat) (A : State) (P : List Nat) : absorb r n A P =
    (List.range n).foldl (fun A i => f (xorBlock A ((P.drop (r * i)).take r))) A := by
  induction n generalizing A P with
  | zero => rfl
  | succ n ih => simp [absorb, ih, List.range_succ_eq_map, List.foldl_map, Nat.mul_succ, Nat.add_comm]


theorem val_byte {n : Nat} (S : Vector Bool (8 * n)) {i j : Nat} (hi : i < n) (hj : j < 8) :
    (bytesOfBitsLsb S)[i].toFin.val.testBit j = S[8 * i + j] := Fips203.getElem_bytesOfBitsLsb _ _ _ hi hj
attribute [local irreducible] bytesOfBitsLsb in
set_option maxRecDepth 4000 in
theorem val_of (S : Vector Bool 1600) (i : Fin 200) {j : Nat} (hj : j < 8) : (St.of S i).val.testBit j = S[8 * i.val + j] := by
  have := val_byte (n := 200) S i.isLt hj
  simpa only [St.of, Fin.getElem_fin] using this
theorem val_octet (F : (d : Nat) → Vector Bool d) (p : Nat) {j : Nat} (hj : j < 8) :
    (octet F p).val.testBit j = (F (8 * (p + 1)))[8 * p + j] := by
  unfold octet; exact Fips203.getElem_bytesOfBitsLsb _ _ _ (by omega) hj
theorem octet_ext {x y : Nat} (hx : x < 256) (hy : y < 256) (h : ∀ j < 8, x.testBit j = y.testBit j) : x = y :=
  Nat.eq_of_testBit_eq fun j => if c : j < 8 then h j c else by
    have : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
theorem octets_bits (Y : Bytes) : octets (bitsOfBytesLsb Y) = nats Y := by
  have e : ∀ b : BitVec 8, (bitsLsb b).toList = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]] := by decide +kernel
  induction Y with
  | nil => rfl
  | cons b Y ih =>
    have := natOfBitsLsb_bitsLsb b
    rw [show bitsOfBytesLsb (b :: Y) = (bitsLsb b).toList ++ bitsOfBytesLsb Y from rfl, e] at *
    exact congr (congrArg _ this) ih
theorem suffix_ok : ∀ d < 128, 0 < d → Suffix (.ofNat 8 d) (suffix d) := by decide +kernel
end Lanes
open Standards OnLists Lanes
open Fips202 hiding absorb rc

theorem pad_eq {r d : Nat} (hr : 0 < r) (hd : 0 < d ∧ d < 128) (M : List Nat) : pad r d M =
    M ++ if r - M.length % r = 1 then [d + 0x80] else d :: List.replicate (r - M.length % r - 2) 0 ++ [0x80] := by
  have : NeZero (8 * r) := ⟨by omega⟩
  have e := Agree.Keccak.bits_pad r (suffix_ok d hd.2 hd.1) (bytes M)
  have l : (bytes M).length = M.length := List.length_map _
  rw [Agree.Keccak.pad, Agree.Keccak.bits_append, List.append_assoc, List.append_cancel_left_eq, List.length_append,
    length_bitsOfBytesLsb, l, show (suffix d).length = d.log2 by simp [suffix]] at e
  have : ∀ d < 128, d ||| 128 = d + 128 := by decide
  rw [pad, dif_pos hr, ← e, octets_bits]
  split <;> simp [nats, this d hd.2, Nat.mod_eq_of_lt (show d < 256 by omega)]

theorem bytes_pad {r d : Nat} (hr : 0 < r) (hd : 0 < d ∧ d < 128) (M : List Nat) :
    (pad r d M).map (BitVec.ofNat 8) = Agree.Keccak.pad r (.ofNat 8 d) (bytes M) := by
  have : ∀ d < 128, BitVec.ofNat 8 (d + 128) = BitVec.ofNat 8 d ||| 128 := by decide
  simp only [pad_eq hr hd, Agree.Keccak.pad, bytes, List.length_map]
  split <;> simp [this d hd.2]

/-- The sponge on lanes is that of the standard. -/
theorem sponge_eq {r d : Nat} (hr : 0 < r ∧ r < 200) (hd : 0 < d ∧ d < 128) (M : List Nat) {n p : Nat} (hp : p < n) :
    sponge r d M p = (bytesOfBitsLsb (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * r) (bits M ++ suffix d) (8 * n)))[p].toNat := by
  have zero : Fits (.replicate 25 0) ∧ Agree.Keccak.string (view (.replicate 25 0)) = zeros 1600 := by
    have z (i) : (Array.replicate 25 0).getD i 0 = 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    exact ⟨⟨rfl, by simp only [z]; omega⟩, by ext i hi; rw [getElem_view, z]; simp⟩
  refine octet_ext (Nat.mod_lt _ (by decide)) (BitVec.isLt _) fun j hj => ?_
  have hm := Nat.mod_lt p hr.1
  refine .trans ?_ (Fips203.getElem_bytesOfBitsLsb _ _ _ hp hj).symm
  rw [bits, ← (Agree.Keccak.sponge_eq hr (BitVec.ofNat 8) (fun A => Agree.Keccak.string (view A)) Fits (add := xorBlock) zero f_eq
    (fun A hA X hX => Agree.Keccak.add_bytes _ (fun A => Agree.Keccak.string (view A)) Fits
      (add := fun A (b, p) => xorByte A p b) xorByte_eq A hA X (by omega)) (suffix_ok d hd.2 hd.1) _ _ (bytes_pad hr.1 hd M) p).2 n hp j hj,
    getElem_view, sponge, absorb_eq, byte, Nat.testBit_mod_two_pow _ 8, Nat.testBit_shiftRight,
    decide_eq_true hj, show (8 * (p % r) + j) / 64 = p % r / 8 by omega,
    show (8 * (p % r) + j) % 64 = 8 * (p % r % 8) + j by omega]
  rfl
theorem map_sponge {r d : Nat} (hr : 0 < r ∧ r < 200) (hd : 0 < d ∧ d < 128) (M : List Nat) (n : Nat) :
    (List.range n).map (sponge r d M) =
      nats (bytesOfBitsLsb (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * r) (bits M ++ suffix d) (8 * n))) :=
  List.ext_getElem (by simp [nats]) fun p hp _ => by
    have hp : p < n := by simpa using hp
    simp only [nats, List.getElem_map, List.getElem_range, Vector.getElem_toList, sponge_eq hr hd M hp]

theorem octet_eq {r d : Nat} (hr : 0 < r ∧ r < 200) (hd : 0 < d ∧ d < 128) (M : List Nat) (p : Nat) :
    (octet (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * r) (bits M ++ suffix d) · (by omega)) p).val = sponge r d M p := by
  unfold octet; exact (sponge_eq hr hd M (Nat.lt_succ_self p)).symm
theorem shake128_eq (M : List Nat) (p : Nat) : (octet (SHAKE128 (bits M)) p).val = sponge 168 0x1F M p := by
  rw [← octet_eq (by decide) (by decide)]; unfold SHAKE128 KECCAK; congr 2
theorem shake256_eq (M : List Nat) (p : Nat) : (octet (SHAKE256 (bits M)) p).val = sponge 136 0x1F M p := by
  rw [← octet_eq (by decide) (by decide)]; unfold SHAKE256 KECCAK; congr 2

theorem map_H (M : List Nat) (n : Nat) : (List.range n).map (sponge 136 0x1F M) = nats (Fips204.H (bytes M) n) := by
  rw [map_sponge (by decide) (by decide)]; unfold Fips204.H Fips204.SHAKE256; rw [Functions.text_SHAKE256]; unfold SHAKE256 KECCAK; congr 2
theorem map_G (M : List Nat) (n : Nat) : (List.range n).map (sponge 168 0x1F M) = nats (Fips204.G (bytes M) n) := by
  rw [map_sponge (by decide) (by decide)]; unfold Fips204.G Fips204.SHAKE128; rw [Functions.text_SHAKE128]; unfold SHAKE128 KECCAK; congr 2

theorem St.of_bits (s : St) : St.of s.bits = s := funext fun i => Fin.ext <|
  octet_ext (Fin.isLt _) (s i).isLt fun j hj => (val_of _ i hj).trans (by
    simp only [St.bits, Vector.getElem_ofFn, show (8 * i.val + j) / 8 = i by omega, show (8 * i.val + j) % 8 = j by omega])

/-- Keccak-f on bytes, for lanes A that hold the bytes of s. -/
theorem onBytes_eq {s : St} {A : State} (hA : Fits A) (h : ∀ i : Fin 200, byte A i = s i) (i : Fin 200) :
    (onBytes s i).val = byte (f A) i := by
  have bit (B : State) (p j : Nat) (hp : p < 200) (hj : j < 8) : (Agree.Keccak.string (view B))[8 * p + j] = (byte B p).testBit j := by
    rw [getElem_view, byte, Nat.testBit_mod_two_pow _ 8, Nat.testBit_shiftRight, decide_eq_true hj,
      show (8 * p + j) / 64 = p / 8 by omega, show (8 * p + j) % 64 = 8 * (p % 8) + j by omega, Bool.true_and]
  have e : s.bits = Agree.Keccak.string (view A) := by
    ext t ht
    have := bit A (t / 8) (t % 8) (by omega) (by omega)
    simp only [Nat.div_add_mod] at this
    rw [this, h ⟨t / 8, by omega⟩, St.bits, Vector.getElem_ofFn]
  refine octet_ext (Fin.isLt _) (Nat.mod_lt _ (by decide)) fun j hj => ?_
  rw [← bit _ _ _ i.isLt hj, (f_eq A hA).2, ← e]
  unfold onBytes; rw [val_of _ i hj, Fips202.KECCAK_f]; congr 1

/-- The sponge over π, block by block on bytes. -/
theorem over_eq (π : St → St) {r d : Nat} (hr : 0 < r ∧ r < 200) (hd : 0 < d ∧ d < 128) (M : List Nat) (p : Nat) :
    over π r d M p = Nat.repeat π (p / r) ((List.range ((pad r d M).length / r)).foldl
      (fun s i => π fun j => s j ^^^ .ofNat 256 ((((pad r d M).drop (r * i)).take r).getD j 0)) fun _ => 0) (.ofNat 200 (p % r)) := by
  have hm := Nat.mod_lt p hr.1
  rw [over, dif_pos hr]
  refine Fin.ext (octet_ext (Fin.isLt _) (Fin.isLt _) fun j hj => ?_)
  rw [val_octet _ _ hj, bits, ← (Agree.Keccak.sponge_eq (F := fun S => (π (.of S)).bits) hr (BitVec.ofNat 8) St.bits (fun _ => True)
    (f := π) (add := fun s b j => s j ^^^ .ofNat 256 (b.getD j 0)) (zero := fun _ => 0) ⟨trivial, by ext; simp [St.bits]⟩
    (fun s _ => ⟨trivial, by rw [St.of_bits]⟩) (fun s _ X _ => ⟨trivial, fun i hi => ?_⟩)
    (suffix_ok d hd.2 hd.1) _ _ (bytes_pad hr.1 hd M) p).2 _ (Nat.lt_succ_self p) j hj]
  · simp only [St.bits, Vector.getElem_ofFn, show (8 * (p % r) + j) / 8 = p % r by omega, show (8 * (p % r) + j) % 8 = j by omega]
    rw [show Fin.ofNat 200 (p % r) = ⟨p % r, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
  · have : i % 8 < 8 := by omega
    simp only [St.bits, Vector.getElem_ofFn, Fin.xor_val, Fin.val_ofNat, Nat.testBit_mod_two_pow _ 8, Nat.testBit_xor, this,
      decide_true, Bool.true_and, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases X[i / 8]? <;> simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, this]
end Keccak
