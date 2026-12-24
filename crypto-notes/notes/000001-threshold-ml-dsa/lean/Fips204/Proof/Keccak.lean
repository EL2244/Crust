import Fips204.Statement.Keccak
import Forms.Keccak
import Forms.MlKem
import Forms.TurboShake
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Eqns
/-! # Keccak on lanes and bytes

The rounds on lanes, with which proofs compute, and the form of each function of Fips204.Statement.Keccak in their terms.
A theorem NAME_form is the equation by which rw and simp unfold NAME. -/
namespace Fips204
namespace Adapt

@[simp] theorem bytesOut_bytesIn (M : Standards.Bytes) : bytesOut (bytesIn M) = M := by simp [bytesIn, bytesOut, Function.comp_def]
@[simp] theorem bytesIn_bytesOut (M : Bytes) : bytesIn (bytesOut M) = M := by simp [bytesIn, bytesOut, Function.comp_def]
@[simp] theorem length_bytesIn (M : Standards.Bytes) : (bytesIn M).length = M.length := List.length_map ..
theorem bytesIn_append (X Y : Standards.Bytes) : bytesIn (X ++ Y) = bytesIn X ++ bytesIn Y := List.map_append
end Adapt

namespace Keccak
open Adapt

/-- The lane at (x, y), with both coordinates read modulo 5. -/
def cell (A : State) (x y : ℕ) : Lane := lane A (x % 5 + 5 * (y % 5))
/-- The state whose lane at (x, y) is f x y. -/
def cells (f : ℕ → ℕ → Lane) : State := Vector.ofFn fun l => f (l % 5) (l / 5)

def parity (A : State) (x : ℕ) : Lane := cell A x 0 ^^^ cell A x 1 ^^^ cell A x 2 ^^^ cell A x 3 ^^^ cell A x 4
/-- Algorithm 1, where x + 4 is x - 1 modulo 5. -/
def theta (A : State) : State := cells fun x y => cell A x y ^^^ (parity A (x + 4) ^^^ (parity A (x + 1)).rotateLeft 1)
/-- The rotation offsets of Algorithm 2, which walks from (1, 0) by the map from (x, y) to (y, 2x + 3y). -/
def offset (x y : ℕ) : ℕ := ((List.range 24).map fun t =>
  if (fun p : ℕ × ℕ => (p.2, (2 * p.1 + 3 * p.2) % 5))^[t] (1, 0) = (x, y) then (t + 1) * (t + 2) / 2 % 64 else 0).sum
/-- Algorithm 2. -/
def rho (A : State) : State := cells fun x y => (cell A x y).rotateLeft (offset x y)
/-- Algorithm 3. -/
def pi (A : State) : State := cells fun x y => cell A (x + 3 * y) x
/-- Algorithm 4. -/
def chi (A : State) : State := cells fun x y => cell A x y ^^^ (~~~cell A (x + 1) y &&& cell A (x + 2) y)
/-- Algorithm 5, with R[i] at bit i. The number 0x171 clears R[8] and flips R[0], R[4], R[5] and R[6]. -/
def rc (t : ℕ) : ℕ := (fun R : ℕ => if 2 * R < 256 then 2 * R else (2 * R) ^^^ 0x171)^[t % 255] 1 % 2
/-- The round constant RC of Algorithm 6. -/
def constant (ir : ℕ) : Lane := .ofNat 64 ((List.range 7).map fun j => rc (j + 7 * ir) * 2 ^ (2 ^ j - 1)).sum
/-- Algorithm 6, on the round constant c. -/
def iota (c : Lane) (A : State) : State := A.set 0 (A[0] ^^^ c)
def round (A : State) (c : Lane) : State := iota c (chi (pi (rho (theta A))))

section
open Standards hiding Bytes
open Fips202 hiding rc absorb Lane
open Agree
open Agree.Keccak (Cube arr arr_congr string constants Suffix)
set_option exponentiation.threshold 2040

def _root_.Fips204.Adapt.view (A : State) : Cube := fun x y z => (cell A x y).getLsbD z

theorem _root_.Fips204.Adapt.cell_cells (f) {x y : Nat} (hx : x < 5) (hy : y < 5) : cell (cells f) x y = f x y := by
  have : x + 5 * y < 25 := by omega
  simp [cell, lane, cells, Nat.mod_eq_of_lt, hx, hy, this, Nat.add_mul_div_left, Nat.div_eq_of_lt hx]

theorem _root_.Fips204.Adapt.round_eq (A : State) {i : Nat} (hi : i < 24) :
    arr (view (Fips204.Keccak.round A (constant i))) = Rnd (arr (view A)) i := by
  have m (A x y) : cell A (x % 5) y = cell A x y := by simp [cell]
  have θ (A) : arr (view (theta A)) = θ (arr (view A)) := Agree.Keccak.theta_eq _ ▸ arr_congr fun x hx y hy z hz => by
    simp only [view, theta, cell_cells _ hx hy, BitVec.getLsbD_xor, Agree.Keccak.getLsbD_rotateLeft _ (by decide : 1 < 64) hz,
      parity, Agree.Keccak.theta, Agree.Keccak.parity, m]
  have o : ∀ x < 5, ∀ y < 5, Fips204.Keccak.offset x y = Agree.Keccak.offsets.getD (x + 5 * y) 0 := by decide +kernel
  have ρ (A) : arr (view (rho A)) = ρ (arr (view A)) := Agree.Keccak.rho_eq _ ▸ arr_congr fun x hx y hy z hz => by
    rw [view, rho, cell_cells _ hx hy, o x hx y hy]
    exact Agree.Keccak.getLsbD_rotateLeft _ (Agree.Keccak.offsets_lt _ (by omega)) hz
  have π (A) : arr (view (pi A)) = π (arr (view A)) := Agree.Keccak.pi_eq _ ▸ arr_congr fun x hx y hy z hz => by
    simp only [view, pi, cell_cells _ hx hy, Agree.Keccak.pi, m]
  have χ (A) : arr (view (chi A)) = χ (arr (view A)) := Agree.Keccak.chi_eq _ ▸ arr_congr fun x hx y hy z hz => by
    simp [view, chi, cell_cells _ hx hy, Agree.Keccak.chi, m, hz, -BitVec.getLsbD_eq_getElem]
  have c : ∀ i < 24, constant i = .ofNat 64 (constants.getD i 0) := by decide +kernel
  rw [Rnd, ← θ, ← ρ, ← π, ← χ, ← Agree.Keccak.iota_eq _ hi, Fips204.Keccak.round, c i hi]
  generalize chi _ = A
  refine arr_congr fun x hx y hy z hz => ?_
  simp only [view, iota, Agree.Keccak.iota, cell, lane, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Vector.getElem?_set]
  by_cases h : x = 0 ∧ y = 0
  · simp [h.1, h.2, hz, BitVec.getLsbD_ofNat, -BitVec.getLsbD_eq_getElem]
  · rw [if_neg h, if_neg (by omega)]

theorem _root_.Fips204.Adapt.getElem_view (A : State) (i : Nat) (h : i < 1600) :
    (string (view A))[i] = (lane A (i / 64)).getLsbD (i % 64) := by
  rw [Agree.Keccak.getElem_string, view, cell]; congr 2; omega


theorem _root_.Fips204.Adapt.string_view (A : State) : string (view A) = ofLanes A := by
  ext i h; rw [getElem_view, ofLanes, Vector.getElem_ofFn, lane, Vector.getElem?_eq_getElem (by omega)]; rfl

theorem _root_.Fips204.Adapt.toLanes_ofLanes (A : State) : toLanes (ofLanes A) = A := by
  ext l hl z hz
  have : 64 * l + z < 1600 := by omega
  simp [toLanes, Seal.wrap_eq, ofLanes, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, part, hz, this, lane, hl,
    show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

theorem _root_.Fips204.Adapt.ofLanes_toLanes (S : Vector Bool 1600) : ofLanes (toLanes S) = S := by
  ext i h
  have : i / 64 < 25 := by omega
  simp [toLanes, Seal.wrap_eq, ofLanes, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, part, this, lane, h,
    show i % 64 < 64 by omega, Nat.div_add_mod, -BitVec.getLsbD_eq_getElem]

theorem keccakP_std (n : ℕ) (A : State) : string (view (keccakP n A)) = KECCAK_p 1600 n (string (view A)) := by
  unfold keccakP; rw [string_view, string_view, ofLanes_toLanes]

theorem keccakP_form {n : ℕ} (hn : n ≤ 24) (A : State) :
    keccakP n A = ((List.range n).map fun i => constant (24 - n + i)).foldl round A := by
  unfold keccakP
  rw [List.foldl_map, ← string_view, ← (Agree.Keccak.rounds_eq view (fun _ => True) (fun A i => round A (constant i))
    (fun A _ _ hi => ⟨trivial, round_eq A hi⟩) hn A trivial).2, string_view, toLanes_ofLanes]

theorem keccakF_eq_keccakP : keccakF = keccakP 24 := by
  funext A; unfold keccakF keccakP; rfl

theorem keccakF_form (A : State) : keccakF A = ((List.range 24).map constant).foldl round A := by
  rw [keccakF_eq_keccakP, keccakP_form le_rfl]; simp only [Nat.sub_self, Nat.zero_add]

theorem _root_.Fips204.Adapt.xorBlock_eq (A : State) (X : Bytes) (hX : X.length ≤ 200) (i) (h : i < 1600) :
    (string (view (xorBlock A X)))[i] =
      ((string (view A))[i] ^^ ((X.map (BitVec.ofFin (w := 8))).getD (i / 8) 0).getLsbD (i % 8)) := by
  refine (Agree.Keccak.add_bytes (BitVec.ofFin (w := 8)) (fun A => string (view A)) (fun _ => True)
    (add := fun A x => xorByte A x.2 x.1) (fun A _ b p hp => ⟨trivial, fun i hi => ?_⟩) A trivial X hX).2 i h
  have hb (k) (h : 8 ≤ k) : b.val.testBit k = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (n := 2) (by decide) h))
  simp only [getElem_view, xorByte, lane, Vector.getElem?_setIfInBounds, show p / 8 < 25 by omega, if_true]
  by_cases c : i / 8 = p
  · simp [c, show p / 8 = i / 64 by omega, BitVec.getLsbD_ofNat, show i % 64 - 8 * (p % 8) = i % 8 by omega,
      show ¬ i % 64 < 8 * (p % 8) by omega, show i % 64 < 64 by omega, show i % 8 < 64 by omega,
      -BitVec.getLsbD_eq_getElem]
  · split
    next e =>
      by_cases c' : i % 64 < 8 * (p % 8)
      · simp [c, c', e, -BitVec.getLsbD_eq_getElem]
      · simp [c, e, BitVec.getLsbD_ofNat, hb _ (show 8 ≤ i % 64 - 8 * (p % 8) by omega), -BitVec.getLsbD_eq_getElem]
    next => simp [c]

theorem _root_.Fips204.Adapt.zero_eq : string (view (.replicate 25 0)) = zeros 1600 := by
  ext i hi; simp [getElem_view, lane, show i / 64 < 25 by omega]

theorem _root_.Fips204.Adapt.readByte_eq (A : State) (p j : Nat) (hp : p < 200) (hj : j < 8) :
    (BitVec.ofFin (w := 8) (readByte A p)).getLsbD j = (string (view A))[8 * p + j] := by
  rw [getElem_view, show (8 * p + j) / 64 = p / 8 by omega, show (8 * p + j) % 64 = 8 * (p % 8) + j by omega,
    ← BitVec.getLsbD_ushiftRight]
  exact (Nat.testBit_mod_two_pow _ 8 _).trans (by rw [decide_eq_true hj]; rfl)


theorem _root_.Fips204.Adapt.pad_eq (r : Nat) {d : Fin 256} (hd : d < 128) (M : Bytes) :
    bytesOut (Fips204.Keccak.pad r d M) = Agree.Keccak.pad r (.ofFin d) (bytesOut M) := by
  have : ∀ d : Fin 256, d < 128 → BitVec.ofFin (w := 8) (d + 128) = BitVec.ofFin d ||| 128 := by decide +kernel
  simp only [Fips204.Keccak.pad, Agree.Keccak.pad, bytesOut, List.length_map]
  split <;> simp [this d hd] <;> rfl

theorem _root_.Fips204.Adapt.iterate_eq (f : State → State) (k A) : f^[k] A = Nat.repeat f k A := by
  induction k <;> simp_all only [Function.iterate_succ_apply', Nat.repeat, Function.iterate_zero_apply]


theorem _root_.Fips204.Adapt.last_eq {i : ℕ} {y : Vector Bool (8 * (i + 1))} {x : Fin 256}
    (h : ∀ j (hj : j < 8), (BitVec.ofFin (w := 8) x).getLsbD j = y[8 * i + j]) : last i y = x :=
  (Seal.wrap_eq _).trans <| congrArg BitVec.toFin (BitVec.eq_of_getLsbD_eq fun j hj =>
    (TurboShake.getElem_bytes y i j (by omega) hj).trans (h j hj).symm : _ = BitVec.ofFin (w := 8) x)

theorem spongeP_form (r n : ℕ) (d : Fin 256) (M : Bytes) (i : ℕ) :
    spongeP r n d M i = readByte ((keccakP n)^[i / r] (absorbP r n (pad r d M))) (i % r) := by
  unfold spongeP
  split
  next h =>
    have hr : 0 < r ∧ r < 200 := by omega
    have hs : ∀ d : Fin 256, 0 < d ∧ d < 128 → Suffix (.ofFin d) (suffix d) := by decide +kernel
    refine last_eq fun j hj => ?_
    rw [← (Agree.Keccak.sponge_eq (F := KECCAK_p 1600 n) hr (BitVec.ofFin (w := 8)) (fun A => string (view A)) (fun _ => True)
      (add := xorBlock) ⟨trivial, zero_eq⟩ (fun A _ => ⟨trivial, keccakP_std n A⟩)
      (fun A _ X hX => ⟨trivial, xorBlock_eq A X (by omega)⟩) (hs d h.2) _ _ (pad_eq r h.2.2 M) i).2 (i + 1) (by omega) j hj,
      ← iterate_eq]
    exact readByte_eq _ _ _ (by have := Nat.mod_lt i hr.1; omega) hj
  next => rfl

theorem absorb_eq_absorbP (r : ℕ) (P : Bytes) : absorb r P = absorbP r 24 P := by
  simp only [absorb, absorbP, keccakF_eq_keccakP]

theorem sponge_eq_spongeP (r : ℕ) (d : Fin 256) : sponge r d = spongeP r 24 d := by
  funext M i; unfold sponge; rfl

theorem sponge_form (r : ℕ) (d : Fin 256) (M : Bytes) (i : ℕ) :
    sponge r d M i = readByte (keccakF^[i / r] (absorb r (pad r d M))) (i % r) := by
  rw [sponge_eq_spongeP, spongeP_form, absorb_eq_absorbP, keccakF_eq_keccakP]

theorem sponge_std {r : ℕ} {d : Fin 256} (h : (0 < 8 * r ∧ 8 * r < 1600) ∧ 0 < d ∧ d < 128) (M : Bytes) (i : ℕ) :
    sponge r d M i = last i (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * r) (bits M ++ suffix d) _ h.1) := by
  unfold sponge spongeP; exact dif_pos h

theorem shake128_form : shake128 = sponge 168 0x1F := by
  funext M i; unfold shake128; rw [sponge_std (by decide), show suffix 0x1F = [true, true, true, true] by decide]; rfl
theorem shake256_form : shake256 = sponge 136 0x1F := by
  funext M i; unfold shake256; rw [sponge_std (by decide), show suffix 0x1F = [true, true, true, true] by decide]; rfl

/-- The bytes of an output of n bytes are those of the stream. -/
theorem _root_.Fips204.Adapt.sponge_take {r : ℕ} {d : Fin 256} (h : (0 < 8 * r ∧ 8 * r < 1600) ∧ 0 < d ∧ d < 128) (M : Bytes) (n : ℕ) :
    bytesOut ((List.range n).map (sponge r d M)) = (bytesOfBitsLsb
      (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * r) (bits M ++ suffix d) (8 * n) h.1)).toList := by
  rw [bytesOut, List.map_map]
  refine Agree.Keccak.take_eq _ _ fun i hi j hj => ?_
  rw [Function.comp, sponge_std h, last, Seal.wrap_eq, BitVec.ofFin_toFin, TurboShake.getElem_bytes _ _ _ (by omega) hj, getElem_SPONGE,
    getElem_SPONGE]

theorem _root_.Fips204.Adapt.ofBits_toList {n : ℕ} (y : Vector Bool (8 * n)) : ofBits y.toList = bytesIn (bytesOfBitsLsb y).toList := by
  refine List.ext_getElem (by simp [ofBits]) fun i _ _ => ?_
  simp [ofBits, bytesIn, bytesOfBitsLsb]

theorem _root_.Fips204.Adapt.ofBits_bits (M : Bytes) : ofBits (bits M) = M := by
  have e : bits (ofBits (bits M)) = bits M := by
    rw [ofBits, bits, bytesOut_bytesIn, bitsOfBytesLsb_bytesOfBitsLsb, toList_first, List.take_of_length_le (by simp)]
  simpa using congrArg bytesIn (MlKem.bitsOfBytesLsb_inj e)

theorem sha3_form (n : ℕ) (M : Bytes) : sha3 n M = List.ofFn fun i : Fin n => sponge (200 - 2 * n) 0x06 M i := by
  have e (n) (h : (0 < 8 * (200 - 2 * n) ∧ 8 * (200 - 2 * n) < 1600) ∧ (0 : Fin 256) < 6 ∧ (6 : Fin 256) < 128) : ofBits (SPONGE (KECCAK_p 1600 24) pad10s1 (8 * (200 - 2 * n)) (bits M ++ [false, true]) (8 * n) h.1).toList =
      List.ofFn fun i : Fin n => sponge (200 - 2 * n) 0x06 M i := by
    rw [ofBits_toList, ← show suffix 6 = [false, true] by decide, ← sponge_take h, bytesIn_bytesOut]; exact List.ext_getElem (by simp) (by simp)
  unfold sha3; rw [Seal.wrap_eq]
  split_ifs with a b c d
  · subst a; rw [← e _ (by decide)]; rfl
  · subst b; rw [← e _ (by decide)]; rfl
  · subst c; rw [← e _ (by decide)]; rfl
  · subst d; rw [← e _ (by decide)]; rfl
  · rfl

theorem _root_.Fips204.Adapt.turbo_std {r : Nat} (hr : 0 < r ∧ r < 200) {d : Fin 256} (hd : d < 128) (M : Bytes) (n : Nat) :
    bytesOut ((List.range n).map (spongeP r 12 d M)) = (Rfc9861.TurboSHAKE r (bytesOut M) (.ofFin d) n hr).toList := by
  have : NeZero r := ⟨by omega⟩
  have hm := Nat.mod_lt M.length hr.1
  have hq := Nat.div_add_mod M.length r
  have p : bytesOut (pad r d M) = Rfc9861.pad r (bytesOut M) (.ofFin d) := by
    have e : ∀ d : Fin 256, d < 128 → BitVec.ofFin (w := 8) d ||| 128 = BitVec.ofFin d ^^^ 128 := by decide +kernel
    have j : ((-(((bytesOut M).length : Nat) + 1)) mod r).val = r - M.length % r - 1 := by
      have : (-(((bytesOut M).length : Nat) + 1) : Int) = (r - M.length % r - 1 : Nat) + (r : Int) * (-(M.length / r : Nat) - 1) := by
        rw [Int.mul_sub, Int.mul_neg, ← Int.natCast_mul r, List.length_map]; omega
      rw [val_mod, this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt] <;> omega
    rw [pad_eq r hd, Rfc9861.pad_eq, j, Agree.Keccak.pad, List.length_map]
    split
    next h => rw [h, e d hd]; rfl
    next h => rw [show r - M.length % r - 1 = (r - M.length % r - 2) + 1 by omega]; rfl
  have len : (pad r d M).length = r * (M.length / r + 1) := by
    simp only [pad, Nat.mul_succ]; split <;> simp <;> omega
  refine List.ext_getElem (by simp) fun i hi _ => BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have hi : i < n := by simpa using hi
  rw [Vector.getElem_toList, Agree.TurboShake.turbo_eq hr (fun A => string (view A)) (fun _ => True) (f := keccakP 12)
    (add := fun A k => xorBlock A (Fips204.part (pad r d M) (r * k) r)) _ _ ⟨trivial, zero_eq⟩
    (fun A _ => ⟨trivial, keccakP_std 12 A⟩) (fun A _ k => ⟨trivial, fun i hi => ?_⟩) hi hj,
    ← readByte_eq _ _ _ (by have := Nat.mod_lt i hr.1; omega) hj, ← iterate_eq]
  · simp [spongeP_form, absorbP, len, Nat.mul_div_cancel_left _ hr.1]
  · rw [xorBlock_eq _ _ (by simp [Fips204.part]; omega), ← p]
    by_cases c : i / 8 < r <;> simp [Fips204.part, c, List.getElem?_take]


theorem _root_.Fips204.Adapt.turbo_last {r : Nat} (hr : 0 < r ∧ r < 200) {d : Fin 256} (hd : d < 128) (M : Bytes) (i : Nat) :
    (Rfc9861.TurboSHAKE r (bytesOut M) (.ofFin d) (i + 1) hr)[i].toFin = spongeP r 12 d M i := by
  have := List.getElem_of_eq (turbo_std hr hd M (i + 1)) (i := i) (by simp)
  simp only [bytesOut, List.getElem_map, List.getElem_range, Vector.getElem_toList] at this
  exact congrArg BitVec.toFin this.symm

theorem turboShake128_form (d : Fin 256) : turboShake128 d = spongeP 168 12 d := by
  funext M i; unfold turboShake128; rw [Seal.wrap_eq]; split
  next h => exact turbo_last (by decide) (Nat.lt_succ_of_le h.2) M i
  next => rfl
theorem turboShake256_form (d : Fin 256) : turboShake256 d = spongeP 136 12 d := by
  funext M i; unfold turboShake256; rw [Seal.wrap_eq]; split
  next h => exact turbo_last (by decide) (Nat.lt_succ_of_le h.2) M i
  next => rfl

open Sp800185 hiding bytepad

theorem _root_.Fips204.Adapt.bits_append (X Y : Bytes) : bits (X ++ Y) = bits X ++ bits Y := by
  rw [bits, bytesOut, List.map_append, Agree.Keccak.bits_append]

theorem _root_.Fips204.Adapt.smallest_eq {x n : Nat} (k : Nat) (hk : k ≤ n) (h : x < 2 ^ (8 * n)) (h' : ∀ m, k ≤ m → m < n → 2 ^ (8 * m) ≤ x) :
    smallest x k = n := by
  fun_induction smallest x k with
  | case1 k c => by_contra e; have := h' k le_rfl (by omega); omega
  | case2 k c ih => exact ih (by by_contra e; obtain rfl : k = n := (by omega); omega) fun m hm => h' m (by omega)

theorem _root_.Fips204.Adapt.digits_eq (x : Nat) : (if x = 0 then [0] else (Nat.digits 256 x).reverse) =
    (List.range (smallest x 1)).map fun i => x / 256 ^ (smallest x 1 - 1 - i) % 256 := by
  split
  next h => subst h; rw [smallest_eq (n := 1) 1 le_rfl (by decide) (by omega)]; rfl
  next h =>
    have e (m) : 2 ^ (8 * m) = 256 ^ m := pow_mul ..
    rw [smallest_eq (n := (Nat.digits 256 x).length) 1 (List.length_pos_iff.2 (Nat.digits_ne_nil_iff_ne_zero.2 h))
      (e _ ▸ Nat.lt_base_pow_length_digits (by decide)) fun m _ hm => e _ ▸ (Nat.lt_digits_length_iff (by decide) x).1 hm]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    rw [List.getElem_reverse, List.getElem_map, List.getElem_range, ← Nat.getD_digits _ _ (by decide),
      List.getElem_eq_getD 0]

theorem _root_.Fips204.Adapt.bits_map (L : List Nat) : bits (L.map (.ofNat 256)) = L.flatMap fun a => bitsLsb (.ofNat 8 a) := by
  simp only [bits, bytesOut, bitsOfBytesLsb, List.flatMap_map]; rfl


theorem _root_.Fips204.Adapt.encode_bits (x : Nat) (h : x < 2 ^ 2040) : let d := if x = 0 then [0] else (Nat.digits 256 x).reverse
    bits ((d.length :: d).map (.ofNat 256)) = left_encode x h ∧ bits ((d ++ [d.length]).map (.ofNat 256)) = right_encode x h := by
  have e (n h) : ((List.range n).map fun i => x / 256 ^ (n - 1 - i) % 256).flatMap (fun a => (bitsLsb (.ofNat 8 a)).toList) =
      (List.finRange n).flatMap fun i => (enc8 (bytesBE (n := n) (.ofNatLT x h))[i].toNat).toList := by
    rw [show List.range n = (List.finRange n).map Fin.val from List.ext_getElem (by simp) (by simp), List.map_map,
      List.flatMap_map]
    refine List.flatMap_congr fun i _ => congrArg (fun b => (bitsLsb b).toList) (BitVec.eq_of_toNat_eq ?_)
    simp [bytesBE, bytesLE, Nat.shiftRight_eq_div_pow, pow_mul]
  have n (n h) : bitsLsb (.ofNat 8 n) = enc8 n h := congrArg bitsLsb (BitVec.eq_of_toNat_eq (by simp; omega))
  have := smallest_bounds x 1 h (by omega)
  simp only [left_encode, right_encode, digits_eq, bits_map, List.flatMap_cons,
    List.flatMap_append, List.flatMap_nil, List.append_nil, List.length_map, List.length_range, e _ this.1, n _ this.2,
    and_self]


theorem leftEncode_form (x : ℕ) : leftEncode x =
    let d := if x = 0 then [0] else (Nat.digits 256 x).reverse
    (d.length :: d).map (.ofNat 256) := by
  unfold leftEncode; split
  next h => rw [← (encode_bits x h).1, ofBits_bits]
  next h => simp only [if_neg (show x ≠ 0 by rintro rfl; exact h (Nat.two_pow_pos _)), List.length_reverse]
theorem rightEncode_form (x : ℕ) : rightEncode x =
    let d := if x = 0 then [0] else (Nat.digits 256 x).reverse
    (d ++ [d.length]).map (.ofNat 256) := by
  unfold rightEncode; split
  next h => rw [← (encode_bits x h).2, ofBits_bits]
  next h => simp only [if_neg (show x ≠ 0 by rintro rfl; exact h (Nat.two_pow_pos _)), List.length_reverse]
theorem encode_std (x : Nat) (h : x < 2 ^ 2040) :
    bits (leftEncode x) = left_encode x h ∧ bits (rightEncode x) = right_encode x h := by
  rw [leftEncode_form, rightEncode_form]; exact encode_bits x h

theorem _root_.Fips204.Adapt.encodeString_bits (S : Bytes) (h : (bits S).length < 2 ^ 2040) :
    bits (leftEncode (8 * S.length) ++ S) = encode_string (bits S) h := by
  rw [bits_append, (encode_std _ (by simpa using h)).1, encode_string]; simp
theorem encodeString_form (S : Bytes) : encodeString S = leftEncode (8 * S.length) ++ S := by
  unfold encodeString; split
  next h => rw [← encodeString_bits, ofBits_bits]
  next => rfl
theorem encodeString_std (S : Bytes) (h : (bits S).length < 2 ^ 2040) : bits (encodeString S) = encode_string (bits S) h := by
  rw [encodeString_form, encodeString_bits]

theorem _root_.Fips204.Adapt.bytepad_bits (X : Bytes) (w : ℕ) [NeZero w] (h : w < 2 ^ 2040) :
    bits (let z := leftEncode w ++ X; z ++ List.replicate ((w - z.length % w) % w) 0) = Sp800185.bytepad (bits X) w h := by
  have hw := Nat.pos_of_neZero w
  have block (k) (Z : Bytes) (h : (w - Z.length % w) % w = k) :
      bits (Z ++ .replicate k 0) = padToBlock w (bits Z) := by
    have c (Z : Bytes) : ((bits Z).length / 8 : ℤ) mod w = 0 ↔ Z.length % w = 0 := by
      rw [Fin.ext_iff, val_mod, show ((bits Z).length / 8 : ℤ) = (Z.length : ℕ) by simp, ← Int.natCast_mod, Int.toNat_natCast]; rfl
    induction k generalizing Z with
    | zero =>
      have := Nat.mod_lt Z.length hw
      have : Z.length % w = 0 := by
        by_contra e; rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      rw [padToBlock, if_neg (not_not.2 ((c Z).2 this))]; simp
    | succ k ih =>
      have lt := Nat.mod_lt Z.length hw
      have ne : Z.length % w ≠ 0 := by intro e; simp [e] at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      rw [padToBlock, if_pos (mt (c Z).1 ne), List.replicate_succ, List.append_cons, ih _ ?_, bits_append]; · rfl
      rw [List.length_append, List.length_singleton, ← Nat.mod_add_mod]
      by_cases e : Z.length % w + 1 = w
      · rw [e, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (show Z.length % w + 1 < w by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [Sp800185.bytepad, ← (encode_std w _).1, ← bits_append, padToByte, if_neg (by simp [Fin.ext_iff])]
  exact block _ _ rfl
theorem bytepad_form (X : Bytes) (w : ℕ) :
    bytepad X w = let z := leftEncode w ++ X; z ++ List.replicate ((w - z.length % w) % w) 0 := by
  unfold bytepad; split
  next h => rw [← @bytepad_bits X w ⟨h.1⟩, ofBits_bits]
  next => rfl
theorem bytepad_std (X : Bytes) : bits (bytepad X 136) = Sp800185.bytepad (bits X) 136 := by
  rw [bytepad_form, bytepad_bits]

theorem cshake256N_form (N S X : Bytes) : cshake256N N S X =
    if N = [] ∧ S = [] then shake256 X else sponge 136 0x04 (bytepad (encodeString N ++ encodeString S) 136 ++ X) := by
  have nil (Z : Bytes) : bits Z = [] ↔ Z = [] := by simp [← List.length_eq_zero_iff]
  unfold cshake256N; split
  next h =>
    funext i
    simp only [cSHAKE256, nil]
    split
    · unfold shake256; rfl
    · rw [← encodeString_std, ← encodeString_std, ← bits_append, ← bytepad_std, ← bits_append]
      rw [sponge_std (by decide), show suffix 0x04 = [false, false] by decide]; rfl
  next h => rw [if_neg (by rintro ⟨rfl, rfl⟩; exact h ⟨Nat.two_pow_pos _, Nat.two_pow_pos _⟩)]
theorem kmacXof256_form (K X S : Bytes) : kmacXof256 K X S =
    cshake256N [0x4B, 0x4D, 0x41, 0x43] S (bytepad (encodeString K) 136 ++ X ++ rightEncode 0) := by
  have e : ascii "KMAC" = bits [0x4B, 0x4D, 0x41, 0x43] := by decide +kernel
  unfold kmacXof256; split
  next h =>
    unfold cshake256N
    rw [dif_pos ⟨by decide +kernel, h.2⟩]
    simp only [KMACXOF256, e, ← encodeString_std, ← bytepad_std, ← (encode_std 0 _).2, ← bits_append]
  next => rfl
end

attribute [eqns keccakF_form] keccakF
attribute [eqns keccakP_form] keccakP
attribute [eqns spongeP_form] spongeP
attribute [eqns sponge_form] sponge
attribute [eqns shake128_form] shake128
attribute [eqns shake256_form] shake256
attribute [eqns sha3_form] sha3
attribute [eqns turboShake128_form] turboShake128
attribute [eqns turboShake256_form] turboShake256
attribute [eqns leftEncode_form] leftEncode
attribute [eqns rightEncode_form] rightEncode
attribute [eqns encodeString_form] encodeString
attribute [eqns bytepad_form] bytepad
attribute [eqns cshake256N_form] cshake256N
attribute [eqns kmacXof256_form] kmacXof256

/-- encode_string with the bytes of the length counted by the logarithm. -/
theorem encodeString_log2 (S : Bytes) : encodeString S = let n := (8 * S.length).log2 / 8 + 1
    .ofNat 256 n :: ((List.range n).map fun i => .ofNat 256 (8 * S.length / 256 ^ i)).reverse ++ S := by
  rw [encodeString, leftEncode]
  generalize 8 * S.length = x
  by_cases h : x = 0
  · subst h; simp
  have w : x.log2 / 8 + 1 = (Nat.digits 256 x).length := eq_of_forall_ge_iff fun k => by
    rw [Nat.digits_length_le_iff (by decide), show 256 ^ k = 2 ^ (8 * k) from (pow_mul 2 8 k).symm, ← Nat.log2_lt h]; omega
  simp only [if_neg h, w, List.map_cons, List.length_reverse, List.map_reverse]
  refine congrArg (· ++ S) (congrArg _ (congrArg _ (List.ext_getElem (by simp) fun i h1 _ => Fin.ext ?_)))
  simp only [List.getElem_map, List.getElem_range, Fin.val_ofNat]
  rw [List.getElem_eq_getD 0, Nat.getD_digits _ _ (by decide), Nat.mod_mod]

theorem keccakF_fun : keccakF = fun A => ((List.range 24).map constant).foldl round A := funext keccakF_form
theorem spongeP_fun : spongeP = fun r n d M i => readByte ((keccakP n)^[i / r] (absorbP r n (pad r d M))) (i % r) := by
  funext; rw [spongeP]
theorem sponge_fun : sponge = fun r d M i => readByte (keccakF^[i / r] (absorb r (pad r d M))) (i % r) := by
  funext; rw [sponge]
theorem shake128_fun : shake128 = sponge 168 0x1F := shake128_form
theorem shake256_fun : shake256 = sponge 136 0x1F := shake256_form
theorem sha3_fun : sha3 = fun n M => List.ofFn fun i : Fin n => sponge (200 - 2 * n) 0x06 M i := by funext; rw [sha3]
theorem turboShake128_fun : turboShake128 = fun d => spongeP 168 12 d := funext turboShake128_form
theorem turboShake256_fun : turboShake256 = fun d => spongeP 136 12 d := funext turboShake256_form
theorem leftEncode_fun : leftEncode = fun x => let d := if x = 0 then [0] else (Nat.digits 256 x).reverse
    (d.length :: d).map (.ofNat 256) := funext leftEncode_form
theorem rightEncode_fun : rightEncode = fun x => let d := if x = 0 then [0] else (Nat.digits 256 x).reverse
    (d ++ [d.length]).map (.ofNat 256) := funext rightEncode_form
theorem encodeString_fun : encodeString = fun S => leftEncode (8 * S.length) ++ S := funext encodeString_form
theorem bytepad_fun : bytepad = fun X w => let z := leftEncode w ++ X; z ++ List.replicate ((w - z.length % w) % w) 0 :=
  funext₂ bytepad_form
theorem cshake256N_fun : cshake256N = fun N S X =>
    if N = [] ∧ S = [] then shake256 X else sponge 136 0x04 (bytepad (encodeString N ++ encodeString S) 136 ++ X) :=
  funext₃ cshake256N_form
theorem kmacXof256_fun : kmacXof256 = fun K X S =>
    cshake256N [0x4B, 0x4D, 0x41, 0x43] S (bytepad (encodeString K) 136 ++ X ++ rightEncode 0) := funext₃ kmacXof256_form

end Keccak
end Fips204
