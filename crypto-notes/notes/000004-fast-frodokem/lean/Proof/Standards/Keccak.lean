import Forms.Keccak
import Spec.Keccak
import Proof.Model.Word

/-!
# The rounds of Keccak-f[1600], lane by lane

The step mappings on lanes, with the names and the shape of those of `../code/src/sha3/spec.rs`.
`keccak n` is rounds 0 to `n - 1`, for the invariant of a loop, and `keccak_f_eq` is that all 24 are
`keccak_f` of `Spec/Keccak.lean`.
-/

namespace FrodoAsm.Keccak

/-! ## The state -/

/-- The standard's `A[x, y, z]`. -/
def bit (A : List (BitVec 64)) (x y z : Nat) : Bool := (nth (x + 5 * y) A).getLsbD z

/-! ## The step mappings (section 3.2) -/

/-- The parity lane `C[x]` of column `x` (Algorithm 1, step 1). -/
def theta_c (A : List (BitVec 64)) (x : Nat) : BitVec 64 :=
  nth x A ^^^ nth (x + 5) A ^^^ nth (x + 10) A ^^^ nth (x + 15) A ^^^ nth (x + 20) A

/-- The lane `D[x]` (Algorithm 1, step 2). -/
def theta_d (A : List (BitVec 64)) (x : Nat) : BitVec 64 :=
  theta_c A ((x + 4) % 5) ^^^ BitVec.rotateLeft (theta_c A ((x + 1) % 5)) 1

/-- `θ` (Algorithm 1). -/
def theta (A : List (BitVec 64)) : List (BitVec 64) := lanes fun i => nth i A ^^^ theta_d A (i % 5)

/-- The lane that the walk of Algorithm 2 stands at after `t` steps: from `(1, 0)`, a step goes
from `(x, y)` to `(y, (2 x + 3 y) mod 5)`. -/
def rho_lane : Nat → Nat
  | 0 => 1
  | t + 1 => rho_lane t / 5 + 5 * ((2 * (rho_lane t % 5) + 3 * (rho_lane t / 5)) % 5)

/-- The offset of lane `i` in the first `n` steps of the walk, modulo 64: `(t + 1) (t + 2) / 2`
where the walk is at the lane after `t` steps, and 0 where it is not. -/
def rho_offset_within (i : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => if rho_lane t = i then ((t + 1) * (t + 2)) / 2 % 64 else rho_offset_within i t

/-- The offset of lane `i` (Algorithm 2): that of the 24 steps of the walk. -/
def rho_offset (i : Nat) : Nat := rho_offset_within i 24

/-- `ρ` (Algorithm 2): a lane rotated left by its offset. -/
def rho (A : List (BitVec 64)) : List (BitVec 64) := lanes fun i => BitVec.rotateLeft (nth i A) (rho_offset i)

/-- `π` (Algorithm 3). -/
def pi (A : List (BitVec 64)) : List (BitVec 64) := lanes fun i => nth (pi_source i) A

/-- `χ` (Algorithm 4). -/
def chi (A : List (BitVec 64)) : List (BitVec 64) :=
  lanes fun i =>
    nth i A ^^^ (~~~nth ((i % 5 + 1) % 5 + 5 * (i / 5)) A &&& nth ((i % 5 + 2) % 5 + 5 * (i / 5)) A)

/-- The register `R` of Algorithm 5 after `n` steps from `R = 10000000`, with `R[k]` as bit `k`.
A step is `R = 0 ‖ R`, which is a shift left, then `R[0]`, `R[4]`, `R[5]` and `R[6]` each with
`R[8]` added, and `R` cut to eight bits. -/
def rc_register : Nat → BitVec 8
  | 0 => 1
  | n + 1 => (rc_register n <<< 1) ^^^ if (rc_register n).getLsbD 7 then 0x71 else 0

/-- `rc(t)` (Algorithm 5): `R[0]` after `t mod 255` steps. The register after no steps has `R[0] =
1`, which is the value that step 1 gives. -/
def rc (t : Nat) : Bool := (rc_register (t % 255)).getLsbD 0

/-- The word whose bit `z` is `rc(t)`, and whose other bits are 0: a term of Algorithm 6, step 3. -/
def rc_bit (t z : Nat) : BitVec 64 := if rc t then 1 <<< z else 0

/-- The round constant of round `ir` (Algorithm 6, steps 2 and 3): bit `2 ^ j - 1` is `rc(j + 7
ir)`, for `j` from 0 to 6. -/
def round_constant (ir : Nat) : BitVec 64 :=
  rc_bit (7 * ir) 0 ||| rc_bit (7 * ir + 1) 1 ||| rc_bit (7 * ir + 2) 3 |||
    rc_bit (7 * ir + 3) 7 ||| rc_bit (7 * ir + 4) 15 ||| rc_bit (7 * ir + 5) 31 |||
    rc_bit (7 * ir + 6) 63

/-- `ι` of round `ir` (Algorithm 6). -/
def iota (A : List (BitVec 64)) (ir : Nat) : List (BitVec 64) :=
  A.set 0 (nth 0 A ^^^ round_constant ir)

/-! ## The permutation (section 3.3) -/

/-- Round `ir` (Algorithm 7, step 2). -/
def keccak_round (A : List (BitVec 64)) (ir : Nat) : List (BitVec 64) :=
  iota (chi (pi (rho (theta A)))) ir

/-- Rounds 0 to `n - 1` (Algorithm 7, step 2). -/
def keccak : Nat → List (BitVec 64) → List (BitVec 64)
  | 0, A => A
  | n + 1, A => keccak_round (keccak n A) n

/-! ## Lengths and entries -/

theorem length_lanes (f : Nat → BitVec 64) : (lanes f).length = 25 := by
  simp [lanes]

theorem nth_lanes (f : Nat → BitVec 64) {i : Nat} (hi : i < 25) : nth i (lanes f) = f i := by
  simp [nth, lanes, hi]

theorem length_iota (A : List (BitVec 64)) (ir : Nat) : (iota A ir).length = A.length :=
  List.length_set

theorem length_keccak_round (A : List (BitVec 64)) (ir : Nat) :
    (keccak_round A ir).length = 25 := by
  rw [keccak_round, length_iota, chi, length_lanes]

theorem length_keccak {A : List (BitVec 64)} (hA : A.length = 25) (n : Nat) :
    (keccak n A).length = 25 := by
  cases n with
  | zero =>
    exact hA
  | succ n =>
    exact length_keccak_round _ _

/-! ## The tables -/

/-- The walk of Algorithm 2 gives the table of offsets. -/
theorem rho_offset_eq : ∀ i : Nat, i < 25 → rho_offset i = rho_offsets.getD i 0 := by
  decide +kernel

/-- The shift register of Algorithm 5 gives the table of round constants. -/
theorem round_constant_eq : ∀ ir : Nat, ir < 24 → round_constant ir = nth ir round_constants := by
  decide +kernel

/-- The lane `(0, 0)` is not rotated (Algorithm 2, step 1). -/
theorem rho_offset_zero : rho_offset 0 = 0 := by
  decide +kernel

/-! ## The standard's equations over bits -/

/-- A rotation as two shifts, which is `rotl64` of the Verus specification. -/
theorem op_rol_eq (v : BitVec 64) {n : Nat} (hn : n < 64) :
    BitVec.rotateLeft v n = if n = 0 then v else v <<< n ||| v >>> (64 - n) := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hn]
  by_cases h : n = 0
  · -- Both shifts of `v` by 0 and by 64.
    subst h
    rw [ite_eq_left rfl, BitVec.shiftLeft_zero, BitVec.ushiftRight_eq_zero (Nat.le_refl 64),
      BitVec.or_zero]
  · -- The definition of the rotation.
    rw [ite_eq_right h]

/-- Bit `z` of a word rotated left by `n` is bit `(z - n) mod 64` of the word. -/
theorem getLsbD_op_rol (v : BitVec 64) {n z : Nat} (hn : n < 64) (hz : z < 64) :
    (BitVec.rotateLeft v n).getLsbD z = v.getLsbD ((z + (64 - n)) % 64) := by
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hn]
  by_cases h : z < n
  · -- The index does not wrap.
    have hlt : z + (64 - n) < 64 := by omega
    simp only [h, ite_true, Nat.mod_eq_of_lt hlt, Nat.add_comm]
  · -- The index wraps.
    have hwrap : (z + (64 - n)) % 64 = z - n := by omega
    simp only [h, hz, decide_true, ite_false, Bool.true_and, hwrap]

/-- The sum of a column, `C[x, z]` of Algorithm 1. -/
theorem theta_c_bit (A : List (BitVec 64)) (x z : Nat) :
    (theta_c A x).getLsbD z =
      (bit A x 0 z ^^ bit A x 1 z ^^ bit A x 2 z ^^ bit A x 3 z ^^ bit A x 4 z) := by
  simp only [theta_c, bit, BitVec.getLsbD_xor, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
    Nat.reduceMul]

theorem bit_lanes (f : Nat → BitVec 64) {x y : Nat} (hx : x < 5) (hy : y < 5) (z : Nat) :
    bit (lanes f) x y z = (f (x + 5 * y)).getLsbD z := by
  have hi : x + 5 * y < 25 := by omega
  rw [bit, nth_lanes f hi]

/-- Algorithm 1: `D[x, z] = C[(x - 1) mod 5, z] ⊕ C[(x + 1) mod 5, (z - 1) mod 64]` and
`A′[x, y, z] = A[x, y, z] ⊕ D[x, z]`. -/
theorem theta_bit (A : List (BitVec 64)) {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    bit (theta A) x y z =
      (bit A x y z ^^ ((theta_c A ((x + 4) % 5)).getLsbD z ^^
        (theta_c A ((x + 1) % 5)).getLsbD ((z + 63) % 64))) := by
  have hm : (x + 5 * y) % 5 = x := by omega
  have h1 : (1 : Nat) < 64 := by decide
  rw [theta, bit_lanes _ hx hy, BitVec.getLsbD_xor, hm, theta_d, BitVec.getLsbD_xor,
    getLsbD_op_rol _ h1 hz, ← bit]

theorem rho_offset_lt : ∀ i : Nat, i < 25 → rho_offset i < 64 := by
  decide +kernel

/-- Algorithm 2: `A′[x, y, z] = A[x, y, (z - offset) mod 64]`. -/
theorem rho_bit (A : List (BitVec 64)) {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    bit (rho A) x y z = bit A x y ((z + (64 - rho_offset (x + 5 * y))) % 64) := by
  have hi : x + 5 * y < 25 := by omega
  rw [rho, bit_lanes _ hx hy, getLsbD_op_rol _ (rho_offset_lt _ hi) hz, ← bit]

/-- Algorithm 3: `A′[x, y, z] = A[(x + 3 y) mod 5, x, z]`. -/
theorem pi_bit (A : List (BitVec 64)) {x y z : Nat} (hx : x < 5) (hy : y < 5) :
    bit (pi A) x y z = bit A ((x + 3 * y) % 5) x z := by
  have hm : (x + 5 * y) % 5 = x := by omega
  have hd : (x + 5 * y) / 5 = y := by omega
  rw [pi, bit_lanes _ hx hy, pi_source, hm, hd, ← bit]

/-- Algorithm 4: `A′[x, y, z] = A[x, y, z] ⊕ ((A[(x + 1) mod 5, y, z] ⊕ 1) · A[(x + 2) mod 5, y,
z])`. -/
theorem chi_bit (A : List (BitVec 64)) {x y z : Nat} (hx : x < 5) (hy : y < 5) (hz : z < 64) :
    bit (chi A) x y z =
      (bit A x y z ^^ ((bit A ((x + 1) % 5) y z ^^ true) && bit A ((x + 2) % 5) y z)) := by
  have hm : (x + 5 * y) % 5 = x := by omega
  have hd : (x + 5 * y) / 5 = y := by omega
  rw [chi, bit_lanes _ hx hy, hm, hd, BitVec.getLsbD_xor, BitVec.getLsbD_and,
    BitVec.getLsbD_not, decide_eq_true hz, Bool.true_and, ← Bool.xor_true, ← bit, ← bit, ← bit]

/-- Algorithm 6, step 4: `A′[0, 0, z] = A[0, 0, z] ⊕ RC[z]`, and the other lanes as they were. -/
theorem iota_bit {A : List (BitVec 64)} (hA : A.length = 25) (ir : Nat) {x y z : Nat} :
    bit (iota A ir) x y z =
      (bit A x y z ^^ (decide (x + 5 * y = 0) && (round_constant ir).getLsbD z)) := by
  have hpos : 0 < A.length := by omega
  by_cases h : x + 5 * y = 0
  · -- Lane (0, 0), which is replaced.
    rw [bit, bit, iota, h, nth, List.getD_eq_getElem?_getD, List.getElem?_set_self hpos,
      Option.getD_some, BitVec.getLsbD_xor, decide_eq_true rfl, Bool.true_and]
  · -- Another lane, which is kept.
    rw [bit, bit, iota, nth, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h),
      ← List.getD_eq_getElem?_getD, decide_eq_false h, Bool.false_and, Bool.xor_false]

/-! ## A round over 25 lanes -/

/-- A round of 25 lanes (Algorithm 7, step 2), as the lanes that `ρ` and `π` leave, `b (x + 5 y)`,
and `χ` of them, over the parities `c` and the sums `d`. A routine computes these lanes, in its own
order. -/
theorem keccak_round_lanes (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
      a20 a21 a22 a23 a24 : BitVec 64) (ir : Nat) :
    keccak_round [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
        a18, a19, a20, a21, a22, a23, a24] ir =
      (let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
       let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
       let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
       let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
       let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
       let d0 := c4 ^^^ BitVec.rotateLeft c1 1
       let d1 := c0 ^^^ BitVec.rotateLeft c2 1
       let d2 := c1 ^^^ BitVec.rotateLeft c3 1
       let d3 := c2 ^^^ BitVec.rotateLeft c4 1
       let d4 := c3 ^^^ BitVec.rotateLeft c0 1
       let b0 := BitVec.rotateLeft (a0 ^^^ d0) 0
       let b1 := BitVec.rotateLeft (a6 ^^^ d1) 44
       let b2 := BitVec.rotateLeft (a12 ^^^ d2) 43
       let b3 := BitVec.rotateLeft (a18 ^^^ d3) 21
       let b4 := BitVec.rotateLeft (a24 ^^^ d4) 14
       let b5 := BitVec.rotateLeft (a3 ^^^ d3) 28
       let b6 := BitVec.rotateLeft (a9 ^^^ d4) 20
       let b7 := BitVec.rotateLeft (a10 ^^^ d0) 3
       let b8 := BitVec.rotateLeft (a16 ^^^ d1) 45
       let b9 := BitVec.rotateLeft (a22 ^^^ d2) 61
       let b10 := BitVec.rotateLeft (a1 ^^^ d1) 1
       let b11 := BitVec.rotateLeft (a7 ^^^ d2) 6
       let b12 := BitVec.rotateLeft (a13 ^^^ d3) 25
       let b13 := BitVec.rotateLeft (a19 ^^^ d4) 8
       let b14 := BitVec.rotateLeft (a20 ^^^ d0) 18
       let b15 := BitVec.rotateLeft (a4 ^^^ d4) 27
       let b16 := BitVec.rotateLeft (a5 ^^^ d0) 36
       let b17 := BitVec.rotateLeft (a11 ^^^ d1) 10
       let b18 := BitVec.rotateLeft (a17 ^^^ d2) 15
       let b19 := BitVec.rotateLeft (a23 ^^^ d3) 56
       let b20 := BitVec.rotateLeft (a2 ^^^ d2) 62
       let b21 := BitVec.rotateLeft (a8 ^^^ d3) 55
       let b22 := BitVec.rotateLeft (a14 ^^^ d4) 39
       let b23 := BitVec.rotateLeft (a15 ^^^ d0) 41
       let b24 := BitVec.rotateLeft (a21 ^^^ d1) 2
       [b0 ^^^ (~~~b1 &&& b2) ^^^ round_constant ir, b1 ^^^ (~~~b2 &&& b3), b2 ^^^ (~~~b3 &&& b4),
         b3 ^^^ (~~~b4 &&& b0), b4 ^^^ (~~~b0 &&& b1), b5 ^^^ (~~~b6 &&& b7),
         b6 ^^^ (~~~b7 &&& b8), b7 ^^^ (~~~b8 &&& b9), b8 ^^^ (~~~b9 &&& b5),
         b9 ^^^ (~~~b5 &&& b6), b10 ^^^ (~~~b11 &&& b12), b11 ^^^ (~~~b12 &&& b13),
         b12 ^^^ (~~~b13 &&& b14), b13 ^^^ (~~~b14 &&& b10), b14 ^^^ (~~~b10 &&& b11),
         b15 ^^^ (~~~b16 &&& b17), b16 ^^^ (~~~b17 &&& b18), b17 ^^^ (~~~b18 &&& b19),
         b18 ^^^ (~~~b19 &&& b15), b19 ^^^ (~~~b15 &&& b16), b20 ^^^ (~~~b21 &&& b22),
         b21 ^^^ (~~~b22 &&& b23), b22 ^^^ (~~~b23 &&& b24), b23 ^^^ (~~~b24 &&& b20),
         b24 ^^^ (~~~b20 &&& b21)]) := by
  -- The definitions unfold at a list of 25 lanes, and the offsets evaluate.
  rfl

/-! ## The rounds are the permutation of note 000014 -/

section
open Standards.Fips202 (Rnd θ ρ π χ ι KECCAK_p)
open Agree.Keccak (arr arr_congr)

theorem string_eq (s) : string s = Agree.Keccak.string (bit s) := by
  ext i h
  simp only [string, Vector.getElem_ofFn, Agree.Keccak.getElem_string, bit]; congr 2; omega

theorem round_eq (s : List (BitVec 64)) {i : Nat} (hi : i < 24) :
    arr (bit (keccak_round s i)) = Rnd (arr (bit s)) i := by
  have θ' (s) : arr (bit (theta s)) = θ (arr (bit s)) :=
    Agree.Keccak.theta_eq _ ▸ arr_congr fun x hx y hy z hz => by
      rw [theta_bit s hx hy hz, theta_c_bit, theta_c_bit]; rfl
  have ρ' (s) : arr (bit (rho s)) = ρ (arr (bit s)) :=
    Agree.Keccak.rho_eq _ ▸ arr_congr fun x hx y hy z hz => by
      have := Agree.Keccak.offsets_lt (x + 5 * y) (by omega)
      rw [rho_bit s hx hy hz, rho_offset_eq _ (by omega), Agree.Keccak.rho]
      exact congrArg (bit s x y <| · % 64) (Nat.add_sub_assoc (Nat.le_of_lt this) z).symm
  have π' (s) : arr (bit (pi s)) = π (arr (bit s)) :=
    Agree.Keccak.pi_eq _ ▸ arr_congr fun x hx y hy z _ => pi_bit s hx hy
  have χ' (s) : arr (bit (chi s)) = χ (arr (bit s)) :=
    Agree.Keccak.chi_eq _ ▸ arr_congr fun x hx y hy z hz => by
      rw [chi_bit s hx hy hz, Bool.xor_true]; rfl
  have c : ∀ i < 24, (round_constant i).toNat = Agree.Keccak.constants.getD i 0 := by
    decide +kernel
  rw [Rnd, ← θ', ← ρ', ← π', ← χ', ← Agree.Keccak.iota_eq _ hi, keccak_round]
  refine arr_congr fun x hx y hy z hz => ?_
  rw [iota_bit (by rw [chi, length_lanes]), Agree.Keccak.iota, ← c i hi]
  split
  next h => simp [h, BitVec.testBit_toNat]
  next h => rw [decide_eq_false (by omega), Bool.false_and, Bool.xor_false]

theorem string_keccak (s : List (BitVec 64)) :
    string (keccak 24 s) = KECCAK_p 1600 24 (string s) := by
  have e (n) :
      keccak n s = (List.range n).foldl (fun s i => keccak_round s (24 - 24 + i)) s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [keccak, ih, List.range_succ, List.foldl_append]; simp
  rw [string_eq, string_eq, e]
  exact (Agree.Keccak.rounds_eq bit (fun _ => True) _
    (fun s _ i hi => ⟨trivial, round_eq s hi⟩) (Nat.le_refl _) s trivial).2

theorem keccak_f_eq (s : List (BitVec 64)) : keccak_f s = keccak 24 s := by
  have hl : (keccak 24 s).length = 25 := length_keccak_round _ _
  unfold keccak_f
  show (lanes fun l => of_bit_fn
    (fun z => (KECCAK_p 1600 24 (string s)).toList.getD (64 * l + z) false) 64) = _
  rw [← string_keccak]
  generalize keccak 24 s = t at hl
  refine List.ext_getElem (by rw [length_lanes, hl]) fun l _ h => ?_
  refine BitVec.eq_of_getLsbD_eq fun z hz => ?_
  simp only [lanes, List.getElem_map, List.getElem_range, getLsbD_of_bit_fn]
  simp [-BitVec.getLsbD_eq_getElem, string, nth, hz, h, show 64 * l + z < 1600 by omega,
    show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]

theorem string_keccak_f (s : List (BitVec 64)) :
    string (keccak_f s) = KECCAK_p 1600 24 (string s) := keccak_f_eq s ▸ string_keccak s

end

end FrodoAsm.Keccak
