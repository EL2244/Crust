import Refine.MoulinMajorityFull.Proof.SpongeSpec
namespace Refine.MoulinMajorityFull.Keccak.Known
open Common (Bytes)
open Shared.Games.Roster (field)
open Refine.MoulinMajorityFull.Keccak.Spec hiding State
export Refine.MoulinMajorityFull.Keccak.Spec (cell round pi)

def hold {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.casesOn x (k 0) fun n => k n.succ
theorem hold_eq {α : Type} (x : ℕ) (k : ℕ → α) : hold x k = k x := by cases x <;> rfl
def sum5 (a b c d e : ℕ) : ℕ := Nat.xor (Nat.xor (Nat.xor (Nat.xor a b) c) d) e
def turn (x n m : ℕ) : ℕ := Nat.lor (Nat.shiftLeft (Nat.mod x 18446744073709551616) n) (Nat.shiftRight (Nat.mod x 18446744073709551616) m)
def mix (a b c : ℕ) : ℕ := Nat.xor a (Nat.land (Nat.xor b 18446744073709551615) c)
def step : List ℕ → ℕ → List ℕ
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24], c =>
    hold (sum5 a0 a5 a10 a15 a20) fun c0 =>
    hold (sum5 a1 a6 a11 a16 a21) fun c1 =>
    hold (sum5 a2 a7 a12 a17 a22) fun c2 =>
    hold (sum5 a3 a8 a13 a18 a23) fun c3 =>
    hold (sum5 a4 a9 a14 a19 a24) fun c4 =>
    hold (Nat.xor c4 (turn c1 1 63)) fun d0 =>
    hold (Nat.xor c0 (turn c2 1 63)) fun d1 =>
    hold (Nat.xor c1 (turn c3 1 63)) fun d2 =>
    hold (Nat.xor c2 (turn c4 1 63)) fun d3 =>
    hold (Nat.xor c3 (turn c0 1 63)) fun d4 =>
    hold (turn (Nat.xor a0 d0) 0 64) fun b0 => hold (turn (Nat.xor a6 d1) 44 20) fun b1 =>
    hold (turn (Nat.xor a12 d2) 43 21) fun b2 => hold (turn (Nat.xor a18 d3) 21 43) fun b3 =>
    hold (turn (Nat.xor a24 d4) 14 50) fun b4 =>
    hold (turn (Nat.xor a3 d3) 28 36) fun b5 => hold (turn (Nat.xor a9 d4) 20 44) fun b6 =>
    hold (turn (Nat.xor a10 d0) 3 61) fun b7 => hold (turn (Nat.xor a16 d1) 45 19) fun b8 =>
    hold (turn (Nat.xor a22 d2) 61 3) fun b9 =>
    hold (turn (Nat.xor a1 d1) 1 63) fun b10 => hold (turn (Nat.xor a7 d2) 6 58) fun b11 =>
    hold (turn (Nat.xor a13 d3) 25 39) fun b12 => hold (turn (Nat.xor a19 d4) 8 56) fun b13 =>
    hold (turn (Nat.xor a20 d0) 18 46) fun b14 =>
    hold (turn (Nat.xor a4 d4) 27 37) fun b15 => hold (turn (Nat.xor a5 d0) 36 28) fun b16 =>
    hold (turn (Nat.xor a11 d1) 10 54) fun b17 => hold (turn (Nat.xor a17 d2) 15 49) fun b18 =>
    hold (turn (Nat.xor a23 d3) 56 8) fun b19 =>
    hold (turn (Nat.xor a2 d2) 62 2) fun b20 => hold (turn (Nat.xor a8 d3) 55 9) fun b21 =>
    hold (turn (Nat.xor a14 d4) 39 25) fun b22 => hold (turn (Nat.xor a15 d0) 41 23) fun b23 =>
    hold (turn (Nat.xor a21 d1) 2 62) fun b24 =>
    [Nat.xor (mix b0 b1 b2) c, mix b1 b2 b3, mix b2 b3 b4, mix b3 b4 b0, mix b4 b0 b1,
     mix b5 b6 b7, mix b6 b7 b8, mix b7 b8 b9, mix b8 b9 b5, mix b9 b5 b6,
     mix b10 b11 b12, mix b11 b12 b13, mix b12 b13 b14, mix b13 b14 b10, mix b14 b10 b11,
     mix b15 b16 b17, mix b16 b17 b18, mix b17 b18 b19, mix b18 b19 b15, mix b19 b15 b16,
     mix b20 b21 b22, mix b21 b22 b23, mix b22 b23 b24, mix b23 b24 b20, mix b24 b20 b21]
  | l, _ => l
def constants : List ℕ := [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B, 0x0000000080000001,
  0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
  0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
def fast (l : List ℕ) : List ℕ := constants.foldl step l
def state (l : List ℕ) : State := Vector.ofFn fun i => .ofNat 64 (l.getD i 0)

theorem of_xor (a b : ℕ) : BitVec.ofNat 64 (Nat.xor a b) = .ofNat 64 a ^^^ .ofNat 64 b := BitVec.ofNat_xor
theorem of_sum5 (a b c d e : ℕ) : BitVec.ofNat 64 (sum5 a b c d e) =
    .ofNat 64 a ^^^ .ofNat 64 b ^^^ .ofNat 64 c ^^^ .ofNat 64 d ^^^ .ofNat 64 e := by simp only [sum5, of_xor]
theorem of_mix (a b c : ℕ) : BitVec.ofNat 64 (mix a b c) = .ofNat 64 a ^^^ (~~~.ofNat 64 b &&& .ofNat 64 c) := by
  rw [mix, of_xor, show Nat.land (Nat.xor b _) c = Nat.xor b _ &&& c from rfl, BitVec.ofNat_and, of_xor, ← BitVec.xor_allOnes]
  rfl
theorem of_turn (x n m : ℕ) (h : n < 64 ∧ m = 64 - n) : BitVec.ofNat 64 (turn x n m) = (BitVec.ofNat 64 x).rotateLeft n := by
  obtain ⟨h, rfl⟩ := h
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, show turn x n (64 - n) = (x % 2 ^ 64) <<< n ||| (x % 2 ^ 64) >>> (64 - n) from rfl,
    BitVec.ofNat_or]
  refine congrArg₂ _ (BitVec.eq_of_toNat_eq (by simp)) (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
  exact Nat.mod_eq_of_lt ((Nat.shiftRight_le ..).trans_lt (Nat.mod_lt _ (by decide)))
theorem cell_cells (f : ℕ → ℕ → Lane) (x y : ℕ) : cell (cells f) x y = f (x % 5) (y % 5) := by
  have h : x % 5 + 5 * (y % 5) < 25 := by omega
  simp only [cell, lane, cells, Vector.getElem?_ofFn, dif_pos h, Option.getD_some]
  congr 1 <;> omega
theorem cell_state (l : List ℕ) (x y : ℕ) : cell (state l) x y = .ofNat 64 (l.getD (x % 5 + 5 * (y % 5)) 0) := by
  have h : x % 5 + 5 * (y % 5) < 25 := by omega
  simp only [cell, lane, state, Vector.getElem?_ofFn, dif_pos h, Option.getD_some]
theorem state_get (l : List ℕ) (i : ℕ) (h : i < 25) : (state l)[i] = .ofNat 64 (l.getD i 0) := Vector.getElem_ofFn ..
theorem offsets : offset 0 0 = 0 ∧ offset 1 0 = 1 ∧ offset 2 0 = 62 ∧ offset 3 0 = 28 ∧ offset 4 0 = 27 ∧ offset 0 1 = 36 ∧ offset 1 1 = 44 ∧
    offset 2 1 = 6 ∧ offset 3 1 = 55 ∧ offset 4 1 = 20 ∧ offset 0 2 = 3 ∧ offset 1 2 = 10 ∧ offset 2 2 = 43 ∧
    offset 3 2 = 25 ∧ offset 4 2 = 39 ∧ offset 0 3 = 41 ∧ offset 1 3 = 45 ∧ offset 2 3 = 15 ∧ offset 3 3 = 21 ∧
    offset 4 3 = 8 ∧ offset 0 4 = 18 ∧ offset 1 4 = 2 ∧ offset 2 4 = 61 ∧ offset 3 4 = 56 ∧ offset 4 4 = 14 := by decide +kernel
theorem round_cell (A : State) (c : Lane) (i : ℕ) (h : i < 25) : (round A c)[i] =
    let x := cell (chi (pi (rho (theta A)))) (i % 5) (i / 5); if i = 0 then x ^^^ c else x := by
  have e : i % 5 % 5 + 5 * (i / 5 % 5) = i := by omega
  simp only [round, iota, Vector.getElem_set, cell, lane, e, Vector.getElem?_eq_getElem h, Option.getD_some, eq_comm (a := 0)]
  split
  · next z => subst z; rfl
  · rfl
theorem step_eq (l : List ℕ) (h : l.length = 25) (c : ℕ) :
    round (state l) (.ofNat 64 c) = state (step l c) ∧ (step l c).length = 25 := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24], _ =>
    simp only [step, hold_eq]
    refine ⟨Vector.ext fun i hi => ?_, rfl⟩
    rw [round_cell _ _ _ hi, state_get]
    simp only [chi, pi, rho, theta, parity, cell_cells, cell_state]
    interval_cases i <;>
      simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, offsets, List.getD_cons_succ, List.getD_cons_zero,
        of_xor, of_mix, of_sum5, if_true, if_false, OfNat.ofNat_ne_zero, one_ne_zero] <;>
      simp (disch := decide) only [of_turn, of_xor, of_sum5]
theorem fast_eq (l : List ℕ) (h : l.length = 25) : keccakF (state l) = state (fast l) ∧ (fast l).length = 25 := by
  have e : (List.range 24).map constant = constants.map (BitVec.ofNat 64) := by decide +kernel
  rewrite [Fips204.Keccak.keccakF_fun]; beta_reduce
  rw [e, fast]
  generalize constants = cs
  induction cs generalizing l with
  | nil => exact ⟨rfl, h⟩
  | cons c cs ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, (step_eq l h c).1]; exact ih _ (step_eq l h c).2
end Refine.MoulinMajorityFull.Keccak.Known
