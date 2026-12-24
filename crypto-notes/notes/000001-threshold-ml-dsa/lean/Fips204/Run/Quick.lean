import Fips204.Statement.Algorithms
import Fips204.Proof.Keccak
/-! # Keccak-f with its rounds written out

The definitions of Keccak compute the rotation offsets and the round constants afresh at each use. fastF has them as tables and
is shown equal to keccakF. -/
namespace Fips204.Run
open Keccak

theorem lane_ext {A B : State} (h : ∀ l < 25, lane A l = lane B l) : A = B :=
  Vector.ext fun l hl => by simpa [lane, hl] using h l hl
theorem lane_set (A : State) (i l : ℕ) (v : Lane) :
    lane (A.setIfInBounds i v) l = if i = l ∧ l < 25 then v else lane A l := by
  unfold lane
  rw [Vector.getElem?_setIfInBounds]
  by_cases h : i = l
  · subst h; by_cases h' : i < 25 <;> simp [h']
  · simp [h]
theorem lane_cells (f : ℕ → ℕ → Lane) (l : ℕ) (h : l < 25) : lane (cells f) l = f (l % 5) (l / 5) := by simp [lane, cells, h]
/-- One round, written out lane by lane. -/
def quick (c : Lane) (A : State) : State :=
  let a0 := lane A 0
  let a1 := lane A 1
  let a2 := lane A 2
  let a3 := lane A 3
  let a4 := lane A 4
  let a5 := lane A 5
  let a6 := lane A 6
  let a7 := lane A 7
  let a8 := lane A 8
  let a9 := lane A 9
  let a10 := lane A 10
  let a11 := lane A 11
  let a12 := lane A 12
  let a13 := lane A 13
  let a14 := lane A 14
  let a15 := lane A 15
  let a16 := lane A 16
  let a17 := lane A 17
  let a18 := lane A 18
  let a19 := lane A 19
  let a20 := lane A 20
  let a21 := lane A 21
  let a22 := lane A 22
  let a23 := lane A 23
  let a24 := lane A 24
  let p0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20
  let p1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21
  let p2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22
  let p3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23
  let p4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24
  let d0 := p4 ^^^ p1.rotateLeft 1
  let d1 := p0 ^^^ p2.rotateLeft 1
  let d2 := p1 ^^^ p3.rotateLeft 1
  let d3 := p2 ^^^ p4.rotateLeft 1
  let d4 := p3 ^^^ p0.rotateLeft 1
  let b0 := (a0 ^^^ d0).rotateLeft 0
  let b1 := (a6 ^^^ d1).rotateLeft 44
  let b2 := (a12 ^^^ d2).rotateLeft 43
  let b3 := (a18 ^^^ d3).rotateLeft 21
  let b4 := (a24 ^^^ d4).rotateLeft 14
  let b5 := (a3 ^^^ d3).rotateLeft 28
  let b6 := (a9 ^^^ d4).rotateLeft 20
  let b7 := (a10 ^^^ d0).rotateLeft 3
  let b8 := (a16 ^^^ d1).rotateLeft 45
  let b9 := (a22 ^^^ d2).rotateLeft 61
  let b10 := (a1 ^^^ d1).rotateLeft 1
  let b11 := (a7 ^^^ d2).rotateLeft 6
  let b12 := (a13 ^^^ d3).rotateLeft 25
  let b13 := (a19 ^^^ d4).rotateLeft 8
  let b14 := (a20 ^^^ d0).rotateLeft 18
  let b15 := (a4 ^^^ d4).rotateLeft 27
  let b16 := (a5 ^^^ d0).rotateLeft 36
  let b17 := (a11 ^^^ d1).rotateLeft 10
  let b18 := (a17 ^^^ d2).rotateLeft 15
  let b19 := (a23 ^^^ d3).rotateLeft 56
  let b20 := (a2 ^^^ d2).rotateLeft 62
  let b21 := (a8 ^^^ d3).rotateLeft 55
  let b22 := (a14 ^^^ d4).rotateLeft 39
  let b23 := (a15 ^^^ d0).rotateLeft 41
  let b24 := (a21 ^^^ d1).rotateLeft 2
  #v[b0 ^^^ (~~~b1 &&& b2) ^^^ c, b1 ^^^ (~~~b2 &&& b3), b2 ^^^ (~~~b3 &&& b4), b3 ^^^ (~~~b4 &&& b0), b4 ^^^ (~~~b0 &&& b1), b5 ^^^ (~~~b6 &&& b7), b6 ^^^ (~~~b7 &&& b8), b7 ^^^ (~~~b8 &&& b9), b8 ^^^ (~~~b9 &&& b5), b9 ^^^ (~~~b5 &&& b6), b10 ^^^ (~~~b11 &&& b12), b11 ^^^ (~~~b12 &&& b13), b12 ^^^ (~~~b13 &&& b14), b13 ^^^ (~~~b14 &&& b10), b14 ^^^ (~~~b10 &&& b11), b15 ^^^ (~~~b16 &&& b17), b16 ^^^ (~~~b17 &&& b18), b17 ^^^ (~~~b18 &&& b19), b18 ^^^ (~~~b19 &&& b15), b19 ^^^ (~~~b15 &&& b16), b20 ^^^ (~~~b21 &&& b22), b21 ^^^ (~~~b22 &&& b23), b22 ^^^ (~~~b23 &&& b24), b23 ^^^ (~~~b24 &&& b20), b24 ^^^ (~~~b20 &&& b21)]
def offs : List ℕ := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
theorem offset_eq : ∀ x < 5, ∀ y < 5, offset x y = offs.getD (x + 5 * y) 0 := by decide +kernel
theorem lane_rho (A : State) (l : ℕ) (h : l < 25) : lane (rho A) l = (lane A l).rotateLeft (offs.getD l 0) := by
  rw [rho, lane_cells _ _ h, offset_eq _ (by omega) _ (by omega), cell, show l % 5 + 5 * (l / 5) = l by omega,
    show l % 5 % 5 + 5 * (l / 5 % 5) = l by omega]
theorem quick_eq (c : Lane) (A : State) : quick c A = round A c := by
  have hb (l : ℕ) (h : l < 25) : lane (pi (rho (theta A))) l = (lane (theta A) ((l % 5 + 3 * (l / 5)) % 5 + 5 * (l % 5))).rotateLeft
      (offs.getD ((l % 5 + 3 * (l / 5)) % 5 + 5 * (l % 5)) 0) := by
    rw [pi, lane_cells _ _ h, cell, Nat.mod_mod, lane_rho _ _ (by omega)]
  have ht (l : ℕ) (h : l < 25) : lane (theta A) l = lane A l ^^^ (parity A (l % 5 + 4) ^^^ (parity A (l % 5 + 1)).rotateLeft 1) := by
    rw [theta, lane_cells _ _ h, cell, show l % 5 % 5 + 5 * (l / 5 % 5) = l by omega]
  have hc (B : State) (l : ℕ) (h : l < 25) : lane (iota c (chi B)) l = (fun z => if l = 0 then z ^^^ c else z)
      (lane B l ^^^ (~~~lane B ((l % 5 + 1) % 5 + 5 * (l / 5)) &&& lane B ((l % 5 + 2) % 5 + 5 * (l / 5)))) := by
    have e : lane (chi B) l = lane B l ^^^ (~~~lane B ((l % 5 + 1) % 5 + 5 * (l / 5)) &&& lane B ((l % 5 + 2) % 5 + 5 * (l / 5))) := by
      rw [chi, lane_cells _ _ h, cell, cell, cell, show l % 5 % 5 + 5 * (l / 5 % 5) = l by omega, show l / 5 % 5 = l / 5 by omega]
    rw [← e, iota]
    by_cases z : l = 0
    · subst z; simp [lane]
    · simp [lane, h, z, Vector.getElem_set_ne _ _ (Ne.symm z)]
  refine lane_ext fun l hl => ?_
  unfold Keccak.round
  rw [hc _ _ hl, hb _ hl, hb _ (by omega), hb _ (by omega), ht _ (by omega), ht _ (by omega), ht _ (by omega)]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨
      l = 14 ∨ l = 15 ∨ l = 16 ∨ l = 17 ∨ l = 18 ∨ l = 19 ∨ l = 20 ∨ l = 21 ∨ l = 22 ∨ l = 23 ∨ l = 24 := by omega
  all_goals rfl
def constants : List Lane := [0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
theorem constants_eq : constants = (List.range 24).map constant := by decide +kernel

def fastF (A : State) : State := constants.foldl (fun A c => quick c A) A
theorem fastF_eq : fastF = keccakF := funext fun A => by
  rw [fastF, keccakF_form, constants_eq]; simp only [quick_eq]

end Fips204.Run
