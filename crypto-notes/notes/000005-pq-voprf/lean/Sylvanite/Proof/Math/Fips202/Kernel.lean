import Sylvanite.Spec.Lemmas.Math.Fips202.IncrementalMore
/-! Keccak-f on numbers, which the kernel evaluates quickly. Written by tools/gen/fips202.py. -/
namespace Sylvanite.Fips202.Kernel

/-- `k n`, after the kernel has evaluated `n`. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k m.succ) n

theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl

def rot (a k j : Nat) : Nat := Nat.lor (Nat.mod (Nat.shiftLeft a k) 18446744073709551616) (Nat.shiftRight a j)

theorem toNat_rot (a : BitVec 64) (k : Nat) (h : k < 64) :
    (a.rotateLeft k).toNat = rot a.toNat k (64 - k) := by
  rw [BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt h]; rfl

abbrev K (α : Type) := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α

def forceAll {α : Type} (k : K α) (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 : Nat) : α :=
  force e0 fun e0 => force e1 fun e1 => force e2 fun e2 => force e3 fun e3 => force e4 fun e4 => force e5 fun e5 => force e6 fun e6 => force e7 fun e7 => force e8 fun e8 => force e9 fun e9 => force e10 fun e10 => force e11 fun e11 => force e12 fun e12 => force e13 fun e13 => force e14 fun e14 => force e15 fun e15 => force e16 fun e16 => force e17 fun e17 => force e18 fun e18 => force e19 fun e19 => force e20 fun e20 => force e21 fun e21 => force e22 fun e22 => force e23 fun e23 => force e24 fun e24 => k e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24

def chi {α : Type} (k : K α) (rc b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 : Nat) : α :=
  forceAll k (Nat.xor (Nat.xor b0 (Nat.land (Nat.sub 18446744073709551615 b1) b2)) rc)
    (Nat.xor b1 (Nat.land (Nat.sub 18446744073709551615 b2) b3))
    (Nat.xor b2 (Nat.land (Nat.sub 18446744073709551615 b3) b4))
    (Nat.xor b3 (Nat.land (Nat.sub 18446744073709551615 b4) b0))
    (Nat.xor b4 (Nat.land (Nat.sub 18446744073709551615 b0) b1))
    (Nat.xor b5 (Nat.land (Nat.sub 18446744073709551615 b6) b7))
    (Nat.xor b6 (Nat.land (Nat.sub 18446744073709551615 b7) b8))
    (Nat.xor b7 (Nat.land (Nat.sub 18446744073709551615 b8) b9))
    (Nat.xor b8 (Nat.land (Nat.sub 18446744073709551615 b9) b5))
    (Nat.xor b9 (Nat.land (Nat.sub 18446744073709551615 b5) b6))
    (Nat.xor b10 (Nat.land (Nat.sub 18446744073709551615 b11) b12))
    (Nat.xor b11 (Nat.land (Nat.sub 18446744073709551615 b12) b13))
    (Nat.xor b12 (Nat.land (Nat.sub 18446744073709551615 b13) b14))
    (Nat.xor b13 (Nat.land (Nat.sub 18446744073709551615 b14) b10))
    (Nat.xor b14 (Nat.land (Nat.sub 18446744073709551615 b10) b11))
    (Nat.xor b15 (Nat.land (Nat.sub 18446744073709551615 b16) b17))
    (Nat.xor b16 (Nat.land (Nat.sub 18446744073709551615 b17) b18))
    (Nat.xor b17 (Nat.land (Nat.sub 18446744073709551615 b18) b19))
    (Nat.xor b18 (Nat.land (Nat.sub 18446744073709551615 b19) b15))
    (Nat.xor b19 (Nat.land (Nat.sub 18446744073709551615 b15) b16))
    (Nat.xor b20 (Nat.land (Nat.sub 18446744073709551615 b21) b22))
    (Nat.xor b21 (Nat.land (Nat.sub 18446744073709551615 b22) b23))
    (Nat.xor b22 (Nat.land (Nat.sub 18446744073709551615 b23) b24))
    (Nat.xor b23 (Nat.land (Nat.sub 18446744073709551615 b24) b20))
    (Nat.xor b24 (Nat.land (Nat.sub 18446744073709551615 b20) b21))

def rhoPi {α : Type} (k : K α) (rc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 d0 d1 d2 d3 d4 : Nat) : α :=
  chi k rc (rot (Nat.xor a0 d0) 0 64)
    (rot (Nat.xor a6 d1) 44 20)
    (rot (Nat.xor a12 d2) 43 21)
    (rot (Nat.xor a18 d3) 21 43)
    (rot (Nat.xor a24 d4) 14 50)
    (rot (Nat.xor a3 d3) 28 36)
    (rot (Nat.xor a9 d4) 20 44)
    (rot (Nat.xor a10 d0) 3 61)
    (rot (Nat.xor a16 d1) 45 19)
    (rot (Nat.xor a22 d2) 61 3)
    (rot (Nat.xor a1 d1) 1 63)
    (rot (Nat.xor a7 d2) 6 58)
    (rot (Nat.xor a13 d3) 25 39)
    (rot (Nat.xor a19 d4) 8 56)
    (rot (Nat.xor a20 d0) 18 46)
    (rot (Nat.xor a4 d4) 27 37)
    (rot (Nat.xor a5 d0) 36 28)
    (rot (Nat.xor a11 d1) 10 54)
    (rot (Nat.xor a17 d2) 15 49)
    (rot (Nat.xor a23 d3) 56 8)
    (rot (Nat.xor a2 d2) 62 2)
    (rot (Nat.xor a8 d3) 55 9)
    (rot (Nat.xor a14 d4) 39 25)
    (rot (Nat.xor a15 d0) 41 23)
    (rot (Nat.xor a21 d1) 2 62)

def theta {α : Type} (k : K α) (rc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 c0 c1 c2 c3 c4 : Nat) : α :=
  rhoPi k rc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 (Nat.xor c4 (rot c1 1 63)) (Nat.xor c0 (rot c2 1 63)) (Nat.xor c1 (rot c3 1 63)) (Nat.xor c2 (rot c4 1 63)) (Nat.xor c3 (rot c0 1 63))

def round {α : Type} (k : K α) (rc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : Nat) : α :=
  theta k rc a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 (Nat.xor (Nat.xor (Nat.xor (Nat.xor a0 a5) a10) a15) a20) (Nat.xor (Nat.xor (Nat.xor (Nat.xor a1 a6) a11) a16) a21) (Nat.xor (Nat.xor (Nat.xor (Nat.xor a2 a7) a12) a17) a22) (Nat.xor (Nat.xor (Nat.xor (Nat.xor a3 a8) a13) a18) a23) (Nat.xor (Nat.xor (Nat.xor (Nat.xor a4 a9) a14) a19) a24)

def rounds {α : Type} (k : K α) : List Nat → K α
  | [] => k
  | rc :: r => round (rounds k r) rc

/-- `k` on the lanes of a state. -/
def app {α : Type} (k : K α) (s : List (BitVec 64)) : α := k (s.getD 0 0).toNat (s.getD 1 0).toNat (s.getD 2 0).toNat (s.getD 3 0).toNat (s.getD 4 0).toNat (s.getD 5 0).toNat (s.getD 6 0).toNat (s.getD 7 0).toNat (s.getD 8 0).toNat (s.getD 9 0).toNat (s.getD 10 0).toNat (s.getD 11 0).toNat (s.getD 12 0).toNat (s.getD 13 0).toNat (s.getD 14 0).toNat (s.getD 15 0).toNat (s.getD 16 0).toNat (s.getD 17 0).toNat (s.getD 18 0).toNat (s.getD 19 0).toNat (s.getD 20 0).toNat (s.getD 21 0).toNat (s.getD 22 0).toNat (s.getD 23 0).toNat (s.getD 24 0).toNat

theorem round_eq {α : Type} (k : K α) (rc : BitVec 64) (s : List (BitVec 64)) :
    app (round k rc.toNat) s = app k (Fips202.round s rc) := by
  simp only [app, round, theta, rhoPi, chi, forceAll, force_eq, Nat.xor_eq, Nat.land_eq, Nat.sub_eq,
    Fips202.round, iota, Fips202.chi, pi, rho, Fips202.theta, lane, ofLanes, rhoOffsets,
    List.range, List.range.loop, List.map, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceMod,
    Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_not,
    Nat.reduceLT, toNat_rot, Nat.reducePow, Nat.reduceSub, BitVec.ofNat_eq_ofNat]

theorem rounds_eq {α : Type} (k : K α) (r s : List (BitVec 64)) :
    app (rounds k (r.map BitVec.toNat)) s = app k (r.foldl Fips202.round s) := by
  induction r generalizing s with
  | nil => rfl
  | cons c r ih => rw [List.map_cons, rounds, round_eq, ih, List.foldl_cons]

def done : K (List (BitVec 64)) := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => [.ofNat 64 a0, .ofNat 64 a1, .ofNat 64 a2, .ofNat 64 a3, .ofNat 64 a4, .ofNat 64 a5, .ofNat 64 a6, .ofNat 64 a7, .ofNat 64 a8, .ofNat 64 a9, .ofNat 64 a10, .ofNat 64 a11, .ofNat 64 a12, .ofNat 64 a13, .ofNat 64 a14, .ofNat 64 a15, .ofNat 64 a16, .ofNat 64 a17, .ofNat 64 a18, .ofNat 64 a19, .ofNat 64 a20, .ofNat 64 a21, .ofNat 64 a22, .ofNat 64 a23, .ofNat 64 a24]

def keccak (s : List (BitVec 64)) : List (BitVec 64) :=
  app (rounds done (roundConstants.map BitVec.toNat)) s

theorem keccak_eq : keccakF = keccak := by
  funext s
  have h : (keccakF s).length = 25 := by
    rw [keccakF, show roundConstants = roundConstants.dropLast ++ [0x8000000080008008#64] from rfl,
      List.foldl_append]
    rfl
  rw [keccak, rounds_eq, ← keccakF]
  generalize keccakF s = t at h
  match t, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24], _ =>
    simp only [app, done, List.getD_cons_zero, List.getD_cons_succ, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Sylvanite.Fips202.Kernel
