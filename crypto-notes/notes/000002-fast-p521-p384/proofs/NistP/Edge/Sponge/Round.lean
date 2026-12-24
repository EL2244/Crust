import NistP.Edge.Sponge.Model
/-!
# The rounds of the code, against the round of the specification

The C text (shake256.h) computes a round plane by plane, the Rust example by a table of sources and rotations.
Written out here as functions of 25 words, with the names of the code; a reading of the code meets these forms.
-/
namespace NistP.Edge.Sponge
open NistP.Hash NistP.Hash.Keccak

/-- `ROL` of shake256.h, for `0 < n < 64`. -/
def rol (x : UInt64) (n : UInt64) : UInt64 := x <<< n ||| x >>> (64 - n)

/-- `PLANE`: five words of the next state. -/
def plane (b0 b1 b2 b3 b4 : UInt64) : List UInt64 :=
  [b0 ^^^ (~~~b1 &&& b2), b1 ^^^ (~~~b2 &&& b3), b2 ^^^ (~~~b3 &&& b4), b3 ^^^ (~~~b4 &&& b0), b4 ^^^ (~~~b0 &&& b1)]

/-- `ROUND` of shake256.h, then the round constant. -/
def planes (a : List UInt64) (rc : UInt64) : List UInt64 :=
  let a := fun i => a.getD i 0
  let c := fun x => a x ^^^ a (x + 5) ^^^ a (x + 10) ^^^ a (x + 15) ^^^ a (x + 20)
  let d := [c 4 ^^^ rol (c 1) 1, c 0 ^^^ rol (c 2) 1, c 1 ^^^ rol (c 3) 1, c 2 ^^^ rol (c 4) 1, c 3 ^^^ rol (c 0) 1]
  let take := fun i n => rol (a i ^^^ d.getD (i % 5) 0) n
  let e := plane (a 0 ^^^ d.getD 0 0) (take 6 44) (take 12 43) (take 18 21) (take 24 14) ++
    plane (take 3 28) (take 9 20) (take 10 3) (take 16 45) (take 22 61) ++
    plane (take 1 1) (take 7 6) (take 13 25) (take 19 8) (take 20 18) ++
    plane (take 4 27) (take 5 36) (take 11 10) (take 17 15) (take 23 56) ++
    plane (take 2 62) (take 8 55) (take 14 39) (take 15 41) (take 21 2)
  iota rc e

/-- `FROM` of the Rust example. -/
def from_ : List (Nat × Nat) :=
  [(0, 0), (6, 44), (12, 43), (18, 21), (24, 14), (3, 28), (9, 20), (10, 3), (16, 45), (22, 61), (1, 1), (7, 6), (13, 25),
   (19, 8), (20, 18), (4, 27), (5, 36), (11, 10), (17, 15), (23, 56), (2, 62), (8, 55), (14, 39), (15, 41), (21, 2)]

/-- The round of the Rust example, with `rotate_left` as the specification's `rotl`. -/
def tabled (a : List UInt64) (rc : UInt64) : List UInt64 :=
  let a := fun i => a.getD i 0
  let c := fun x => a x ^^^ a (x + 5) ^^^ a (x + 10) ^^^ a (x + 15) ^^^ a (x + 20)
  let d := fun x => c ((x + 4) % 5) ^^^ rotl (c ((x + 1) % 5)) 1
  let b := fun i => rotl (a (from_.getD i (0, 0)).1 ^^^ d ((from_.getD i (0, 0)).1 % 5)) (UInt64.ofNat (from_.getD i (0, 0)).2)
  iota rc ((List.range 25).map fun i => b i ^^^ (~~~b (i - i % 5 + (i + 1) % 5) &&& b (i - i % 5 + (i + 2) % 5)))

theorem eq25 (a : List UInt64) (h : a.length = 25) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18
    a19 a20 a21 a22 a23 a24, a = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
      a20, a21, a22, a23, a24] := by
  match a, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24], _ =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem planes_eq (a : List UInt64) (h : a.length = 25) (rc : UInt64) : planes a rc = round a rc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    rfl⟩ := eq25 a h
  rfl

theorem tabled_eq (a : List UInt64) (h : a.length = 25) (rc : UInt64) : tabled a rc = round a rc := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    rfl⟩ := eq25 a h
  rfl

/-- PERMUTE of shake256.h: the rounds two at a time, from the state to a copy and back. -/
theorem permute_planes (a : State) (h : a.length = 25) :
    permute a = (List.range 24).foldl (fun a r => planes a (roundConstants.getD r 0)) a := by
  have key : ∀ (l : List UInt64) (a : State), a.length = 25 → l.foldl round a = l.foldl (fun a rc => planes a rc) a := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons rc l ih => intro a h; rw [List.foldl_cons, List.foldl_cons, planes_eq a h, ih _ (length_round a rc)]
  rw [permute_eq, key _ _ h]
  rfl

end NistP.Edge.Sponge
