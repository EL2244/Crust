import Refine.GlazeLasting.Statement.Relation
/-! # Values, ranges and the witness of the proof of a score (section 7 of specs/glaze-lasting-samples.md)

Places 0 to 399 hold the leaf, 400 to 465 the first stage and those from 466 on the second stage. The tables of shells are read from the crate glaze. -/
noncomputable section
namespace Refine.GlazeSamples.Score
open Finset Classical
open Common (Bytes)
open Fips204 (R)
open Mldsa (read intProduct)
open Glaze (F Four Hash stream roundedUp sq)
open GlazeJoined (adjoined low high residues)
open GlazeLasting.Merged (Leaf)

structure Numbers where (m0 m1 b C slack tau : ℤ)
def Numbers.Taken (n : Numbers) : Prop := 0 < n.m0 ∧ n.m0 < 2 ^ 7 ∧ 0 ≤ n.m1 ∧ n.m1 < 2 ^ 11 ∧ 0 < n.b ∧ n.b ≤ 45200 ∧ (n.tau = 49 ∨ n.tau = 60) ∧
  |n.C| < 2 ^ 40 ∧ 2 ^ 28 ≤ n.slack ∧ n.slack < 2 ^ 32
/-- What prover and verifier share. The hashes of matrix and weights read it through binding and the slack alone. These 64 bytes are given here, and the signer forms them as the hash of the
statement (Refine.GlazeLevers.Main.signed). toss gives the coins of the split, and lambda, score and link are those of the attempt. -/
structure Input where
  (context binding : Bytes)
  attempt : ℕ
  row : Numbers
  c : R
  /-- The rounded rotation, by rows. -/
  rotation : List ℤ
  toss : Bytes
  shifts : ℕ × ℕ
  lambda : Four
  score : F
  link : Four
def Input.Formed (s : Input) : Prop := s.rotation.length = 257 * 257 ∧ s.shifts.1 < 32 ∧ s.shifts.2 < 32 ∧ s.row.Taken ∧ (∀ x ∈ s.c, |x| ≤ 1) ∧
  (s.c.toList.countP (· ≠ 0) : ℤ) = s.row.tau
/-- No row of the rotation is long. No call tests this. A rounded rotation has rows of length near 2^13, so their sums of sizes lie under 2^18. -/
def Input.Short (s : Input) : Prop := ∀ t < 257, ∑ i ∈ range 257, |s.rotation[257 * t + i]!| ≤ 2 ^ 19

/-! ## Ranges -/

structure Range where
  weights : List ℤ
  (least free : ℤ)
def plain (n : ℕ) : List ℤ := (List.range n).map (4 ^ ·)
/-- The interval [0, top] with a free bit, from its least value on. -/
def withBit (top : ℕ) (least : ℤ) : Range :=
  let n := Nat.find (⟨top, by have := Nat.lt_pow_self (show 1 < 4 by decide) (n := top); omega⟩ : ∃ n, top < 2 * 4 ^ n)
  let w : ℤ := min (4 ^ (n - 1)) ((top - 4 ^ (n - 1) + 1) / 3)
  ⟨plain (n - 1) ++ [w], least, top - 4 ^ (n - 1) + 1 - 3 * w⟩
/-- gap, kgap, low, high, x_1, x'_1, n_a, e_a, n_b, n_0 and slack. -/
def ranges (slack : ℤ) : List Range := [⟨plain 3, 0, 0⟩, withBit 31 0, ⟨plain 7, 0, 0⟩, ⟨plain 4, 0, 0⟩, ⟨plain 8, 0, 0⟩, ⟨plain 8, 0, 0⟩,
  ⟨plain 10 ++ [450475], -1200000, 0⟩, ⟨plain 8, -2 ^ 15, 0⟩, ⟨plain 8, -2 ^ 15, 0⟩, ⟨plain 10, -2 ^ 19, 0⟩, withBit (2 * slack).toNat (-slack)]
/-- The place of the first limb of range r, and the count of listed values. -/
def first (slack : ℤ) (r : ℕ) : ℕ := 472 + (((ranges slack).take r).map (·.weights.length)).sum
def count (slack : ℤ) : ℕ := first slack 11
/-- The limbs from the top, on weights from the top. Each is the least up to 3 that leaves at most three times the weights below, and the lowest is what is left. -/
def down : List ℤ → ℤ → List ℤ
  | w :: x :: rest, v => let d : ℤ := ((List.range 3).countP fun t : ℕ => 3 * (x :: rest).sum + t * w < v : ℕ); d :: down (x :: rest) (v - d * w)
  | _, v => [v]
/-- The limbs of a value, lowest first. It lies in the range if the lowest one lies in [0, 3]. -/
def Range.limbs (r : Range) (value : ℤ) : List ℤ := let v := value - r.least
  (down r.weights.reverse (if 3 * r.weights.sum < v then v - r.free else v)).reverse
def Range.Holds (r : Range) (value : ℤ) : Prop := 0 ≤ (r.limbs value)[0]! ∧ (r.limbs value)[0]! ≤ 3

/-! ## The split, the leaf and the witness -/

/-- Both parts of the rotation. -/
def split (H : Hash) (s : Input) : List ℤ × List ℤ :=
  let coins := stream H "glaze-samples/split" [s.toss, s.context.drop 64]
  let top := (List.range (257 * 257)).map fun x => (s.rotation[x]! + ((coins (x / 2)).val / 16 ^ (x % 2) % 16 : ℕ)) / 16
  (top, (List.range (257 * 257)).map fun x => s.rotation[x]! - 16 * top[x]!)
def bits (j : ℕ) : List F := (List.range 5).map fun i => (j.testBit i).toNat
/-- The 400 values of a leaf. -/
def leafValues (kappa : List ℤ) (x : Leaf) : List F := residues x.a ++ residues kappa ++ bits x.j.1 ++ bits x.j.2 ++ [x.e] ++ List.ofFn x.mu
/-- n integer roots, each of what is left, and the rest. -/
def roots : ℕ → ℤ → List ℤ × ℤ
  | 0, v => ([], v)
  | n + 1, v => let g := v.sqrt; let y := roots n (v - g ^ 2); (g :: y.1, y.2)
/-- <k, M a>. -/
def form (M k a : List ℤ) : ℤ := ∑ t ∈ range 257, k[t]! * ∑ i ∈ range 257, M[257 * t + i]! * a[i]!
/-- The values, with zeros for y and the sign, and the vector x of the test, if all ranges and the link hold. -/
def witness (s : Input) (O : List ℤ × List ℤ) (kappa : List ℤ) (x : Leaf) (r : ℤ) : Option (List F × List ℤ) :=
  let j := (x.j.1 + s.shifts.1) % 32; let shell := if j = 31 then 31 + (x.j.2 + s.shifts.2) % 32 else j
  let ga := roots 2 (4101 ^ 2 - sq x.a); let gk := roots 3 (s.row.b ^ 2 / s.row.tau - (2 * sq kappa - kappa[0]! ^ 2)); let gr := roots 1 (high[shell]! - r)
  let kc := (intProduct (adjoined kappa) s.c).toList; let room := s.row.b ^ 2 - sq kc; let pad := room.sqrt; let rest := room - pad ^ 2
  let f1 := form O.1 (kc ++ [pad]) x.a; let all := 16 * f1 + form O.2 (kc ++ [pad]) x.a
  let na := roundedUp f1 16; let n1 := roundedUp all 20
  let slack := (s.score - x.e - (s.row.C - r * (s.row.m0 * n1 + s.row.m1 * r) : ℤ)).valMinAbs
  let parts := (ranges s.row.slack).zip [ga.2, gk.2, r - low[shell]!, gr.2, rest / 2, pad - rest / 2 - rest % 2, na, f1 - 2 ^ 16 * na, n1 - na, all - 2 ^ 20 * n1, slack]
  let leaf := leafValues kappa x; let g := ga.1 ++ gk.1 ++ gr.1
  if x.j.1 < 32 ∧ x.j.2 < 32 ∧ 0 ≤ r ∧ r < 2 ^ 15 ∧ (∀ v ∈ x.a ++ kappa, -2 ^ 13 ≤ v ∧ v < 2 ^ 13) ∧ (∀ p ∈ parts, p.1.Holds p.2) ∧
    ∀ i, x.mu i + s.lambda i * x.e = s.link i
  then some (leaf ++ .replicate 60 0 ++ residues g ++ [if j = 31 then (1 : F) else 0] ++ [385, 390, 392].map (fun b => leaf[b]! * leaf[b + 1]!) ++
    residues ([r, rest % 2] ++ parts.flatMap fun p => p.1.limbs p.2), x.a ++ kappa ++ g)
  else none

end Refine.GlazeSamples.Score
