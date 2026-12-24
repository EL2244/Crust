import NistP.Scalar.ExactCheck
import NistP.Scalar.CombWf

/-!
# The exact test, from recoded numbers to scalars

This file imports no more than Lean's core library; the theorems are in `ExactSpec`.
-/
namespace NistP.Sched

/-- The number of bits, for numbers below `2 ^ 2047` (soundness does not rest on it: what it gives is tested). -/
def bitLen (a : Nat) : Nat :=
  ([1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun (t : Nat × Nat) j => bif Nat.beq (t.1 >>> j) 0 then t else (t.1 >>> j, t.2 + j)) (a, 0)).2 + min a 1

/-- The interval of recoded scalars, cut in two if that fixes many more high bits. -/
def Recoding.ranges (r : Recoding) (n k₀ : Nat) : List Range :=
  forceNat (r.lo n k₀) fun lo => forceNat (r.hi n k₀) fun hi =>
  forceNat (bitLen (lo ^^^ hi)) fun t =>
  bif Nat.blt (lo ^^^ hi) (2 * n) then [⟨lo, hi, t⟩] else
  forceNat (hi >>> (t - 1) <<< (t - 1)) fun mid =>
  forceNat (bitLen (lo ^^^ (mid - 1))) fun t₁ => forceNat (bitLen (mid ^^^ hi)) fun t₂ =>
  [⟨lo, mid - 1, t₁⟩, ⟨mid, hi, t₂⟩]

/-- Insertion into an increasing list. -/
def insertNew (k : Nat) : List Nat → List Nat
  | [] => [k]
  | a :: l => bif Nat.blt k a then k :: a :: l else bif Nat.beq k a then a :: l else a :: insertNew k l

/-- The scalars from `k₀` on that are recoded to a member of `E`, in increasing order. -/
def Recoding.scalarsOf (r : Recoding) (n k₀ : Nat) (E : List Nat) : List Nat :=
  ((E.flatMap (r.scalars n)).filter (Nat.ble k₀)).foldr insertNew []

/-- The verdict over several ranges; it is `value` if that of some range is. -/
def decideAll (S : Schedule) (n u : Nat) (goal : Goal) (cap : Nat) : List Range → List Nat → Verdict
  | [], acc => .exact acc
  | R :: l, acc =>
    match S.decide n u R goal cap with
    | .exact E => decideAll S n u goal cap l (E ++ acc)
    | .value => .value
    | v =>
      match decideAll S n u goal cap l acc with
      | .value => .value
      | _ => v

/-- The exact test for tables of multiples of `G / D` and the scalars `k₀ ≤ k < n`.  The lists in the
verdict hold scalars.  Under the recodings `triple` and `avoid` some numbers of the interval stand for no
scalar, so the list of `many` can be short or empty; then nothing is decided, and a larger `cap` may serve. -/
def Schedule.exceptions (S : Schedule) (n : Nat) (r : Recoding) (D k₀ : Nat) (cap : Nat := 16) :
    Verdict :=
  bif r.ok n && Nat.ble k₀ 1 &&
      covers (r.lo n k₀) (r.hi n k₀) ((r.ranges n k₀).map fun R => (R.lo, R.hi)) then
    match decideAll S n (D / Nat.gcd D (2 ^ 64)) (r.goal D) cap (r.ranges n k₀) [] with
    | .exact E => .exact (r.scalarsOf n k₀ E)
    | .many E => .many (r.scalarsOf n k₀ E)
    | v => v
  else .value

/-- The answer is `many`, and it names an exceptional scalar. -/
def Verdict.refuses : Verdict → Bool
  | .many (_ :: _) => true
  | _ => false

/-- The side conditions of `FixedSpec` and `VariableSpec`: the schedule is well formed, recoded scalars fit
their digits, `n` does not divide `D`, and the scalar 0 is not listed. -/
def sideExact (S : Schedule) (n : Nat) (r : Recoding) (D : Nat) (K : List Nat) : Bool :=
  S.wf && r.fits n && (D : Int) % n != 0 && K.all (Nat.blt 0)

end NistP.Sched
