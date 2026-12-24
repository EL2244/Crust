import Gyre.Async.Statement.Plan.Numbering
/-! # The ML-DSA-65 counts of bytes A9

This module fills the plan of `Gyre.Async.Statement.Plan.Numbering` with the counts of bytes A9 for ML-DSA-65. Its count
and lengths of a signing attempt, 115,311 values, are placeholders. The game does not read them:
`Game.Setup.counts` puts those of bytes A8 in their place, with 137,077 values an attempt. -/

namespace Gyre.Async.Plan

variable {P A : Type}

/-- The number of values in each of the 11 steps of one placeholder attempt. Step 4 is an opening, and all
other steps are multiplications. Step 5 has six groups of 1,536 values. -/
def attemptList : List ℕ := [88389, 5660, 2830, 1536, 6 * 1536, 1536, 1536, 1536, 1536, 1536, 1536]

/-- The counts of bytes A9 for ML-DSA-65, with `B` attempts as in rule X3. Step s of the specification is the step with
index s − 1 here.
- `e` is 12 if the committee of the session has t + a ≤ 38, and 16 otherwise.
- One placeholder attempt owns 88,389 bits, 2,830 slots, 5,660 values, and groups 0 to 11 of 1,536 values. These counts sum to
`perAttempt`.
- The plan has 5,640 trit slots, 12 values ω, openings of 3,584 bits and 8 spares.
- Chunks 0 and 1 have 5 · 256 values each: chunk 0 is s1, and chunk 1 is five ring elements of s2. Chunk 2 has 256 +
12 values: the sixth ring element of s2, together with the 12 values ω.
- A signing session has 11 steps, with the lengths of `attemptList` times τ. Every signing step except step 4 (index
3) is a multiplication.
- A resharing session has one step of n' · 3,584 + 8 values.
- A key generation session has two steps. Step 1 has 5,640 + (n' · 3 · 3,584 + 8) values, and step 2 has 5,640 values. -/
def mldsa (B : ℕ) : Sizes P A where
  e s := if s.t + s.a ≤ 38 then 12 else 16
  B := B
  perAttempt := 88389 + 2830 + 5660 + 12 * 1536
  slots := 5640
  omegas := 12
  clen k := if k < 2 then 5 * 256 else 256 + 12
  obits := 3584
  spares := 8
  nsteps s := match s.hd.kind with
    | .sign => 11
    | .reshare => 1
    | .keygen => 2
  isMul s k := decide (s.hd.kind = .sign → k ≠ 3)
  len s τ k := match s.hd.kind with
    | .sign => τ * attemptList.getD k 0
    | .reshare => s.n' * 3584 + 8
    | .keygen => if k = 0 then 5640 + (s.n' * 3 * 3584 + 8) else 5640

theorem head_eq (B : ℕ) (s : Sid P A) :
    (s.hd.kind = .keygen → (mldsa B).h0 s = 11292 ∧ (mldsa B).width s = 2828) ∧
      (s.hd.kind = .reshare → (mldsa B).h0 s = 0 ∧ (mldsa B).width s = 1280) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    simp [Sizes.h0, Sizes.width, Sid.chunks', h, mldsa, before, List.range_succ]

end Gyre.Async.Plan
