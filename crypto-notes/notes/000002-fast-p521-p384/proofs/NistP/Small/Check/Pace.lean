import NistP.Small.Check.Tape
/-! # The values of PACE at which a run is started -/
namespace NistP.Small

/-- Signing (2), END 1 alone (99) and the runs for digests (from 100) may find PAIRED (16) and WIDE_PAIR (128). -/
def pacesOf (i : Nat) : List Nat := if i = 2 ∨ 99 ≤ i then List.range 32 ++ List.range' 128 32 else List.range 16

/-- PACE / 16 in run i.  Where routines run over a field that divides, calls on secrets add NO_LOOPS and NO_INVERT, and verification by both routines NO_LOOPS, each with RUNS or without; other verification by routines may have RUNS alone. -/
def Dump.highs (D : Dump) (i : Nat) : List Nat :=
  let (b, t) := (D.has 2 && D.divides, D.has 3 && D.divides)
  if b ∧ i = 2 then [6, 22, 14, 30] else if b ∧ i = 0 ∨ t ∧ i = 1 then [6, 22] else if D.sums ∧ t ∧ i = 15 then [2, 18] else 0 :: (if i = 2 ∨ 99 ≤ i then [1, 8, 9] else []) ++
    (if t ∧ (i = 16 ∨ i = 99) ∨ b ∧ 99 ≤ i then [6, 22] else []) ++ (if b ∧ 99 ≤ i then [14, 30] else []) ++ if D.sums ∧ t then (if i ∈ [3, 8, 16, 18] ∨ 100 ≤ i then [2, 18] else []) else
    if (D.has 3 ∨ D.has 6) ∧ (i ∈ [3, 7, 8, 11, 15, 16, 18] ∨ 100 ≤ i) then [16] else []

theorem Dump.highs_plain {D : Dump} (h : D.choice = 0) (i v : Nat) : v ∈ pacesOf i ↔ v / 16 ∈ D.highs i := by
  unfold pacesOf highs sums has; split <;> simp [h, *, List.mem_range'_1] <;> omega

end NistP.Small
