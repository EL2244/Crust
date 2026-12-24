import NistP.Scalar.TableThm
import NistP.Spec.Curve

/-!
# Plans for the tables of odd multiples

Each plan is checked below against a lower bound on the order of the point.  Sums and differences `C ± J`
("conjugates") share their denominator, which is what makes the plans with few centres `C` cheap; see
Longa and Gebotys, "Novel precomputation schemes for elliptic curve cryptosystems" (ACNS 2009, ePrint
2008/526), and Meloni's co-Z addition (WAIFI 2007) for the chain.

A plan "for merged digits" makes the odd multiples of `P` and of `32 P` (see `Merge`).  Some plans list
both `C + J` and `C - J` where a table needs one of them; both have the same condition, and a method may form
the other or leave it out.

What the plans were made for (a guide, not a theorem): `thirtyTwo48` (words on both curves, two IFMA lanes on P-384),
`thirtyTwo36` (64-bit words on P-521), `mergedPow` (four IFMA lanes on P-521, eight on both curves), `mergedPow24` (four lanes
without IFMA on P-521), `merged24` (two IFMA lanes on P-521), `eight4` (eight lanes without IFMA on both curves, four IFMA lanes
on P-384), `pairEight 48` (four lanes without IFMA on P-384).  For eight multiplications at once: `sixteen24` (four or eight
lanes on P-384, eight without IFMA on P-521), `thirtyTwo48` (four lanes without IFMA on P-521), `merged24next` (four or eight
IFMA lanes on P-521).  The
others are for comparison.
-/
namespace NistP
namespace Plans

open TStep

/-- The chain: `2 P` is added again and again. -/
def chain (m : ℕ) : TablePlan :=
  ⟨[1], dbl 1 :: (List.range (m - 1)).map fun (i : ℕ) => add (2 * i + 1) 2, oddMultiples 1 m⟩

/-- Eight entries: `3 = 2 + 1`, then 6, 12; `6 ± 1`, `12 ± 1`, `12 ± 3`. -/
def eight6 : TablePlan :=
  ⟨[1], [dbl 1, add 2 1, dbl 3, dbl 6] ++ conj 6 1 ++ conjs 12 [1, 3], oddMultiples 1 8⟩

/-- Eight entries from 1, 3, 4, 12, which are read off the states of a chain of consecutive doublings (`run_six_eight`
has the conditions on the points; the formulas are with the doubling in the slope plane): `4 + 1`,
`4 + 3`, `12 ± 1`, `12 ± 3`. -/
def eight4 : TablePlan :=
  ⟨[1, 3, 4, 12], [add 4 1, add 4 3] ++ conjs 12 [1, 3], oddMultiples 1 8⟩

/-- Eight entries: 5 and 3 from 4, then `10 ± 1`, `10 ± 3`, `10 + 5`. -/
def eight10 : TablePlan :=
  ⟨[1], dbls 1 2 ++ conj 4 1 ++ [dbl 5] ++ conjs 10 [1, 3] ++ [add 10 5], oddMultiples 1 8⟩

/-- Sixteen entries: `3 = 2 + 1`, 8; `8 ± 1`, `8 ± 3`; `22 = 2 * 11`; `22 ± 1, 3, 5, 7, 9`. -/
def sixteen22 : TablePlan :=
  ⟨[1], dbls 1 3 ++ [add 2 1] ++ conjs 8 [1, 3] ++ [dbl 11] ++ conjs 22 [1, 3, 5, 7, 9],
    oddMultiples 1 16⟩

/-- Sixteen entries: `3 = 2 + 1`, 6, 12, 24; `6 ± 1`, `12 ± 1, 3`, `24 ± 1, 3, 5, 7`. -/
def sixteen24 : TablePlan :=
  ⟨[1], [dbl 1, add 2 1] ++ dbls 3 3 ++ conj 6 1 ++ conjs 12 [1, 3] ++ conjs 24 [1, 3, 5, 7],
    oddMultiples 1 16⟩

/-- The same and `32 = 31 + 1`, the base of a second table. -/
def sixteen24next : TablePlan :=
  ⟨[1], sixteen24.steps ++ [add 31 1], oddMultiples 1 16 ++ [32]⟩

/-- Sixteen entries from powers of two: `4 ± 1`, `8 ± 1`; `16 ± j`, `32 ± j` for `j = 1, 3, 5, 7`
(`8 + 1` and `32 + j` are not needed but may be formed in idle lanes). -/
def sixteenPow : TablePlan :=
  ⟨[1], dbls 1 5 ++ conj 4 1 ++ conj 8 1 ++ conjs 16 [1, 3, 5, 7] ++ conjs 32 [1, 3, 5, 7],
    oddMultiples 1 16⟩

/-- For paired windows: ten doublings, and `sixteenPow` for `P` and for `32 P`; `1024 P` is kept too. -/
def mergedPow : TablePlan :=
  ⟨[1], dbls 1 10 ++ sixteenPow.steps.drop 5 ++ (sixteenPow.scale 32).steps.drop 5,
    oddMultiples 1 16 ++ oddMultiples 32 16 ++ [1024]⟩

/-- For paired windows with nine doublings: as `mergedPow`, but for `32 P` the centre `24 = 16 + 8` takes the
place of 32. -/
def mergedPow24 : TablePlan :=
  ⟨[1], dbls 1 9 ++ sixteenPow.steps.drop 5 ++ conj 128 32 ++ conj 256 32 ++ [add 512 256] ++
    conjs 512 [32, 96, 160, 224] ++ conjs 768 [32, 96, 160, 224],
    oddMultiples 1 16 ++ oddMultiples 32 16⟩

/-- For paired windows: 1, 2, 32, 64 by doublings, then `sixteen24` for `P` and for `32 P`. -/
def merged24 : TablePlan :=
  ⟨[1], dbls 1 6 ++ sixteen24.steps.drop 1 ++ (sixteen24.scale 32).steps.drop 1,
    oddMultiples 1 16 ++ oddMultiples 32 16⟩

/-- For paired windows: `sixteen24` for `P`, `32 = 31 + 1`, and `sixteen24` for `32 P`. -/
def merged24next : TablePlan :=
  ⟨[1], sixteen24next.steps ++ (sixteen24.scale 32).steps, oddMultiples 1 16 ++ oddMultiples 32 16⟩

/-- For paired windows: `sixteen22` for `P` and for `32 P`. -/
def merged22 : TablePlan :=
  ⟨[1], dbls 1 5 ++ sixteen22.steps.drop 3 ++ (sixteen22.scale 32).steps,
    oddMultiples 1 16 ++ oddMultiples 32 16⟩

/-- Thirty-two entries: 3, 6, 12, 24, 48; `6 ± 1`; `48 ± 12`; `24, 48 ± 1, 3, 5, 7` and
`12, 36, 60 ± 1, 3`. -/
def thirtyTwo36 : TablePlan :=
  ⟨[1], [dbl 1, add 2 1] ++ dbls 3 4 ++ conj 6 1 ++ conj 48 12 ++ conjs 24 [1, 3, 5, 7] ++
    conjs 48 [1, 3, 5, 7] ++ conjs 12 [1, 3] ++ conjs 36 [1, 3] ++ conjs 60 [1, 3],
    oddMultiples 1 32⟩

/-- Thirty-two entries: 3, 6, 12, 24, 48; `6 ± 1`, `12 ± 1, 3`; `24 ± 1 .. 7`, `48 ± 1 .. 15`. -/
def thirtyTwo48 : TablePlan :=
  ⟨[1], [dbl 1, add 2 1] ++ dbls 3 4 ++ conj 6 1 ++ conjs 12 [1, 3] ++ conjs 24 [1, 3, 5, 7] ++
    conjs 48 [1, 3, 5, 7, 9, 11, 13, 15], oddMultiples 1 32⟩

/-- Thirty-two entries: `4 ± 1`; `10 ± 1, 3`; `26 ± 1 .. 11`; `52 ± 1 .. 13` without 65. -/
def thirtyTwo52 : TablePlan :=
  ⟨[1], dbls 1 2 ++ conj 4 1 ++ [dbl 5] ++ conjs 10 [1, 3] ++ dbls 13 2 ++
    conjs 26 [1, 3, 5, 7, 9, 11] ++ conjs 52 [1, 3, 5, 7, 9, 11] ++ [sub 52 13],
    oddMultiples 1 32⟩

/-- Two points `A = P` and `B = 2 ^ L P`, with `3 A` and `3 B` read off the states of a chain of consecutive doublings:
the eight entries `±A, ±3 A` plus `B` or `3 B`. -/
def pairEight (L : ℕ) : TablePlan :=
  ⟨[1, 3, 2 ^ L, 3 * 2 ^ L], conjs (2 ^ L) [1, 3] ++ conjs (3 * 2 ^ L) [1, 3],
    [2 ^ L + 1, 2 ^ L - 1, 2 ^ L + 3, 2 ^ L - 3, 3 * 2 ^ L + 1, 3 * 2 ^ L - 1, 3 * 2 ^ L + 3,
      3 * 2 ^ L - 3]⟩

theorem chain8_ok : (chain 8).check 16 = true := by decide +kernel
theorem chain16_ok : (chain 16).check 32 = true := by decide +kernel
theorem chain32_ok : (chain 32).check 64 = true := by decide +kernel
theorem chain64_ok : (chain 64).check 128 = true := by decide +kernel
theorem eight6_ok : eight6.check 16 = true := by decide +kernel
theorem eight4_ok : eight4.check 16 = true := by decide +kernel
theorem eight10_ok : eight10.check 16 = true := by decide +kernel
theorem sixteen22_ok : sixteen22.check 32 = true := by decide +kernel
theorem sixteen24_ok : sixteen24.check 32 = true := by decide +kernel
theorem sixteen24next_ok : sixteen24next.check 33 = true := by decide +kernel
theorem sixteenPow_ok : sixteenPow.check 40 = true := by decide +kernel
theorem mergedPow_ok : mergedPow.check 1249 = true := by decide +kernel
theorem mergedPow24_ok : mergedPow24.check 993 = true := by decide +kernel
theorem merged24_ok : merged24.check 993 = true := by decide +kernel
theorem merged24next_ok : merged24next.check 993 = true := by decide +kernel
theorem merged22_ok : merged22.check 993 = true := by decide +kernel
theorem thirtyTwo36_ok : thirtyTwo36.check 64 = true := by decide +kernel
theorem thirtyTwo48_ok : thirtyTwo48.check 64 = true := by decide +kernel
theorem thirtyTwo52_ok : thirtyTwo52.check 66 = true := by decide +kernel
theorem pairEight48_ok : (pairEight 48).check (2 ^ 50) = true := by decide +kernel

/-- The plans above, for the statement below. -/
def all : List TablePlan :=
  [chain 8, chain 16, chain 32, chain 64, eight6, eight4, eight10, sixteen22, sixteen24,
    sixteen24next, sixteenPow, mergedPow, mergedPow24, merged24, merged24next, merged22, thirtyTwo36,
    thirtyTwo48, thirtyTwo52, pairEight 48]

theorem all_ok : all.all (fun t => t.check (2 ^ 50)) = true := by decide +kernel

/-- STATUS: On a curve of prime order (P-384, P-521), for any finite point, no step of any of the listed
plans for tables of multiples is exceptional.  (How the given multiples of `eight4` and `pairEight` are made is
not part of these plans.) -/
theorem all_steps_ok (C : Curve) {P : C.Point} (hP : P ≠ 0) :
    ∀ t ∈ all, ∀ s ∈ t.steps, s.Ok P := by
  intro t ht
  refine TablePlan.steps_ok (List.all_eq_true.1 all_ok t ht) (C.addOrderOf_eq hP) ?_
  exact le_trans (Nat.pow_le_pow_right (by omega) (by have := C.bits_large; omega)) C.n_lower.le

/-- STATUS: On a curve of prime order (P-384, P-521), for any finite point, no step of any of the listed
plans is exceptional whichever signs its operands are held with; each plan starts from its given
multiples. -/
theorem all_steps_okSigned (C : Curve) {P : C.Point} (hP : P ≠ 0) :
    ∀ t ∈ all, ∀ s ∈ t.steps, s.OkSigned P :=
  fun t ht s hs => (all_steps_ok C hP t ht s hs).signed

/-! Wrong plans are refused: a sum of equal points, of opposite points, an operand that has not been
made, a missing entry, and a bound that is too small. -/

example : TablePlan.check ⟨[1], [dbl 1, add 2 1, sub 3 1, add 2 2], [1, 3]⟩ 100 = false := by decide
example : TablePlan.check ⟨[1, -1], [add 1 (-1)], []⟩ 100 = false := by decide
example : TablePlan.check ⟨[1], [dbl 1, add 4 1], [1, 5]⟩ 100 = false := by decide
example : TablePlan.check ⟨[1], [dbl 1, add 2 1], oddMultiples 1 3⟩ 100 = false := by decide
example : sixteen24.check 31 = false := by decide +kernel

end Plans
end NistP
