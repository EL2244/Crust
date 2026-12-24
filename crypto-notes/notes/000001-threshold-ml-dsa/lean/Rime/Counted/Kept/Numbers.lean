import Rime.Counted.Kept.Claim
import Rime.Counted.Numbers
/-! # Rime with kept states: the numbers of the chains, and what steps and ends come to

The places from 1 to 219 are those of Rime.Counted.Numbers, so its rows on own steps, room, upkeep and whole queries
stand. The text grows by the chains. Printed is that of Rime.Counted.Claim, under the premise that the adversary pays
each block at each query. Rows evaluates the formulas and adds no premise. Where one permutation serves several
events, k is the sum of their rows less 10 tenths for each event after the first. No row prices a pick among kept
states. -/
open Rime.Counted.Numbers
namespace Rime.Counted.Kept.Numbers
open Rime
variable (ρ : Row)
/-- The numbers of the chain of kind j for problem i. The first list gives for a step its units, units for each bit of m
and lanes; the cap on the carry; and for an end its units for each byte and for each bit of m, keys that grow with the
last part, and the bits that such a key adds. A tier gives its first and last lengths in bytes, and then the numbers
of a tier of Rime.Counted.Numbers. The tests on short strings keep their tiers, up to a bound on the strings that they
pass. An input of ExpandA has 34 bytes, and a written point 832. From 272 to 951 bytes the reduction to SelfTargetMSIS
joins the last part to the kept blocks. -/
def chain (i j : ℕ) : List ℕ × List (List ℕ) :=
  let short (l : ℕ) := (((tiers ρ i 1).2.drop 1).take l).map fun t =>
    t.headD 0 / 8 :: (if ρ.n = 5 then 356 else 144 + 32 * ρ.n) :: t.tail
  match j, i with
  | 0, _ => ([1, 0, 1, 1, 8, 0, 1], [0, 0, 3030, 0, 0, 1, 1344, 0, 1] :: if i < 3 then [] else [[34, 34, 43200, 0, 0, 0, 40320]])
  | _, 0 | _, 1 => ([1, 0, 1, 1, 8], [[0, 0, 2750, 0, 0, 1, 1088, 0, 1]])
  | _, 2 => ([5580, 1, 1, 3272, 16, 14], [0, 0, 17130, 0, 0, 1, 3264, 0, 1] :: short 4)
  | _, 3 => ([14290, 1, 1, 7624, 16, 14], [0, 0, 22130, 0, 0, 1, 3264, 0, 1] :: short 4 ++ [[832, 832, 42810, 8716, 2, 0, 3264]])
  | _, _ => ([31300, 28, 2, 7880, 24, 55], [0, 0, 71560, 0, 0, 2, 7616, 0, 2] :: short 3 ++ [[832, 832, 31800, 8716, 2, 0, 1088], [272, 951, 10880]])
/-- The entry for problem i at place n. The places from 220 on are set here, and nothing reads those from 360 on. -/
def table (i n : ℕ) : ℕ := if n < 220 then Counted.Numbers.table ρ i n + (if n = 0 then 2 ^ 17 else 0) else
  let s := chain ρ i ((n - 220) / 70); let m := (n - 220) % 70
  if m < 8 then s.1.getD m 0 else (s.2.getD ((m - 8) / 9) []).getD ((m - 8) % 9) 0
/-- With 148,000 units for a permutation, a step of kind j after m blocks costs the adversary and the reduction together
at most k tenths of what it costs the adversary. -/
def Step (i j k : ℕ) : Prop := ∀ m < 2 ^ 21, 20 * takes j (table ρ i) 148000 m ≤ (k - 10) * 148000
/-- The same for an end, with addresses of 100 bits, at each last part and each part read. -/
def End (i j k : ℕ) : Prop := ∀ m < 2 ^ 21, ∀ r < block j, ∀ p, 20 * ends j (table ρ i) 100 148000 m r p ≤ (k - 10) * 148000 * max 1 p
/-- The rows of Rime.Counted.Numbers; bits of text; steps and ends of both functions; and, after t and n, the ends of
SHAKE256 for F, MLWE and SelfTargetMSIS. -/
def Rows : Prop := Counted.Numbers.Rows ∧ (∀ ρ ∈ rows, (∀ i < 5, 5 * table ρ i 0 < 2 ^ 31 ∧ Step ρ i 0 31 ∧ End ρ i 0 51) ∧
    (∀ i < 3, Step ρ i 1 31) ∧ Step ρ 3 1 33 ∧ Step ρ 4 1 55 ∧ End ρ 0 1 31 ∧ End ρ 1 1 31) ∧
  ∀ ρ ∈ rows, ∀ r ∈ [(2, 2, 90, 181, 208), (2, 3, 91, 185, 212), (2, 4, 93, 208, 237), (2, 5, 115, 232, 260), (3, 3, 91, 226, 253),
      (3, 4, 93, 250, 278), (3, 5, 115, 274, 302), (4, 4, 93, 292, 320), (4, 5, 115, 315, 344), (5, 5, 115, 357, 385)],
    ρ.t = r.1 ∧ ρ.n = r.2.1 → End ρ 2 1 r.2.2.1 ∧ End ρ 3 1 r.2.2.2.1 ∧ End ρ 4 1 r.2.2.2.2
/-- Unforgeability with kept states, the win with a count of queries, and the rows. -/
def Claims : Prop := (Unforgeable table ∧ Printed Counted.Numbers.table) ∧ Rows
end Rime.Counted.Kept.Numbers
