import Rime.Mldsa87.Proof.Commitments.RowSpec
import Rime.Mldsa87.Proof.Figures.Spec
/-! # The stamped form: the nine rows, and their figures as numbers

The rows of suite 10, with nu = 5, wb = 8 and eb = 12 as in the specification, and with a cap of 2^16 bytes on
messages, which the specification does not have. Rime.Mldsa87.Proof.Figures.AnyLength gives the same rows at each cap.
All rows have narrow Gaussian pieces and K ≤ m. The numbers hold for at most 2^64 sessions and 2^68 commitments under
a key. The widths in a sheet are witnesses that the conditions of the step to the gadget can be met. No claim here
prices a lattice problem. -/
open Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Num
open Rime.Lemmas.OneRound.Lat (lamPlus)
/-- A row in the order of the specification's table. There are eight columns for each base, and they take the bases in
turn. -/
def line (t n vp1 vp2 K V hidden L nom lam XE nb filt Vf1 Vf2 Vc1 Vc2 : ℕ) (bases : List ℕ) : Row :=
  ⟨t, n, .gauss vp1 vp2, K, V, hidden, L, nom, XE, nb, Vf1, Vf2, Vc1, Vc2, lam, filt, (List.replicate 8 bases).flatten, 5, 8, 12, 2 ^ 16⟩
/-- A row with two orders of ideal rejection. loss holds 100 times a bound on the loss at both orders, for each number of
corrupt parties from 0 on. draws is 10^5 times a bound on the loss of the sampler, and flip is 1,000 times a bound on
1 / (1 - rate). P, N and Z hold 1,000 times the variances of Block, in both parts. -/
structure Sheet where (row : Row) (low high : ℕ) (loss : List (ℕ × ℕ)) (draws flip : ℕ) (P N Z : ℕ × ℕ)
/-- The nine rows: 2 of 2 to 2 of 5, 3 of 3 to 3 of 5, 4 of 4 and 4 of 5. -/
def table : List Sheet := [
  ⟨line 2 2 261 112 8 93600000 19070 1570000000 1820000 83600 1583000 4 2800 2660000000 49500000 55500 1020 [7, 7, 9],
    52, 141, [(1936, 11315), (1258, 7352)], 680, 4338, (2500000, 31360), (31688382, 589689), (19827340, 365327)⟩,
  ⟨line 2 3 261 112 9 93200000 19180 7114000000 9097000 87500 1641000 6 2800 2750000000 51400000 56000 1040 [7, 7, 9],
    39, 102, [(1882, 10608), (1882, 10608)], 714, 3879, (2401000, 31360), (31295656, 584944), (19754791, 366189)⟩,
  ⟨line 2 4 277 112 9 102000000 18960 8019000000 10950000 87300 1655000 6 2800 2510000000 43400000 51000 871 [7, 7, 9],
    15, 35, [(1712, 8617), (1712, 8617)], 714, 3782, (2116000, 27040), (28629700, 495031), (18051313, 307963)⟩,
  ⟨line 2 5 295 112 10 101000000 19180 8702000000 12840000 91100 1656000 6 2800 2620000000 47000000 52200 923 [7, 7, 9],
    18, 42, [(1857, 9170), (1857, 9170)], 748, 3500, (2116000, 28090), (28633963, 513662), (18214247, 322295)⟩,
  ⟨line 3 3 261 112 13 73800000 18870 1389000000 1820000 46600 1583000 4 2800 1600000000 23500000 59700 882 [5, 5, 5, 5],
    27, 67, [(1790, 9658), (1601, 8638), (1074, 5795)], 986, 3925, (1936000, 33640), (34156004, 501666), (21460178, 311196)⟩,
  ⟨line 3 4 311 112 17 77300000 19190 7094000000 11050000 51600 1645000 6 2800 1630000000 24300000 57500 863 [5, 5, 5, 5],
    16, 38, [(1756, 9006), (1756, 9006), (1675, 8594)], 1122, 3320, (1764000, 31360), (31410388, 468265), (20085063, 295526)⟩,
  ⟨line 3 5 295 112 22 79700000 19530 77440000000 139400000 57700 1666000 8 2800 1680000000 26100000 55900 876 [5, 5, 5, 5],
    14, 34, [(1662, 8865), (1689, 9012), (1689, 9012)], 1292, 2907, (1600000, 30250), (28938807, 449584), (18873939, 289486)⟩,
  ⟨line 4 4 261 112 25 60100000 20120 1253000000 1820000 49100 1583000 4 2800 1350000000 22700000 56400 953 [3, 3, 3, 5, 5],
    17, 39, [(1759, 8491), (1828, 8825), (1687, 8146), (1169, 5641)], 1530, 3597, (1681000, 31360), (27324930, 459463), (18220294, 302556)⟩,
  ⟨line 4 5 295 112 33 73400000 19780 7526000000 12840000 28500 1662000 6 2800 924000000 11700000 62400 787 [3, 3, 3, 3, 3, 3],
    13, 30, [(1607, 7876), (1799, 8816), (1799, 8816), (1790, 8774)], 1938, 3031, (1936000, 26010), (32167006, 407309), (20992703, 261244)⟩]
variable (e : Sheet)
def Sheet.one : Tok.Block := ⟨e.row.vc1 - e.P.1 / 1000, e.P.1 / 1000, e.N.1 / 1000, e.Z.1 / 1000⟩
def Sheet.two : Tok.Block := ⟨e.row.vc2 - e.P.2 / 1000, e.P.2 / 1000, e.N.2 / 1000, e.Z.2 / 1000⟩
/-- The row passes Fine, its losses lie under the numbers, and its widths fit. -/
def Sheet.Holds : Prop := let ρ := e.row
  ρ.Fine ∧ ρ.K ≤ ρ.m ∧ 2 ≤ e.low ∧ 2 ≤ e.high ∧ e.loss.length = ρ.t ∧
  (∀ l Qs, Qs ≤ 2 ^ 64 → ∀ y ∈ e.loss[l]?, ρ.loss l Qs e.low ≤ y.1 / 100 ∧ ρ.loss l Qs e.high ≤ y.2 / 100) ∧
  (∀ Qt ≤ 2 ^ 68, ρ.lossS Qt ≤ e.draws / 10 ^ 5) ∧ 1 / (1 - ρ.rate) ≤ e.flip / 1000 ∧
  e.one.Fits ρ.vc1 ρ.vx1 (lamPlus ρ) ∧ e.two.Fits ρ.vc2 ρ.vx2 (lamPlus ρ)
/-- Each sheet holds. -/
def Numbers : Prop := ∀ e ∈ table, e.Holds
end Rime.Mldsa87.Num
