import Rime.Mldsa87.Masked.Statement.Number
import Rime.Mldsa87.Stamped.Statement.Small
/-! # Rime at ML-DSA-87: room under the premises of the quantum numbers

The numbers of the masked and of the stamped form bound advantages by fixed figures. Searched compares the least
figures that a plain search can meet with the price of such searches, by the rule on searches, at one call for a trial.
No claim plays these searches. Wider gives other widths for the columns of the stamped form. No claim prices a lattice
problem, and code/calc/terms/premise_prices.py estimates the prices at both sets of widths. -/
noncomputable section
namespace Rime.Mldsa87.Priced
open Common Rime.Lemmas.OneRound
/-- Within the caps of either form, and with up to 2^146 further calls of a solver, a search for one of two secrets of
32 bytes stays under 2^-102 and a search among the challenges under 2^-104. At the caps the first passes 2^-103 and the
second passes 2^-106. -/
def Searched : Prop :=
  (∀ q d h N n, MaskedForm.Bound.Within q d h N ∨ Bound.Inside q d h N → n ≤ 2 ^ 146 →
    (Gains.quantum q d h).search 1 n (2 / 2 ^ 256) ≤ 1 / 2 ^ 102 ∧
    (Gains.quantum q d h).search 1 n ((1 + 1 / 2 ^ 74) / (Nat.choose 256 60 * 2 ^ 60)) ≤ 1 / 2 ^ 104) ∧
  1 / 2 ^ 103 < (Gains.quantum (2 ^ 120) (2 ^ 30) (2 ^ 90)).search 1 0 (2 / 2 ^ 256) ∧
  1 / 2 ^ 106 < (Gains.quantum (2 ^ 120) (2 ^ 30) (2 ^ 90)).search 1 0 (1 / (Nat.choose 256 60 * 2 ^ 60))
/-- The sheet with four times the variances of the second summand, and nine tenths of those of the instance for the
first summand. -/
def wider (e : Num.Sheet) : Num.Sheet := { e with P := (4 * e.P.1, 4 * e.P.2), Z := (9 * e.Z.1 / 10, 9 * e.Z.2 / 10) }
/-- Each row of the stamped form has these widths among those that its number allows. -/
def Wider : Prop := ∀ e, Num.Listed e → ∃ w : Tok.Widths e.row, w.one = (wider e).one ∧ w.two = (wider e).two
end Rime.Mldsa87.Priced
