import Rime.Estimates.Model.Rows
import Rime.Estimates.Proof.Box.Numbers
import Rime.Proof.Figures.Spec
/-! # Suites 7 and 11: the figures of the box of attempts, as formulas -/
open Common
noncomputable section
namespace Rime.Estimates.Figs
open Rime.Constants
/-- The figures of a row at the order a: those of the masked form, with one more vector of the sampler for each bare
estimate and with the factor of the grid. -/
def figFlags (ρ : Row) (a : ℝ) : Rest.Core.Figures :=
  ⟨Good, EvenTable, a, ec, deltaA, deltaE, p0, cell, vector, (1 + ρ.family.length) * vector, fF (ofRow ρ) a,
    (ofRow ρ).M * gb (ofRow ρ) a, Piece.factor ρ.dist ρ.family⟩
/-- The figures hold at each row and each order from 2 on. -/
def HoldsFlags : Prop := ∀ ρ ∈ rows, ∀ a, 2 ≤ a → (figFlags ρ a).HoldsFlags ρ (ec - 1) (fR (ofRow ρ) a (ofRow ρ).bmax)
/-- A vector that is not zero passes the key check at each row, some matrix is good, some table is even, and some
challenge can be picked. -/
def Met : Prop := (∃ N : Pair, N ≠ 0 ∧ ∀ ρ ∈ rows, keyCheck ρ.nb ρ.nom ρ.tilt ρ.off N) ∧ (∃ A, Good A) ∧ (∃ g, EvenTable g) ∧ ∃ c, Picked c
/-- A control: with no key check, some vector breaks the bound on the squared shift at each row and each challenge that
can be picked. -/
def Needed : Prop := ∃ N : Pair, ∀ ρ ∈ rows, ∀ c, Picked c → (ofRow ρ).XE * ρ.nom < energy c N
end Rime.Estimates.Figs
