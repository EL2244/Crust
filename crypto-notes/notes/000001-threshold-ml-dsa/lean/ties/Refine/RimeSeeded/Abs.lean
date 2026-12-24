import Refine.RimeSeeded.Statement.Calls
import Refine.Rime.Abs
/-! # How a row with keys from seeds reads as a row of the model -/
noncomputable section
namespace Rime.Tie.Seeded
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed

/-- The mode of the masked tie whose prefix these suites share. Its lemmas on evaluation do not read it. -/
abbrev flagsForm : Form := { mode := .flags }
def suiteName (ρ : Estimates.Row) : params.Suite := if ρ.dist = .uniform then .Seeded65 else .Estimates65
/-- The code's row holds the model's. -/
structure IsRow (r : params.Row) (ρ : Estimates.Row) : Prop where
  (mem : ρ ∈ Estimates.rows) (suite : r.suite = suiteName ρ) (bound : r.bound = false) (wanted : r.wanted = false)
  (level : Is65 r.level) (t : r.t.val = ρ.t) (n : r.n.val = ρ.n)
  (piece : nats r.piece.val = match ρ.dist with | .gauss a b => [a, b] | .uniform => [0, 0])
  (attempts : r.attempts.val = ρ.K) (hidden : r.hidden.val = ρ.hidden) (tilt : r.tilt.val = ρ.tilt) (off : r.off.val = ρ.off)
  (filter : r.filter.val = 2048) (d : r.d.val = ρ.L)
  (places : ∃ x, r.places.val = [x] ∧ x.v.val = ρ.V ∧ x.ln_m.val = ρ.lnMZ ∧ x.nom.val = ρ.nom ∧ x.nb.val = ρ.nb)
  (estimate : ints r.estimate.val = [(ρ.u1 : ℤ), ρ.u2, ρ.outside, ρ.inside, (ρ.own.elim 0 (·.1) : ℕ), (ρ.own.elim 0 (·.2.1) : ℕ),
    (ρ.own.elim 0 (·.2.2) : ℕ)])
  (bases : r.bases.val = [])
variable {r : params.Row} {ρ : Estimates.Row}
theorem IsRow.form (hr : IsRow r ρ) : params.Row.form r = ok .Flags := by
  unfold params.Row.form; rw [hr.suite, suiteName]; split_ifs <;> rfl
theorem IsRow.shaped (hr : IsRow r ρ) : params.Suite.shaped r.suite = ok false := by rw [hr.suite, suiteName]; split_ifs <;> rfl
theorem IsRow.seeded (hr : IsRow r ρ) : params.Suite.seeded r.suite = ok true := by rw [hr.suite, suiteName]; split_ifs <;> rfl
theorem sizes : ∀ ρ ∈ Estimates.rows, 2 ≤ ρ.t ∧ ρ.t < ρ.n ∧ ρ.n ≤ 10 ∧ 6 ≤ ρ.K ∧ ρ.K ≤ 480 ∧ ρ.hidden < 2 ^ 16 ∧ 1 ≤ ρ.L ∧ ρ.L ≤ 60 := by
  decide +kernel
end Rime.Tie.Seeded
