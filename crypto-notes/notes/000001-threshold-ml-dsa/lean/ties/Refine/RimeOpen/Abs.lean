import Refine.RimeOpen.Statement.Keys
import Refine.Rime.Abs
/-! # How a row of the open form reads as a line of the model -/
noncomputable section
namespace Rime.Tie.OpenTie
open Classical Aeneas Aeneas.Std Result Rust rime
open Common hiding fixed
open Rime.Tie (IsVq IsWrap IsPair setOf IsSet IsParty AreParties AreSets IsFrame)

/-- Some mode of the masked tie, whose lemmas on evaluation do not read it. -/
abbrev plainForm : Form := { mode := .plain }
/-- A place of the code holds a place of the model. -/
def HoldsPlace (x : params.Place) (P : Place) : Prop :=
  x.v.val = P.V ∧ x.ln_m.val = P.lnMZ ∧ x.nom.val = P.nom ∧ x.nb.val = P.nb ∧ x.ceiling.val = P.Qb ∧ x.forcing.val = P.Phi
/-- The code's row holds the model's line of the open form. -/
structure IsLine (r : params.Row) (ℓ : Line) : Prop where
  (mem : ℓ ∈ lines) (suite : r.suite = .Open65) (bound : r.bound = false) (wanted : r.wanted = false)
  (level : Is65 r.level) (t : r.t.val = ℓ.t) (n : r.n.val = ℓ.n)
  (piece : nats r.piece.val = match ℓ.dist with | .gauss a b => [a, b] | .uniform => [0, 0])
  (attempts : r.attempts.val = ℓ.K) (hidden : r.hidden.val = ℓ.hidden) (tilt : r.tilt.val = ℓ.tilt) (off : r.off.val = ℓ.off)
  (places : List.Forall₂ HoldsPlace r.places.val ℓ.places)
  (bases : r.bases.val = []) (filter : r.filter.val = 2048) (d : r.d.val = 1)
  (estimate : ints r.estimate.val = [0, 0, 0, 0, 0, 0, 0])
theorem IsLine.form {r : params.Row} {ℓ : Line} (hr : IsLine r ℓ) : params.Row.form r = ok .Open := by
  unfold params.Row.form; rw [hr.suite]; rfl
theorem IsLine.shaped {r : params.Row} {ℓ : Line} (hr : IsLine r ℓ) : params.Suite.shaped r.suite = ok false := by rw [hr.suite]; rfl
end Rime.Tie.OpenTie
