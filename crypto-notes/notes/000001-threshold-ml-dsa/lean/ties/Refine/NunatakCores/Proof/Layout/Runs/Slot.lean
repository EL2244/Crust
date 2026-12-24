import Refine.NunatakCores.Proof.Layout.Runs.Given
import Refine.NunatakCores.Proof.Layout.Runs.Ties
import Refine.NunatakCores.Proof.Layout.Runs.Top
import Refine.NunatakCores.Proof.Circuit.Runs
import Refine.SeedEngine.Proof.Plan.Calls
/-! # given and above run the two parts of a slot -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
variable (W : Words64) {p : Profile} {r : Roles} {o : items.Order} {s : ℕ} {c c' : circuit.Builder} (hp : Row p) (hr : IsRoles p r) (ho : Short p o)
include W hp hr ho

theorem given_runs {nonces blocks x} {old : Array Usize 2#usize} {count : Usize} (hold : nats old.val = [tally o 0 true, tally o 1 true])
    (hc : count.val = attempts o) (e : lower p o r s nonces blocks c = ok (x, c')) :
    layout.given c p r (blank p s nonces blocks) old count ⦃ d y => d = c' ∧ y = x ⦄ :=
  given_spec W hp hr ho hold hc e
set_option linter.unusedSectionVars false in
theorem lower_shape {nonces blocks x} (e : lower p o r s nonces blocks c = ok (x, c')) : Shape p o s x ∧ x.nonces = nonces :=
  lower_spec hp hr e
set_option linter.unusedSectionVars false in
theorem above_runs {l x last} {«from» : Slice (alloc.vec.Vec Origin)} {round known : Usize} (hf : lists «from».val = origins o)
    (hl : Shape p o s l) (hround : p.form = .Exact → round.val = sumRound p) (e : upper p o r known.val s l c = ok ((x, last), c')) :
    layout.above c p r «from» l round known ⦃ t d y => t.val = last ∧ d = c' ∧ y = x ⦄ :=
  above_of_ties W hp ho hf hl (fun _ _ _ hm e => ties_runs hp ho hf hl hm (hround (hl.masks.1.1 (by simp [hm]))) e) e

end Refine.NunatakCores.Proof.Lay
