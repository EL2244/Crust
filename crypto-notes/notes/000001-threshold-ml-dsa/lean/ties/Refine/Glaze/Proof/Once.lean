import Refine.Glaze.Proof.Top
import Refine.Glaze.Proof.History.Order
/-! # Single use -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem After.reached [Ext] {g K h s} (a : After g K h s) : Reached g K s := by
  induction a with
  | new e => exact .new e
  | step _ ok e ih => exact .step ih ok e
theorem After.moves [Ext] {g K O ρ h s} (S : Premises g K O ρ) (a : After g K h s) :
    History.Moves O (setting g) (keyOf K) ρ h (signerOf s) := by
  induction a with
  | new e =>
    have := (refines g K O ρ S).1
    rw [e, spec_ok] at this
    exact this ▸ .new
  | step a ok e ih => exact .step ih (a.reached.stands S).good (History.turn (a.reached.took S ok e))

theorem once : Once := fun _ _ _ _ S _ _ a => (a.moves S).once

end Refine.Glaze
