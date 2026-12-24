import Refine.GyreHelpedBatch.Proof.Roots
import Refine.GyreHelpedBatch.Proof.Shows
/-! # Views, values and the roots of the circuit -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

theorem views_hold : Views := by
  refine ⟨fun κ w t l o h hl => view_at h l o hl, fun s x h => show_value h, fun a x ha => ⟨?_, ?_⟩⟩
  · refine WP.spec_mono (low_root_spec ha) fun r hr => ?_
    unfold Circuit.sqRoot
    by_cases h : IsSquare x
    · rw [if_pos h] at hr ⊢
      cases r with
      | none => cases hr
      | some s => exact Option.some.inj hr
    · rw [if_neg h] at hr ⊢
      cases r with
      | none => rfl
      | some s => cases hr
  · refine WP.spec_mono (cube_root_spec ha) fun r hr => ?_
    unfold Circuit.cubeRoot
    by_cases h : x ≠ 0 ∧ ∃ y : Fq, y ^ 3 = x
    · rw [if_pos h] at hr
      rw [if_pos ((Gyre.inverse_cube h.1).2.2 h.2)]
      cases r with
      | none => cases hr
      | some s => exact Option.some.inj hr
    · rw [if_neg h] at hr
      cases r with
      | some s => cases hr
      | none =>
        split
        · next e =>
          have : x = 0 := by_contra fun ne => h ⟨ne, _, e⟩
          rw [this, zero_pow (by norm_num)]; rfl
        · rfl
end Refine.GyreHelpedBatch
