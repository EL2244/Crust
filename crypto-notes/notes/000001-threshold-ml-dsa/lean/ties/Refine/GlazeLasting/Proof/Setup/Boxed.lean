import Refine.GlazeLasting.Proof.Setup.Box
import Refine.GlazeLasting.Proof.Setup.Layout
/-! # The box of a set-up -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Refine.MoulinUnaided
open Refine.MoulinUnaided.Wire (Seat calls holds_spec')
open Refine.MoulinUnaided.Met (Claims)
open Boxes
variable [X : Ext]

theorem layout_is {s a L} (hs : ShapeIs s a) (e : s.layout = ok L) : Prog.LayoutIs L a.ciphertexts a.pairs a.shown ∧ L.tosses.val = 3 ∧ L.attempts.val = 8 := by
  have := layout_spec hs
  rwa [e, spec_ok] at this
omit X in
theorem fits_of {a : Ask} (h : a.Fits) : Boxes.Fits a := by
  have := (groups_le h).2
  exact ⟨by unfold Ask.ciphertexts; omega, by rw [pairs_length]; omega⟩
theorem boxed : Boxed := fun wide s a L hs e G D j σ S => by
  have hL := (layout_is hs e).1; have fits := fits_of hs.2.2.2
  have C : Claims := ⟨Engine.runs, Engine.fields_spec, Engine.decodes, Engine.pads, Engine.strings⟩
  refine ⟨latticeBox fits S hL C wide, rfl, rfl, fun c' ex sv s h => ?_, fun p seen w => weighs_as fits S w⟩
  have one := ((C.strings calls rfl).2 c' ex).1 G _ _ (in_place fits S hL wide h _) (congrArg (Engine.strOf calls) (congrArg Seat.crs h.2))
  obtain ⟨y, y1, y2⟩ := Runs.same one (holds_spec' wide c' s.seed s.parties.deref s.layout ⟨0, 0, [], σ.signers, [], []⟩ (by
    rw [deref_val]; exact (congrArg Seat.signers h.2).symm))
  exact y1 (y2.2 (by rw [h.1, ← show σ.crs = s.seed.map (bytes ·.val) from congrArg Seat.crs h.2]; exact sv))
end Refine.GlazeLasting.Setup
