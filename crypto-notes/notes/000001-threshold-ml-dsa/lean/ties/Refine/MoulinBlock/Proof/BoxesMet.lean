import Refine.MoulinBlock.Proof.BoxesBox
import Refine.MoulinBlock.Proof.Engine.Top
import Refine.MoulinBlock.Proof.Program.Tables
import Refine.MoulinBlock.Proof.Program.Runs
import Refine.MoulinUnaided.Proof.Engine.Top
/-! # The engine of a block and the crate's program meet the premises of the claims on a block -/
namespace Refine.MoulinBlock.Met
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_mpc Refine.MoulinUnaided.Wire
variable [moulin_unaided.Ext]

theorem claims : Claims := ⟨Engine.runs, Engine.fields_spec, Engine.decodes, MoulinUnaided.Engine.pads, Engine.strings⟩
theorem seated : Seated := fun wide _ _ e _ D _ _ at' S =>
  in_place S (Prog.built wide e).2.1 (Prog.built wide e).2.2 wide ⟨at', rfl⟩ D.s
theorem boxed : Boxed := fun wide c t e G D j σ S => by
  obtain ⟨-, hL, A⟩ := Prog.built wide e
  have few := hL.small
  refine ⟨latticeBox S hL A claims wide, fun c' ex sv s h => ?_, fun {_} => Runs.meet wide G _ _ _ _ _ σ read c t _ e
    fun p seen _ w f p' h => spec_mono (w wide f p' h) fun r hr =>
      ⟨holding_of (S.cts ▸ few.1) (S.count ▸ few.2) ⟨S.cts.symm, S.count.symm⟩ hr.1, hr.2⟩⟩
  have one := Engine.strings calls rfl c' ex G _ _ (in_place S hL A wide h _) (congrArg (Engine.strOf calls) (congrArg Seat.crs h.2))
  obtain ⟨y, y1, y2⟩ := MoulinUnaided.Runs.same one (holds_spec' wide c' s.seed s.parties.deref s.layout ⟨0, 0, [], σ.signers, [], []⟩ (by
    rw [deref_val]; exact (congrArg Seat.signers h.2).symm))
  exact y1 (y2.2 (by rw [h.1, ← show σ.crs = s.seed.map (bytes ·.val) from congrArg Seat.crs h.2]; exact sv))
end Refine.MoulinBlock.Met
