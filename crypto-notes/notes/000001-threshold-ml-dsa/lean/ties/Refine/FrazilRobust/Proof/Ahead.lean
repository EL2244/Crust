import Refine.FrazilRobust.Proof.Ahead.Step
import Refine.FrazilRobust.Proof.Ahead.Laws
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)
open Aeneas.Std.WP Ahead
theorem prepares_holds [Ext] : Prepares := fun _ E => ⟨give_plan, fun h H => ⟨Ahead.join_spec E.words h H, fun A st B =>
  ⟨spec_mono (end_spec ⟨A, h, st.val⟩ st rfl) fun ⟨_, _⟩ e => ⟨e.1, rfl, e.2, ended_fit (core_of B), rfl⟩, step_spec E (b := ⟨A, h, st.val⟩) H B st rfl⟩⟩⟩
end Refine.FrazilRobust.Proof
