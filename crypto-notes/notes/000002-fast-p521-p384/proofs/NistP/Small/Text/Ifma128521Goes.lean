import NistP.Small.Text.Ifma128521
import NistP.Small.Step.Start
import NistP.Edge.QuietDef
namespace NistP.Small.Text.Ifma128521
open NistP.Edge
set_option maxRecDepth 100000
set_option Elab.async false

/-- STATUS: calls of `glue_time` end (public_key and ecdh_prepared), under a machine that meets its premise and succeeds, and under one that refuses. -/
theorem glue_goes : ∀ v ∈ [0, 1], Tame (Taint.Far.says v).outside ["fastp_machine"] [] ∧ ∀ a ∈ [0, 5], Taint.Goes (written% (steady 16963)) (timing a).name (8 * 31) (8 * 17) (.says v) [] v := fun v hv =>
  ⟨fun f hf _ _ _ _ e => by cases List.mem_singleton.1 hf; cases e; exact ⟨rfl, fun _ _ => rfl, fun _ _ h => absurd rfl h, nofun⟩, fun a ha =>
  Step.Walks.goes (w := (.says v, [], v)) (js := [0, 1].flatMap fun v => [0, 5].map fun a => Step.going (written% (steady 16963)) (timing a).name (8 * 31) (8 * 17) (.says v, [], v))
    (by kernel_decide) (List.mem_flatMap.2 ⟨v, hv, List.mem_map_of_mem ha⟩)⟩

end NistP.Small.Text.Ifma128521
