import Refine.Yedoma.Proof.Picked.Places
import Refine.Yedoma.Proof.Picked.Digits
/-! # The claim on the lines that serve -/
namespace Refine.Yedoma
open Picked

theorem Proof.picksFresh : PicksFresh := by
  intro L n U carried y h k l hl
  have hf := (h.formed.1.2.2 l hl).1
  obtain ⟨counts, hs, -⟩ := h.slots.2
  exact ⟨fun x e => ⟨places_fresh hf (k.lines l hl).1 e, fun _ hk i hi t ht =>
      places_at hf (hs l hl).lines.2.2.2.2.2.2 e hk (List.getElem?_eq_getElem hi) ht⟩,
    fun x e => ⟨picked_fresh hf (k.lines l hl).2.1 e, fun r hr i hi d hd => picked_at hf e hr (List.getElem?_eq_getElem hi) hd⟩⟩

end Refine.Yedoma
