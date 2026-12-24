import Sponge.ShortGraphA
/-! Lemmas for the invariant in FiveGraphB: the last 64 bytes of the first block, and the states of a pair. -/
namespace Threshold.Sponge
open Skel Skel.Dist Skel.Prog Classical Sh
open E2E (Y bytesOf unifT)
open Orc (under)
theorem wide_first : wide zero = wide firstBlock := wide_eq.2 fun i hi => Fin.ext (by
  have l : Keccak.cshakePrefix.length = 136 := Keccak.prefix_length
  rw [firstBlock, mix_val, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
variable {s : Sim}
theorem fst_state {e : St × St} (h : e ∈ s.pairs) : e.1 ∈ s.states := List.mem_flatMap.2 ⟨e, h, by simp⟩
theorem snd_state {e : St × St} (h : e ∈ s.pairs) : e.2 ∈ s.states := List.mem_flatMap.2 ⟨e, h, by simp⟩
end Threshold.Sponge
