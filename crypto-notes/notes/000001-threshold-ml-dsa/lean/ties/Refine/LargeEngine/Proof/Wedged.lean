import Refine.LargeEngine.Proof.Wedged.Deal
import Refine.LargeEngine.Proof.Wedged.Aimed
namespace Refine.LargeEngine.Proof
open Wedge
theorem wedged_holds : Wedged := by
  refine fun B ρ L ne t κ me out l v h hme ho hl => ⟨?_, fun x slots _ ha hx hp hc => ⟨fun e => ?_, ?_⟩⟩
  · rintro p st s d pile y rfl rfl hp hv hs ls hd hy
    exact deal_spec B hp ne κ me hme ho hl hv hs ls hd hy
  · exact list_spec B ne t κ me v h hme ho hl ha hx hp hc (by simpa using e) trivial (by simp)
  · rintro a b g h' rfl ha' hb p1 p2 c1 c2
    refine list_spec B ne t _ me v h hme ho hl ha hx hp hc (by simp) ⟨hb, c2, ?_⟩ ?_
    · simp [aimMap, unknowns, p2]
    · rintro _ ⟨⟩ _ ⟨⟩
      exact ⟨ha', p1, c1⟩
end Refine.LargeEngine.Proof
