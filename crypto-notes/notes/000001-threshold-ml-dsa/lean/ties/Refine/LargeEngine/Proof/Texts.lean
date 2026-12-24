import Refine.LargeEngine.Proof.Texts.Read
/-! # Texts -/
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP large_engine Refine.LargeEngine.Proof.Texts

theorem onTexts_holds : OnTexts := by
  intro _ _ B ρ L
  have W := L.words64
  refine ⟨?_, fun t l h hl => ⟨fun out ho => end_spec W h out (by omega) (by omega), fun bits hw => ⟨fun x count hc hx => ?_, fun x g hx hg => ?_⟩⟩,
    of_spec W, fun t l h => ⟨done_spec W h, fun count bits hw => ⟨fun out a hc ha ha' hr => take_spec B ρ h out a count bits hw hc ha ha' hr,
      fun planes hp hc => take_all_spec B ρ h planes count bits hw hp hc⟩⟩⟩
  · unfold text.Text.Insts.CoreDefaultDefault.default
    step as ⟨v, hv⟩
    exact ⟨rfl, Nat.zero_le _, by rw [hv]; rfl⟩
  · have : count.val * bits.val ≤ 2 ^ 52 * 104 := Nat.mul_le_mul hc.le (width_le hw).2.1
    exact put_spec B ρ h x count bits hw (by omega) hx
  · have : g.planes * g.count * bits.val ≤ 2 ^ 52 * 104 := Nat.mul_le_mul hg.le (width_le hw).2.1
    exact put_all_spec B ρ h hx bits hw (by rw [← Nat.mul_assoc]; omega)

end Refine.LargeEngine.Proof
