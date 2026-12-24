import Rime.Proof.End.Faces.Top
import Rime.Proof.End.Faces.WideSpec
import Rime.Proof.ExpandA.Shape
noncomputable section
namespace Rime.Wide
open Classical Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Bound
theorem endRows : EndRows := by
  refine ⟨fun ℓ hℓ W C' ld x f _ r => ?_, fun ρ hρ W C' ld x f _ r => ?_⟩
  · have k := two_le_width (Open.setting ℓ W); have hK := (line_sizes ℓ hℓ).2.2.2
    refine second_end_of k (leads_planted tools (fitOpen hℓ f) r True) (leads_tries C' k True)
      (leads_single ℓ W Bound.mark k True) ?_ ?_ ?_
    · simp only [id, max_self]; omega
    · simp only [id]; omega
    · simp only [Wide.atop, id, max_self, max_eq_right hK, Core.Single.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
  · have k := two_le_width (Masked.setting ρ W); have hK := (row_sizes ρ hρ).2.2
    refine second_end_of k (leads_planted tools (fitMasked hρ f) r True) (leads_sums C' k True) (leads_many C' k True) ?_ ?_ ?_
    · simp only [id, max_self]; omega
    · simp only [id]; omega
    · simp only [Wide.atop, id, max_self, max_eq_right hK, Core.Many.frame, show max 1 2 = 2 from rfl]; ring_nf; omega
end Rime.Wide
