import Whiteout.Proof.General.Program.Open
import Whiteout.Proof.General.Program.Plain
import Whiteout.Proof.General.Program.Respond
import Whiteout.Proof.General.Program.Run
/-! # Programming the challenge hash -/

open scoped ENNReal
namespace Whiteout.General.Program
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

theorem step_all (p1 p2 : ℝ≥0∞) (hE : Entropy P p1 p2) : StepOK P 𝒜 p2 (fun _ => True) := by
  intro s k g p hR _
  cases hq : 𝒜.next g.b.view with
  | hcm i wh => exact step_hcm P 𝒜 p2 s k g p hR ⟨i, wh, hq⟩
  | h x => exact step_h P 𝒜 p2 s k g p hR ⟨x, hq⟩
  | s1 i kc => exact step_s1 P 𝒜 p2 s k g p hR ⟨i, kc, hq⟩
  | s2 i ct => exact step_s2 P 𝒜 p1 p2 hE s k g p hR ⟨i, ct, hq⟩
  | s3 i ct whs => exact step_s3 P 𝒜 p2 s k g p hR ⟨i, ct, whs, hq⟩
  | ex i ct => exact step_ex P 𝒜 p2 s k g p hR ⟨i, ct, hq⟩
theorem hop34 : Hop34 P 𝒜 := hop34_of_step P 𝒜 (step_all P 𝒜)

end Whiteout.General.Program
