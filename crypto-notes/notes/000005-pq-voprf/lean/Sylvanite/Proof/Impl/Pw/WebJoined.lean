import Sylvanite.Proof.Impl.Pw.WebPlays
import Sylvanite.Spec.Math.Passwords.WebDefs
import Sylvanite.Proof.Math.Passwords.ToolsDefs
import Sylvanite.Proof.Impl.Pw.Joined
/-! An adversary within the sizes is not clipped. -/
open ENNReal
namespace Sylvanite.Impl.Pw.WebPlay
open Sylvanite.Pw Web Final Final.Model Code Ind
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) (o : Oprf M (Option Bool)) (work : Budget → ℕ) (δ : ℕ → ℕ → ℝ≥0∞)

open Classical in
theorem clip_small {η Leak G α RG} (g : CodeGame η G RG α) {A : Adv M Leak G RG α}
    (h : Calls A (Sum.elim (fun q => if g.small q then 0 else 1) fun _ => 0) 0) : g.clip A = A := by
  unfold CodeGame.clip
  induction A with
  | pure => rfl
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (Comp.Cost.of_sample h b))
  | query q k ih =>
    obtain ⟨h0, hk⟩ := Comp.Cost.of_query h
    have e r := ih r ((hk r).mono (by omega))
    rcases q with q | q | q
    · exact congrArg (Comp.query _) (funext e)
    · have : g.small q := by by_contra c; simp [c] at h0
      refine (Comp.subst_query ..).trans ?_
      simp only [this, if_true]
      exact congrArg (Comp.query _) (funext e)
    · exact congrArg (Comp.query _) (funext e)

end Sylvanite.Impl.Pw.WebPlay
