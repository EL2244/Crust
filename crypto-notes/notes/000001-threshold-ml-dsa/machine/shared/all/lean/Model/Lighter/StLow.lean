import Model.Lighter.StLowB
/-! The last game is run on the functionality without phases. -/
namespace Lighter.Layer
open Skel Sig E2E Classical
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
theorem hop_low (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hA : K.Apart A) (y : Y) (ζ : Int) (T : Prog CallS AnsS Sol) :
    K.winK sb A k (some y) ζ T ≤ K.winLow sb A k y ζ T := by
  unfold winK winLow
  refine Rat.le_trans ?_ (le_of_eq' (Prog.E_run_via (K.serveS sb A (K.keyAns' A k) y) (K.step sb A k) T .init ⟨[], [], 1, []⟩
    fun r => K.finS sb A k ζ r.1 r.2.2).symm)
  exact Prog.run_sim (Low.Rel y) (fun σ t q h f f' hf h0 => by
      obtain ⟨σ', L⟩ := t
      have e : σ' = σ := h.same
      subst e
      exact Low.step_le hK hF hL hA h q f f' hf h0) T .init (.init, ⟨[], [], 1, []⟩)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => Or.inl rfl, fun _ _ _ _ => rfl, fun _ m => by cases m⟩ _ _ (fun x u u' h => Low.fin_le ζ x h)
    fun r => (K.fin_test sb A ζ _ r.1 _ _).1
end Lighter.Layer
