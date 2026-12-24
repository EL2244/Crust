import Refine.GraupelReshare.Proof.GameRel
import Refine.Graupel.Proof.GameHost
/-! # The model's step of signing through the key store -/
noncomputable section
namespace Refine.GraupelReshare.GameSign
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel Finset Function
open Deployment (withKeys)
variable {E : Evaluator} {L : Line} {kem : Reshare.Kem}

/-- The calls of signing read the stored keys and leave the store as it is. -/
theorem via_signing {α : Type} (W : Tables) (F : Prims E L kem.CT) (ek : Seat L → kem.EK) (i : Party) (g : Reshare.Ring kem)
    (seed : Seed) (p : Code E α) : value W seed ((p.via signing).serve (answer F ek i) g) =
      (value (answers W.signing F.base g.held) seed p, g) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact ih _
  | ask x k ih => cases x <;> exact ih _

set_option maxRecDepth 20000 in
/-- The step reads no key from the secrets. -/
theorem step_keys (a : (x : Call E) → x.Ans) (seed : Seed) (s : State E) (K : Party → Key) (r : ℕ) (x : Input) :
    value a seed (_root_.Graupel.step (withKeys s K) r x) =
      ((value a seed (_root_.Graupel.step s r x)).1, withKeys (value a seed (_root_.Graupel.step s r x)).2 K) := by
  obtain ⟨⟨id, T, N, tb, h, sh, k⟩, run, batch⟩ := s
  show value a seed (_root_.Graupel.step ⟨⟨id, T, N, tb, h, sh, K⟩, run, batch⟩ r x) = _
  unfold _root_.Graupel.step State.Alive
  dsimp only
  split
  all_goals try simp only [value_ite, value_bind, value_map, value_pure]
  all_goals repeat' split
  all_goals try simp only [value_ite, value_bind, value_map, value_pure]
  all_goals repeat' split
  all_goals try simp only [value_ite, value_bind, value_map, value_pure]
  all_goals repeat' split
  all_goals rfl
end Refine.GraupelReshare.GameSign
