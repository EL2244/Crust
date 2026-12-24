import Rime.Proof.Shake.Game
open Common.Hop
noncomputable section
namespace Rime.Model.Adaptive.Cost
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

theorem typed_one (z : Ora (signer ρ W)) :
    Law.Calls (fun _ => true) (call z : Prog (typed (signer ρ W)).O (typed (signer ρ W)).Rep z.Ans) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem bytes_one (C : Whole.Coding (signer ρ W)) (z : Ora (signer ρ W)) : Law.Calls (fun _ => true) (C.text z) 1 := by
  cases z <;> exact ⟨le_rfl, fun _ => trivial⟩
theorem full_thirty (C : Whole.Coding (signer ρ W)) (z : Ora (signer ρ W)) : Law.Calls (fun _ => true) (Shake.text C z) 30 := by
  cases z
  case a rho =>
    exact calls_add (m := 0) (calls_each (n := 5) fun _ => calls_each (n := 1) fun _ => ⟨le_rfl, fun _ => trivial⟩) fun _ => trivial
  all_goals exact ⟨by simp, fun _ => trivial⟩
end Rime.Model.Adaptive.Cost
