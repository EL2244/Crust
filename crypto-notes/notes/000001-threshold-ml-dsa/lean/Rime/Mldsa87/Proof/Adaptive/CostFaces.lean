import Rime.Mldsa87.Proof.Adaptive.NarrowSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive.Cost
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

theorem typed_one (z : Ora (signer ρ W)) :
    Law.Calls (fun _ => true) (call z : Prog (typed (signer ρ W)).O (typed (signer ρ W)).Rep z.Ans) 1 := ⟨le_rfl, fun _ => trivial⟩
theorem matrix_calls (L : ℕ) (rho : Key) : Law.Calls (fun _ => true) (byCalls L (.a rho)) 56 := by
  rw [byCalls, Wide.expandA]
  exact calls_each (n := 7) fun _ => calls_each (n := 1) fun _ => ⟨le_rfl, fun _ => trivial⟩
theorem whole_calls (C : Whole.Coding (signer ρ W)) (z : Ora (signer ρ W)) : Law.Calls (fun _ => true) (text C z) 56 := by
  cases z
  case a rho => exact calls_add (m := 0) (matrix_calls C.L rho) fun _ => trivial
  all_goals exact ⟨by simp, fun _ => trivial⟩
end Rime.Mldsa87.MaskedForm.Model.Adaptive.Cost
