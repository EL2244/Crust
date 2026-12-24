import Rime.Counted.Numbers
import Rime.Counted.Proof.Answers.All
import Rime.Counted.Proof.Join.Mono
import Rime.Counted.Proof.Join.Nums
open Rime.Counted.Numbers
noncomputable section
namespace Rime.Counted.Join
def bare (ρ : Rime.Row) (i j : ℕ) : ℕ := if j = 46 ∨ j = 50 ∨ j = 66 ∨ j = 146 then table ρ i j - 12 else table ρ i j
theorem above : ∀ ρ ∈ Rime.rows, Above (Answers.kemNums ρ) (bare ρ 1) ∧ Above (Answers.prfNums ρ) (bare ρ 2) ∧ Above (Answers.keyNums ρ) (bare ρ 3) ∧
    Above (Answers.sisNums ρ) (bare ρ 4) := by decide +kernel
theorem checked : ∀ ρ ∈ Rime.rows, Checked (table ρ) (onRow (nums bare) ρ) := by decide +kernel
theorem parts : Parts table := parts_at (nums bare) (fun x h => same x h) (fun x _ H =>
  let ⟨a₁, a₂, a₃, a₄⟩ := above x.ρ H.row
  proved x (fun r j m => a₁.ans (Answers.kem_ans (fun _ _ => rfl) r j m)) (fun r j => a₂.ans (Answers.prf_ans (fun _ _ => rfl) r j))
    (fun r => a₃.ans (Answers.key_ans (fun _ _ => rfl) r)) fun r => a₄.ans (Answers.sis_ans (fun _ _ => rfl) r)) checked
end Rime.Counted.Join
