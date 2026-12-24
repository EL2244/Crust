import Rime.Mldsa87.Masked.Model.Signing
import Rime.Mldsa87.Masked.Proof.Box.StartSpec
import Rime.Mldsa87.Model.Rows
namespace Rime.Mldsa87.MaskedForm.Core
theorem passRate_stock {ρ : Row} (h : ρ.dist = .uniform) (W : World ρ.n) : passRate (Masked.setting ρ W) = 1 :=
  if_pos (.inr fun _ => by simp [Row.keeps, h])
theorem stock_rows : ∀ ρ ∈ stockRows ++ flagRows, ρ.dist = .uniform ∧ ρ ∈ rows := by
  refine fun ρ h => ⟨by revert ρ; decide, ?_⟩
  rcases List.mem_append.1 h with h | h
  exacts [List.mem_of_mem_drop (List.mem_of_mem_take h), List.mem_of_mem_drop h]
end Rime.Mldsa87.MaskedForm.Core
