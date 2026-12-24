import Rime.Mldsa87.Proof.Figures.Mask
import Rime.Mldsa87.Proof.Figures.Mix
import Rime.Mldsa87.Proof.Figures.Rows
namespace Rime.Mldsa87.Constants
theorem claims : Claims := ⟨rows, few_bad, fun _ => mask_moment,
  fun _ _ _ _ hA h₁ h₂ e₀ e₁ _ _ m l₁ l₂ => flat hA h₁ h₂ e₀ e₁ l₁ l₂ m,
  fun _ _ _ _ hA h₁ h₂ e₀ e₁ _ _ m l₁ l₂ => cell hA h₁ h₂ e₀ e₁ l₁ l₂ m,
  fun _ _ _ _ hA h₁ h₂ e₀ e₁ _ _ m l₁ l₂ => images hA h₁ h₂ e₀ e₁ l₁ l₂ m,
  fun _ _ _ _ m m' a₁ a₂ b₁ b₂ => conv_near a₁ a₂ b₁ b₂ m m',
  fun _ _ _ _ hA h₁ h₂ e₀ e₁ _ _ _ _ m m' w l₁ l₂ => mixed hA h₁ h₂ e₀ e₁ l₁ l₂ m m' w,
  fun _ _ _ _ hA h₁ h₂ e₀ e₁ _ _ l₁ l₂ _ hh => peel hA h₁ h₂ e₀ e₁ l₁ l₂ hh,
  fun A _ _ m v w => moved A m v w⟩
end Rime.Mldsa87.Constants
