import Moulin.Proof.Gauss.Copy.Code
open Common
noncomputable section
namespace Shared.Gauss.Copy
open Function Finset
@[simp] theorem le16_length (x : ℕ) : (le16 x).length = 2 := rfl
def padded (s : String) : Bytes := ascii s ++ List.replicate (64 - s.length) 0
end Shared.Gauss.Copy
