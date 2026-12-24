import MoulinMajority.Counted.Proof.Forgery.Nums
import MoulinMajority.Counted.Proof.Forgery.Rows
open MoulinMajority.Counted.Forgery.Close
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Forgery.Numbers

instance {c' c : ℕ → ℕ} : Decidable (More c' c) := by unfold More; infer_instance
theorem claims : Claims :=
  ⟨claims_at (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), rows⟩
end MoulinMajority.Counted.Forgery.Numbers
