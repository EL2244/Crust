import MoulinHelped.Counted.Proof.Forgery.Nums
import MoulinHelped.Counted.Proof.Forgery.Rows
open MoulinHelped.Counted.Forgery.Close
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Forgery.Numbers

instance {c' c : ℕ → ℕ} : Decidable (More c' c) := by unfold More; infer_instance
theorem claims : Claims :=
  ⟨claims_at (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel), rows⟩
end MoulinHelped.Counted.Forgery.Numbers
