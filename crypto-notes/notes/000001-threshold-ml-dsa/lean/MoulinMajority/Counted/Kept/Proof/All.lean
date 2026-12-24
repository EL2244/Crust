import MoulinMajority.Counted.Kept.Proof.Nums
import MoulinMajority.Counted.Kept.Proof.Rows
import MoulinMajority.Counted.Proof.Forgery.All
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Kept.Numbers

theorem claims : Claims :=
  ⟨claims_at (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), rows⟩
end MoulinMajority.Counted.Kept.Numbers
