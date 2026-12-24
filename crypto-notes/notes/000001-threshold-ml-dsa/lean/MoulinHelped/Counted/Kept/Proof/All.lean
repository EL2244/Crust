import MoulinHelped.Counted.Kept.Proof.Nums
import MoulinHelped.Counted.Kept.Proof.Rows
import MoulinHelped.Counted.Proof.Forgery.All
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Kept.Numbers

theorem claims : Claims :=
  ⟨claims_at (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel), rows⟩
end MoulinHelped.Counted.Kept.Numbers
