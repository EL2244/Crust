import Sylvanite.Spec.Passwords.Allowance
import Sylvanite.Spec.Passwords.HardenRaid
/-! What the service's quota promises. -/
namespace Sylvanite.Pw.Raid
variable {K St SK : Type}

/-- In any window of time the service answers at most `allowance` requests under one tag. -/
def Site.Metered (r : Rate × Rate) (s : Site K St SK) : Prop :=
  s.calls.map Prod.fst = s.asked ∧ ∀ t₀ t₁, Window r t₀ t₁ → ∀ t,
    s.calls.countP (fun c => c.1.2.1 = t ∧ t₀ ≤ c.2 ∧ c.2 ≤ t₁) ≤ allowance r t₀ t₁

end Sylvanite.Pw.Raid
