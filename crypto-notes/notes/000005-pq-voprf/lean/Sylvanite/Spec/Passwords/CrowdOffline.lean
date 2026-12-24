import Sylvanite.Spec.Passwords.Crowd
import Sylvanite.Spec.Passwords.World
import Sylvanite.Spec.Passwords.Login
/-! Other users in the games with offline search: calls that count as hash queries, and the budget in the statistical terms. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model

variable {G α : Type} {RG : G → Type}

/-- The game in which `τ` counts hash queries and each call first counts `fee`. -/
def Game.charged (m : Game G RG α) (τ : ∀ {K St SK}, ℕ → m.σ K St SK → m.σ K St SK) (fee : G → ℕ) : Game G RG α :=
  { m with tick := τ, step := fun q s => m.step q (τ (fee q) s) }

/-- The budget in the statistical terms: `s` more queries for each call that runs a client, and `k` calls for
one, since the proof spends a call on each hash, load and Blind of the other users. -/
def Budget.aided (b : Budget) (s k : ℕ) : Budget := { b with hash := b.hash + s * b.own, calls := k * b.calls }

end Sylvanite.Pw
