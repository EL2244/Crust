import Sylvanite.Spec.Passwords.LimitRaid
import Sylvanite.Spec.Passwords.Login
import Sylvanite.Spec.Passwords.RaidClaims
import Sylvanite.Spec.Passwords.World
/-!
The OPRF term `Oprf.cap` for at most `R` refused responses, `units`, the units of `k` buckets in each ledger, and the
claim `Harden.Limited` for `denying` when the clients keep `u` ledgers at the rate `r` and all calls lie in `[t₀,
t₁]`.
-/
open ENNReal
namespace Sylvanite.Pw
open Final

variable {Leak : Type} {M : Model Bytes H}

/-- The term for at most `R` refused responses. -/
def Oprf.cap (o : Oprf M Leak) (R : ℕ) : Oprf M Leak :=
  { o with err := fun g A n => o.err g A { n with finish := min R n.finish } }

/-- The units of `k` buckets in each ledger. -/
def units (k : ℕ) (r : Rate) (u t₀ t₁ : ℕ) : ℕ := u * k * allowance (r, r) t₀ t₁

variable (Γ : Played M Leak) (shape : Bytes → Option Shape) (o : Oprf M Leak)
  (work : Budget → ℕ) (μ δ : ℕ → (T : ℕ) → ℝ≥0∞) (offline : Bool) (r : Rate) (u t₀ t₁ : ℕ)

def Harden.Limited : Prop := ∀ A b T, o.Covers (Harden.Rogue.weights.timed u t₀ t₁) b T A →
  let G := Harden.denying shape; let A := (Harden.rogueFront r u t₀ t₁).adv A
  Γ G A true ≤ o.at' Harden.Rogue.weights b T G A

end Sylvanite.Pw
