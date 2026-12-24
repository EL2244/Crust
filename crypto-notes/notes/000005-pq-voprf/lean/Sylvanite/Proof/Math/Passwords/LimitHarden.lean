import Sylvanite.Proof.Math.Passwords.LimitCap
import Sylvanite.Proof.Math.Passwords.LimitRaid
/-! The hardening claims behind the ledgers. -/
namespace Sylvanite.Pw
open Final
variable {Leak : Type} {M : Model Bytes H} {hard} {Γ : Played M Leak} {shape} {o' o : Oprf M Leak} {work μ δ off}
  {r : Rate} {u t₀ t₁ : ℕ} (W : Window (r, r) t₀ t₁) (h : o'.Caps hard o (units 1 r u t₀ t₁))
include W h

theorem Harden.limited_of (c : Harden.Undeniable Γ shape o') : Harden.Limited Γ shape o r u t₀ t₁ := fun _ b T z =>
  (c _ b T (h.covers (rogueFront_light u) z)).trans_eq (h.at' (rogue_sparing shape u W _))

end Sylvanite.Pw
