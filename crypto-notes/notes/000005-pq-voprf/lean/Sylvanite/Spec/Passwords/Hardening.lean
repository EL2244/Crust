import Sylvanite.Spec.Passwords.Numbers
import Sylvanite.Spec.Passwords.RaidClaims
import Sylvanite.Spec.Passwords.LoginStory
import Sylvanite.Spec.Passwords.RaidQuota
import Sylvanite.Spec.Passwords.HardenNames
import Sylvanite.Spec.Math.Passwords.RaidMain
/-! The claims about hardening as the Headline files bundle them. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model
variable [Raid.Channel] {Leak : Type} {M : Model Bytes H}

/-- Stolen records, with the OPRF's term `o`; a malicious service, with the term `o'`; binding. The simulator costs
`a` per query and `c` per call. -/
def Hardening (Γ : Played M Leak) (shape : Bytes → Option Shape) (o o' : Oprf M Leak) (a c : ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞)
    (offline : Bool) : Prop :=
  Raid.Secure Γ shape o (Raid.raidWork a c) μ δ offline ∧
    Harden.Oblivious Γ shape o' (Harden.rogueWork a c) (fun _ => δ 0) ∧
    Harden.Unveiled Γ shape o' (Harden.rogueWork a c) (δ 0) ∧ Harden.Binding Γ shape (Harden.rogueWork a c) fun _ => δ 0

end Sylvanite.Pw
