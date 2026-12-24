import Common.OracleGames.Proof.CoinCountPure
import Quantum.Statement.Rules
import Common.OracleGames.Statement.TellBoth
/-! # The way back under a relay, and more controls for Hide and Search against quantum adversaries

Each control names an adversary with its counts and shows that the rule fails once a part of the value is left out. -/
noncomputable section
namespace Quantum.Hiding
open Classical Common
/-- The way back of HideBy: under a relay, the chance in world false is near that in world true, at the same values. -/
def ReturnsBy : Prop := ∀ (Q α : Type) (R : Q → Type) (A : Attacker Unit Q R α) o (j q d h k n : ℕ) (μ : ℝ), A.Caps o j q d h →
  ∀ (Q' X : Type) (R' : Q' → Type) (Y : X → Type) (W : Relay R (Hide.Call.Reply R' Y)),
    W.Fits o (· matches .ask _) (fun c => !c matches .send _) (A.shadow ()) k n →
    Hide.Returns id (W.run (A.shadow ())) μ (2 * √(j * k * d * q * μ)) ((n + k * h) * μ)
/-- One classical call under relays with two calls for a call. HideBy gives e = k h μ = 2/8, and e = h μ fails. -/
def NeedsCalls : Prop := ∃ (Q : Type) (R : Q → Type) (A : Attacker Unit Q R Bool) (o : Q → Bool), A.Caps o 0 0 0 1 ∧
  ¬ Hide.ResistsBy o (A.shadow ()) 2 0 (1 / 8) 0 (1 / 8)
/-- The adversary has the counts j, q, d and h, and fails Search at the share ε and the value e. -/
def Beats (j q d h k n : ℕ) (ε e : ℝ) : Prop := ∃ (Q : Type) (R : Q → Type) (A : Attacker Unit Q R Unit) (o : Q → Bool),
  A.Caps o j q d h ∧ ¬ Search.Resists o (A.shadow ()) k n ε e
/-- Four parts of the value of SearchRule are needed. No case tests j or k under the root. The cases leave out n, then k h, then the factor k of h, and then
the term in d q. Each last number is the value of SearchRule with that part left out. -/
def NeedsParts : Prop := Beats 0 0 0 0 1 1 (1 / 4) 0 ∧ Beats 0 0 0 1 1 1 (1 / 4) (1 / 4) ∧ Beats 0 0 0 1 2 1 (1 / 4) (2 / 4) ∧
  Beats 1 1 1 0 1 1 (1 / 16) (1 / 16)
end Quantum.Hiding
