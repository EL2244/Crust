import Sylvanite.Spec.Passwords.Claims
import Sylvanite.Spec.Passwords.HardenRaid
/-! The claims about hardening against stolen records, as in Claims. -/
open ENNReal
namespace Sylvanite.Pw.Raid
open Final
variable [Channel]

def Op.weights : Weights Op where
  key | .key => 1 | _ => 0
  theft | .corrupt _ => 1 | _ => 0
  own | .enrol .. | .verify .. | .again .. | .rekey .. | .deliver .. | .reply .. => 1 | _ => 0
  call _ := 1
  evals := 2
  loads := 1
  sessions := 2
  blocks := 8

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (shape : Bytes → Option Shape)
  (o : Oprf M Leak) (work : Budget → ℕ) (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞) (offline : Bool)

/-- For either channel. Offline guesses are counted only if `offline` is set. -/
structure Secure : Prop where
  guessing : ∀ rates (off : Bool) g p A b T, (off → offline) → o.Covers Op.weights b T A →
    let G := guessing shape rates off g p
    Γ G A true ≤ p + μ (g + 1) (work b) + o.at' Op.weights b T G A + δ b.calls (work b)
  forging : ∀ rates (off : Bool) g p A b T, (off → offline) → o.Covers Op.weights b T A →
    let G := forging shape rates off g p
    Γ G A true ≤ p + μ g (work b) + o.at' Op.weights b T G A + δ b.calls (work b)
  sealed : ∀ rates (off : Bool) g p A b T, (off → offline) → o.Covers Op.weights b T A →
    let G := sealed shape rates off g p
    adv (Γ (G false) A) (Γ (G true) A) ≤
      p + μ g (work b) + o.at' Op.weights b T (G false) A +
        o.at' Op.weights b T (G true) A + δ b.calls (work b)
  failing : ∀ rates A b T, o.Covers Op.weights b T A →
    Γ (failing shape rates) A true ≤ o.at' Op.weights b T (failing shape rates) A + δ b.calls (work b)

end Sylvanite.Pw.Raid
