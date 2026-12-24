import Sylvanite.Spec.Final.QClaims
import Sylvanite.Spec.Leak.Extra
/-! Spec/Final/UnlinkTight.lean for quantum adversaries. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum
variable {Leak : Type}

/-- Clients with `o` outputs per session stop after `R` errors in all, and the hidden place is one of at
least `m`. The inputs are drawn from `D`, with one length for each head. `ok A n` bounds the calls of `A`,
`f n` adds the hash calls that stand for them, and `extra` is the cost of the model. -/
def QUnlinkTight {M : Model Bytes (Bridge.RB Bytes Block)} (Γ : Play M Leak)
    (ok : M.Adv Unlink (Unlink.Ans Leak) ℕ → Count → Prop) (f : Count → Count) (o w : ℕ) (k : Numbers)
    (extra : ℝ≥0∞) : Prop :=
  ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → ok A n → (f n).work ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D o m) A {}) ≤
      (1 + o * k.qtries R) / m + k.qsessions n.start ((f n).light w) T + extra

/-- With a quantum random oracle, when a load costs `8 c` hash calls. -/
abbrev UnlinkQrom {M : Reg Bytes} (Γ : Play (Qrom M) Leak) (o c w : ℕ) (k : Numbers) : Prop :=
  QUnlinkTight Γ (Within · (fun _ => []) Unlink.calls) (·.told c) o w k 0

end Sylvanite.Final
