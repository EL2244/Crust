import Sylvanite.Spec.Leak.Extra
/-! UNLINK with the gain from rejected responses counted per hidden token. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
variable {Leak : Type} {M : Model Bytes (Bridge.RB Bytes Block)}

/-- Clients with `o` outputs per session stop after `R` errors in all. About `R / 2 ^ e` sessions can
be marked, and the hidden place is one of at least `m`. The inputs are drawn from `D`, with one length for each
head. `ok A n N` bounds the calls of `A`, loads
cost `8 c` hash calls, and `extra N` is the cost of the model. -/
def UnlinkTight (Γ : Play M Leak) (ok : M.Adv Unlink (Unlink.Ans Leak) ℕ → Count → ℕ → Prop)
    (o c : ℕ) (k : Numbers) (extra : ℕ → ℝ≥0∞) : Prop :=
  ∀ (R m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n N T,
    (∀ h, ∀ x ∈ (D h).support, x.length = len h) → ok A n N → (n.told c).work ≤ T →
    Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D o m) A {}) ≤
      (1 + o * (R * (257 / 256 / 2 ^ k.e))) / m + k.client n.start T + extra N

/-- With a random oracle. -/
abbrev UnlinkRom (Γ : Play Rom Leak) (o c : ℕ) (k : Numbers) : Prop :=
  UnlinkTight Γ (fun A n _ => Within A (fun _ => []) Unlink.calls n) o c k 0

end Sylvanite.Final
