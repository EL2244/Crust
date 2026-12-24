import Rime.Proof.Costs.Spec
noncomputable section
namespace Rime.Costs
open Shared.Games Common Rime.Keygen
def single (G : Setting) (b c : ℕ) : ℕ := 5 * G.W.qRun * keyed G + b * ((69 * G.width + 22) * width G) + c * (7 * width G)
def Call.isRecover {G : Setting} {T : Signer G} : Call T → Bool | .recover .. => true | _ => false
def Call.isAway {G : Setting} {T : Signer G} : Call T → Bool | .away .. => true | _ => false
def One : Prop := ∀ G (T : Signer G) C' ld cost (b c : ℕ) (A : Attacker T), G.W.qG ≤ 1 →
  (∀ i, Law.Calls Call.isRecover (A i) b) → (∀ i, Law.Calls Call.isAway (A i) c) →
  Costs C' ld 0 cost A (single G b c)
def Under : Prop := ∀ G b c, 5 * G.W.qRun + b + c ≤ 2 ^ 65 → single G b c ≤ 2 ^ 65 * keyed G
def OneClaims : Prop := One ∧ Under
end Rime.Costs
