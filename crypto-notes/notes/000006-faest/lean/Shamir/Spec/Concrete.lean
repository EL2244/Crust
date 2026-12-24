import Shamir.Spec.Statement
import Shamir.Spec.Polynomials
/-! # Theorem thm:shamir for Shamir's scheme, with 3 to 63 members and any corrupt minority -/
namespace Faest.Shamir
open Rep3 (Program)

def SecureShamir : Prop := ∀ (n : Nat) (seeded : Bool) roles hash (P : Program) (choice : Bits → Choice n) (B : Nat), 3 ≤ n → n ≤ 63 →
  let G : Committee n := ⟨shamir n, seeded, roles, hash⟩
  (∀ ident, (choice ident).Valid G P B) →
  (G.frame B).Realises (protocol G P.inputs choice) P (simulator G P.inputs choice) (200 / 2 ^ 128) ∧
  ∀ corrupt : Members n, corrupt.size ≤ (G.frame B).d ↔ 2 * corrupt.size < n

end Faest.Shamir
