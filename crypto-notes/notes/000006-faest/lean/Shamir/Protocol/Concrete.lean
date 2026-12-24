import Shamir.Spec.Concrete
import Shamir.Scheme.Main
/-! The theorem for Shamir's scheme. -/
namespace Faest.Shamir

theorem secureShamir_of (h : Secure) : SecureShamir := fun n seeded roles hash P choice B a b valid =>
  ⟨h n ⟨shamir n, seeded, roles, hash⟩ P choice B (shamirLaws n a b) valid, fun corrupt => by
    show corrupt.size ≤ (n - 1) / 2 ↔ _
    omega⟩

end Faest.Shamir
