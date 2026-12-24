import Aggregate.Outer.Statement.Fold

open Polynomial

namespace Aggregate.Iop

def JoinValueStmt : Prop :=
  ∀ (E : Type) [Field E] [CharP E 2] (T : ℕ) (u : Fin (T + T) → Module.Dual E E[X])
    (W : Fin (T + T) → E[X]) (claim r β : E), value u W = claim →
    value (foldWeight r u) (foldTuple r β W) =
      newClaim claim (∑ t, lo u t (lo W t)) (∑ t, (lo u t + hi u t) (lo W t + hi W t))
        (∑ t, lo u t (X * hi W t)) (∑ t, hi u t (X * hi W t)) r β

def JoinMeetsStmt : Prop :=
  ∀ (E : Type) [Field E] (T nz : ℕ) (pt : Fin nz → E × E) (b₁ b₂ : Fin nz → E)
    (W : Fin (T + T) → E[X]) (r β : E),
    (∀ s, sumAt (pt s) (lo W) = b₁ s ∧ sumAt (pt s) (hi W) = b₂ s) →
    MeetsV pt b₁ b₂ r β (foldTuple r β W)

def JoinRowStmt : Prop :=
  ∀ (E : Type) [Field E] (N T : ℕ) (xs : Fin N → E) (w : Fin (T + T) → Fin N → E)
    (W : Fin (T + T) → E[X]) (r β : E) (x : Fin N), (∀ t, (W t).eval (xs x) = w t x) →
    ∀ t, (foldTuple r β W t).eval (xs x) = foldWord xs r β w t x

end Aggregate.Iop
