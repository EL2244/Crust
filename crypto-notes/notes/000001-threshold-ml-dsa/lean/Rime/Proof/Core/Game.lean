import Common.Laws
import Common.MLDSA
noncomputable section
namespace Shared.Games.Roster.Core
open Classical Finset Function Common

structure Shake where (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z))
abbrev Rho := Fin 32 → Fin 256
variable (S : Shake)
abbrev Shared : Bytes ⊕ Rho → Type := Two (fun _ => Out) fun _ => Mat
abbrev Shaken := Prog ((Bytes ⊕ Rho) ⊕ S.Z) (Two Shared S.V)
variable {S}

structure Ident (S : Shake) where
  (SK : Type) (keygen : Shaken S (Bytes × SK)) (sign : SK → Bytes → Bytes → Shaken S (Option Bytes × ℕ))
  (verify : Bytes → Bytes → Bytes → Bytes → Shaken S Prop)

end Shared.Games.Roster.Core
