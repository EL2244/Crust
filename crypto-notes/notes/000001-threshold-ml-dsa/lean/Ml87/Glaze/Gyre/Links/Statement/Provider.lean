import Ml87.Glaze.Common.Hardness
-- A copy of `Gyre.Links.Statement.Provider`, cut to what is used here, with no constant changed.
/-! # A signature scheme and a KEM, as parameters

Key generation on real messages takes these primitives as parameters (`Game/Statement/Wired`), and `WiredClaims` names the advantages
against them. They call no oracle, so they stand apart from the random oracles of the game. This file holds no claim. -/
noncomputable section
namespace Gyre.Links
open Common Classical Finset
open scoped BigOperators

/-- The shared key of the KEM, of 32 bytes. -/
abbrev Key := Fin 32 → ZMod 256
abbrev Nil : Empty → Type := fun _ => Unit
/-- A signature scheme and a KEM with no oracle, such as ML-DSA-87 and ML-KEM-1024. Verification and decapsulation draw nothing. -/
structure Primitives where
  (sig : SigScheme Empty Nil) (kem : Kem Empty Nil Key)
  (checks : sig.PK → Bytes → sig.Sig → Prop) (opens : kem.DK → kem.CT → Key)
  verify_eq : ∀ k m s, sig.verify k m s = pure (checks k m s)
  decaps_eq : ∀ k c, kem.decaps k c = pure (opens k c)
/-- The chance that a ciphertext decapsulates to another key. -/
def Primitives.failure (π : Primitives) : ℝ := Env.closed.Pr do
  let k ← π.kem.keygen; let c ← π.kem.encaps k.1
  pure (π.opens k.2 c.1 ≠ c.2)
/-- A program with no calls, inside any program. -/
def closed {Q α : Type} {R : Q → Type} (c : Prog Empty Nil α) : Prog Q R α := c.via (·.elim)
end Gyre.Links

