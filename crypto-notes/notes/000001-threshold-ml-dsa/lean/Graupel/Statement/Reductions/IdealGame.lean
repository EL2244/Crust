import Graupel.Statement.Reductions.IdealSigner
/-! # Graupel's reductions: the game with one ideal signer

The file adds the lock rows to the interface `Engine`, draws the signer's secrets (`holder`), and defines the game
`sign` with one ideal signer. The game is a device of the proof. The layers `tabled` and `toCore` take its callers,
and the reductions read `Engine` and `holder`. -/
open Common
noncomputable section
namespace Graupel.Proof.Two.Sign
open Classical Finset Function Common Graupel.Proof.Sign
open Graupel (Key)
open Common (Game)

/-- The interface with the lock rows. `plain` gives the payloads that hold the lock secrets, and `moved` gives those that
are then multiplied by ok. `locks` reads the centred coefficients of the 20 lock rows, and `switch` multiplies a
ciphertext by a lock secret, from the two halves of the rows under ok. Of these four fields, the layers of the claims
read none. -/
structure Engine extends Proof.Sign.Engine where
  (plain moved : (Fin 5 → LockSecret) → sub.R) (locks : sub.R → Fin 20 → Vec 60 ℤ) (switch : sub.R → sub.R → Fin 5 → CiphertextCoefficients → CiphertextCoefficients)
instance : Coe Engine Proof.Sign.Engine := ⟨Engine.toEngine⟩
variable (C : Caps) (E : Engine)
/-- The payloads of all rows under ok, for the secrets `x` of the rows under sk and the opening key `x'`. Used in the
proof alone. -/
def Engine.fed (x : E.main.Sec) (k : Holder) (x' : E.sub.Sec) : E.sub.R :=
  E.feed x k.s.1 + E.plain k.D + E.moved k.D * E.sub.into x'
/-- The dealer's draw for the matrix A at ρ: a key s that passes the key test, Γ and the five lock secrets, with t = A s₁
+ s₂. -/
def holder (rho : Key) (A : Mat) : PMF Holder := testedKey.bind fun s => (roundedGamma (E.centre s)).bind fun γ =>
  Lock.secrets.map fun D => ⟨⟨rho, A, high (Common.image A s)⟩, Common.image A s, s, γ, D⟩
/-- The dealer in the terms of this file: it gives the public data, the holder and the generator's seed. Used in the proof
alone. -/
def start : Prog Sign.Top (Top.Ans E) (Public E × Holder × GeneratorSeed) := do
  let rho ← sample (unif Key); let seed ← sample (unif Key)
  let A ← call (Sum.inr (.a rho)); let a ← call (Sum.inr (.main seed)); let a' ← call (Sum.inr (.sub seed))
  let k ← sample (holder E rho A); let x ← sample E.main.secret; let x' ← sample E.sub.secret
  let b ← sample (E.main.body a x (E.pay x k.s k.γ)); let b' ← sample (E.sub.body a' x' (E.fed x k x'))
  pure (⟨rho, k.T, seed, b, b'⟩, k, E.key x)
/-- The game with one ideal signer. The caller wins by a valid signature on a message whose μ is not listed. Used in the
proof alone. -/
def sign : Game (Public E) (Reply E) Output :=
  .on (Top.dist E) ((fun r => (r.1, r.2, Tries.start, ())) <$> start E) (hosting C (signing C E) (·.1.pk))
    fun o s => (signing C E s.1).forges s.1.1.pk o s.2
end Graupel.Proof.Two.Sign
