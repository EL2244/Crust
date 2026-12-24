import Sylvanite.Spec.Final.Model
/-!
The calls of the public API on byte strings. Each call returns what it leaks, in `Leak`, and its
result; `none` is an error, and which error is part of the leakage.
-/
namespace Sylvanite.Final

structure Scheme (Q : Type) (R : Q → Type) (Leak : Type) where
  /-- A loaded secret key, a key that a client may blind under, and a client's session. -/
  (SK CK St : Type)
  /-- Inputs and outputs per request. -/
  nOut : ℕ
  /-- The law of an ideal output. -/
  out : PMF Bytes
  /-- A seed from the system generator. -/
  seed : PMF Bytes
  /-- A master secret, and the seed derived from it under a label. -/
  master : PMF Bytes
  derive : (master label : Bytes) → Comp Q R Bytes
  /-- The secret key and the public key of a seed. -/
  keyGen : (seed : Bytes) → Comp Q R (Leak × Option (SK × Bytes))
  /-- The encoded secret key, and the key reference. -/
  (secret ref : SK → Bytes)
  blindEval : SK → (tag req : Bytes) → Comp Q R (Leak × Option Bytes)
  evaluate : SK → (tag input : Bytes) → Comp Q R (Leak × Option Bytes)
  /-- Whether `out` is the output, as a holder of the evaluation key decides it. -/
  verify : SK → (tag input out : Bytes) → Comp Q R (Leak × Bool)
  /-- The calls on a stored key: loading it, computing the public key
  again, exporting and loading the evaluation key. It returns the public key. -/
  upkeep : SK → Comp Q R (Leak × Option Bytes)
  /-- Requests with the same image count once. -/
  reqId : Bytes → Bytes
  /-- Checks the key's proof and, if given, its reference. -/
  validate : (pk : Bytes) → (ref : Option Bytes) → Comp Q R (Leak × Option CK)
  /-- The form of a public key that is stored, and its loader, which checks no proof. -/
  shorten : (pk : Bytes) → Comp Q R (Option Bytes)
  stored : (short ref : Bytes) → Comp Q R (Leak × Option CK)
  cref : CK → Bytes
  /-- Draws its own randomness. -/
  blind : CK → (tag : Bytes) → (inputs : List Bytes) → Comp Q R (Leak × Option (Bytes × St))
  /-- Also returns the session as the call leaves it. The games repeat the call when asked; it is
  the scheme that refuses a second use. -/
  finalize : St → (resp : Bytes) → Comp Q R ((Leak × Option (List Bytes)) × St)
  /-- The function that a public key defines under its reference. No party computes it. -/
  fn : (pk ref tag input : Bytes) → Comp Q R (Option Bytes)

/-- Under `H`, the function that a generated key defines is the one that the server evaluates. -/
def Scheme.Consistent {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop :=
  ∀ s ∈ S.seed.support, ∀ l sk pk, (l, some (sk, pk)) ∈ ((S.keyGen s).eval H).support → ∀ t x,
    (S.fn pk (S.ref sk) t x).eval H = ((S.evaluate sk t x).eval H).map Prod.snd

/-- Under `H`, the test of an output compares it with the direct evaluation. -/
def Scheme.Verifies {Q R Leak} (S : Scheme Q R Leak) (H : ∀ q, R q) : Prop :=
  ∀ sk t x y, ((S.verify sk t x y).eval H).map Prod.snd =
    ((S.evaluate sk t x).eval H).map fun o => decide (o.2 = some y)

/-- All the programs return `true`. -/
def every {Q R} : List (Comp Q R Bool) → Comp Q R Bool
  | [] => pure true
  | c :: cs => do let b ← c; let r ← every cs; pure (b && r)

/-- Input lengths are public, so the two sides of a challenge must agree on them. -/
def SameLengths (x₀ x₁ : List Bytes) : Prop := x₀.map List.length = x₁.map List.length
instance (x₀ x₁) : Decidable (SameLengths x₀ x₁) := inferInstanceAs (Decidable (_ = _))

end Sylvanite.Final
