import Gyre.Records.Statement.Standard
/-! # Real links with resharing: a move keeps the key

This is the claim `Keeps` of `Gyre.Reshare` for the parties on real links. In `Gyre.Records.Statement`, `Real` has the game, the model and the two tests
that no party can make, one of which stands for the premise on the callers. `Simulator` has the limits of the claims, `Fair` and `linkTerms`, and
`Standard` has `oracleTerms`. The event speaks of keys with a name that more than `f` honest parties store. Their shares then fix the secret, so
linear algebra on the stored shares decides the event, as the distinguishers in `linkTerms` must. The claim does not say that a newcomer stores a share.

The event can occur. On the real service, forged signatures on gifts make newcomers store any values under a name that no party made, and
`linkTerms` pays for such a forgery. `Gyre.Records.Witness.Keeps` has that run for any circuit, and a run of honest parties after which more than `f` of
them store a moved name. `Gyre.Band.Records.Witness.Keeps` has the second run with wide masks. -/
noncomputable section
namespace Gyre.Records
open Common Classical
open Finset hiding image
open Gyre.Engine (Setup Suite Poly)
open Gyre.Reshare (Short)
variable {p : Setup} {π : Primitives}

/-- More than `f` honest parties store a fit name, and no short key of its public key has an `s₁` that is the secret of the shares under all fit names
with the same root. -/
def State.Loses (E : Rho → Mat) (s : State p π) : Prop := ∃ a : Label p π, a.bare.Fit ∧ a.record.com.f < #{j | (s.stored j a).isSome} ∧
  ¬ ∃ key : Pair, Short key ∧ a.bare.key.2 = image (E a.bare.key.1) key ∧ ∀ b : Label p π, b.bare.Fit → b.root = a.root →
    ∃ P : Fin (5 * 256) → Poly p, ∀ k, b.record.com.cut (P k) = P k ∧ P k 0 = modq key.1 k ∧
      ∀ j v, (j, b, v) ∈ s.disk → v k = b.record.com.at (P k) j
/-- The parties and the adversary as one client of the service, which tests the last state. -/
def watched (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (φ : State p π → Prop) (𝒜 : Adversary p π) :
    Client p.N π := fun keys => (fun r => φ r.2) <$> aside In.law ((𝒜 keys).serve (answer enc Γ H E) ⟨[], [], [], []⟩)
/-- Key generation and resharing keep the key, up to the terms of the primitives and of the oracle. -/
def KeepsKey (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Adversary p π)
  (Q a : ℕ), Fair p π enc 𝒜 Q a →
  let B := watched enc Γ H E (State.Loses E) 𝒜
  chance p.C False B ≤ linkTerms B + oracleTerms p π Q a
end Gyre.Records
