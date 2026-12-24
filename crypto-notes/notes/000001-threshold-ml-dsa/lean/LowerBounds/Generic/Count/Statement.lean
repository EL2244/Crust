import Common.Hardness
import Fips204.Statement.DerivedFixed
/-! # The verifier that counts

This file is a point of reference: it states a construction, and no lower bound.

A verifier that holds `N` public keys and accepts `T` valid signatures from distinct parties needs no threshold signer.
With `f` parties corrupt from the start, an accepted list holds at least `T - f` signatures of honest parties. If fewer
than `T - f` honest parties were asked to sign the message, one of these signatures is a forgery under one honest key. A
reduction guesses which key, answers for it from the signing oracle and makes the other keys itself, so the forger gains
at most the factor `N - f`. A party may be asked any message any number of times, so copies of a signer with no state and
with fresh coins add requests and nothing else. The bounds have content for `f < T` alone. At `f ≥ T` no forger wins the
game, though the corrupt parties can sign alone.

The claims are for every signature scheme whose algorithms call no oracle, and so for ML-DSA-65 with fixed functions in
place of the hash and of ExpandA (`World.plain`). The forger may depend on these functions in any way. At the standard the
games use the internal functions of FIPS 204 on raw strings with no context, a stronger premise than for Algorithm 2, and
the signer is the standard's own at loop bounds of `Bound.least` or more. What is left out: a random oracle, corruption during
the game, keys that corrupt parties choose themselves, copies that repeat their coins, and running time. -/
noncomputable section
namespace LowerBounds.Generic.Count
open Classical Finset Function Common
open scoped BigOperators

/-- Programs with no calls. -/
abbrev Game := Prog Empty (fun _ => Unit)
/-- Signature schemes whose algorithms call no oracle. -/
abbrev Scheme := SigScheme Empty (fun _ => Unit)

variable (Γ : Scheme) {N : ℕ}

/-! ## The game -/

/-- A forger names its corrupt parties first. It then sees all public keys and the secret keys of its parties, asks
parties for signatures, and outputs a message with at most one signature for each party. -/
structure Forger (N : ℕ) where
  corrupt : Finset (Fin N)
  run : (Fin N → Γ.PK) → (Fin N → Option Γ.SK) →
    Prog (Fin N × Bytes) (fun _ => Option Γ.Sig) (Bytes × (Fin N → Option Γ.Sig))

/-- An honest party signs the message that it is asked, and the request is logged. A corrupt party answers nothing. -/
def answer (C : Finset (Fin N)) (sk : Fin N → Γ.SK) :
    (x : Fin N × Bytes) → List (Fin N × Bytes) → Game (Option Γ.Sig × List (Fin N × Bytes))
  | (i, m), log => if i ∈ C then pure (none, log) else (·, (i, m) :: log) <$> Γ.sign (sk i) m

/-- The verifier checks each party's signature under that party's key, and accepts if at least `T` are valid. -/
def accepts (T : ℕ) (pk : Fin N → Γ.PK) (m : Bytes) (σ : Fin N → Option Γ.Sig) : Game Prop := do
  let valid ← each N fun i => (σ i).elim (pure False) (Γ.verify (pk i) m)
  pure (T ≤ #{i | valid i})

/-- The forger wins if the verifier accepts a message that fewer than `n` honest parties were asked to sign. With `f`
corrupt parties and `n = T - f`, this is the count of TS-UF-1 of Bellare, Tessaro and Zhu (ePrint 2022/833). -/
def game (T n : ℕ) (B : Forger Γ N) : Game Prop := do
  let keys ← each N fun _ => Γ.keygen
  let ((m, σ), log) ← (B.run (fun i => (keys i).1) fun i => if i ∈ B.corrupt then some (keys i).2 else none).serve
    (answer Γ B.corrupt fun i => (keys i).2) []
  pure ((← accepts Γ T (fun i => (keys i).1) m σ) ∧ #{i | i ∉ B.corrupt ∧ (i, m) ∈ log} < n)

/-! ## The reductions -/

/-- A program that asks the signing oracle. -/
abbrev Asker := Prog (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Option Γ.Sig)
/-- Work that the reduction does itself. -/
def own {α : Type} (p : Game α) : Asker Γ α := p.via fun x => x.elim
/-- The reduction's answers: a request to party `i` goes to the signing oracle, and it signs for the other honest
parties with its own keys. -/
def relay (C : Finset (Fin N)) (i : Fin N) (sk : Fin N → Γ.SK) : (x : Fin N × Bytes) → Asker Γ (Option Γ.Sig)
  | (j, m) => if j ∈ C then pure none else
      if j = i then call (R := Two (fun _ : Empty => Unit) fun _ => Option Γ.Sig) (Sum.inr m)
      else own Γ (Γ.sign (sk j) m)
/-- The reduction for party `i`: it puts the challenge key in place of that party's key, runs the forger once, and
outputs that party's signature, or `s₀` if the forger gave none. -/
def toStock (s₀ : Γ.Sig) (B : Forger Γ N) (i : Fin N) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let keys ← own Γ (each N fun _ => Γ.keygen)
  let (m, σ) ← (B.run (update (fun j => (keys j).1) i pk) fun j =>
    if j ∈ B.corrupt then some (keys j).2 else none).via (relay Γ B.corrupt i fun j => (keys j).2)
  pure (m, (σ i).getD s₀)
/-- The reduction that guesses: it draws an honest party uniformly and runs the reduction for it. -/
def guess (s₀ : Γ.Sig) (B : Forger Γ N) (h : B.corruptᶜ.Nonempty) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let i ← sample (PMF.uniformOfFinset B.corruptᶜ h)
  toStock Γ s₀ B i pk

/-! ## The claims -/

/-- The forger's chance is at most the sum, over the honest parties, of the advantages of their reductions. -/
def SumBound : Prop := ∀ (Γ : Scheme) (N T : ℕ) (s₀ : Γ.Sig) (B : Forger Γ N),
  Env.closed.Pr (game Γ T (T - #B.corrupt) B) ≤ ∑ i ∈ B.corruptᶜ, Γ.euf Env.closed (toStock Γ s₀ B i)
/-- The forger's chance is at most `N - f` times the advantage of the one reduction that guesses. -/
def GuessBound : Prop := ∀ (Γ : Scheme) (N T : ℕ) (s₀ : Γ.Sig) (B : Forger Γ N) (h : B.corruptᶜ.Nonempty),
  Env.closed.Pr (game Γ T (T - #B.corrupt) B) ≤ (N - #B.corrupt : ℕ) * Γ.euf Env.closed (guess Γ s₀ B h)
/-- The reduction for party `i` asks the signing oracle no more often than the forger asks party `i`. -/
def Asks : Prop := ∀ (Γ : Scheme) (N Q : ℕ) (s₀ : Γ.Sig) (B : Forger Γ N) (i : Fin N),
  (∀ pk sk, (B.run pk sk).Calls (fun x => decide (x.1 = i)) Q) → ∀ pk, (toStock Γ s₀ B i pk).Calls Sum.isRight Q
/-- The reduction that guesses asks the signing oracle no more often than the forger asks any one party. -/
def GuessAsks : Prop := ∀ (Γ : Scheme) (N Q : ℕ) (s₀ : Γ.Sig) (B : Forger Γ N) (h : B.corruptᶜ.Nonempty),
  (∀ i pk sk, (B.run pk sk).Calls (fun x => decide (x.1 = i)) Q) → ∀ pk, (guess Γ s₀ B h pk).Calls Sum.isRight Q
/-- The same for ML-DSA-65 on uniform draws, with the standard's public key and at most `L` passes of the signer's loop, for every function
in place of the hash and of ExpandA. -/
def Stock : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (L N T : ℕ) (s₀ : Sig)
    (B : Forger ((World.plain H expandA).mldsa false Stock.key L 55) N) (h : B.corruptᶜ.Nonempty),
  (World.plain H expandA).Pr (game _ T (T - #B.corrupt) B) ≤
    (N - #B.corrupt : ℕ) * (World.plain H expandA).euf65 false L (guess _ s₀ B h)

/-- The bound at the standard's own key generation and hedged signer, with the functions of `X` in place of SHAKE256 and
SHAKE128. -/
def Standard : Prop := ∀ (X : Fips204.Xof) (b : Fips204.Bound) (N T : ℕ) (s₀ : Bytes)
    (B : Forger (Fips204.Fixed.standardAt X b false) N) (h : B.corruptᶜ.Nonempty),
  Env.closed.Pr (game _ T (T - #B.corrupt) B) ≤
    (N - #B.corrupt : ℕ) * Fips204.Fixed.chance X b false false (guess _ s₀ B h)

end LowerBounds.Generic.Count
