import GyreHelped.Links.Statement.Simulator
/-! # The key that honest parties hold, on real links

The game on links (`GyreHelped.Links.game`) reads the key of a run at 0 through the points of fixed honest helpers
(`State.keyOf`). No party computes it so. A party holds the `ρ` and `t` that reached it through the coordinator and passed its tests
of MACs. This file ties the two.

**Holding a key.** An honest party *holds* `(ρ, t)` for a run in three ways: a helper has opened them as its two sealed lists after
the test of form, a helper keeps them once its key generation has passed, or a holder stores them and signs under them. Only
honest parties have processes and stored keys in the game, since a corrupt party never passes the links' first step. (A helper
that keeps a key has opened it, so the second way is named for the reader alone.) A play *strays* if some honest party holds a
key of a run that does not count, or another key than the one that the game reads, or if a helper has opened such a `ρ` before `t`.
So in a play that does not stray, the honest parties that hold a key of a run agree on `ρ` and `t`.

**The claims.** `OneKey`: a play strays with chance at most the terms for links. `HeldLinked`, `HeldUnforgeable` and `HeldUnforgeable65`:
let the adversary win with a forgery under the key that the game reads or under any key that an honest party holds for the run, or
with a play that strays. The bounds of `Linked`, `Unforgeable` and `Unforgeable65` still hold, with no new term. This wider rule is met
exactly when the rule of the game on links is met or the play strays (`Wider`), so what is new is `OneKey`, with no second copy of
its terms.

**Cost.** The simulator and the forgers and solvers built on it are the same programs, so `Asks` counts their signatures. The
distinguishers of the KEM run the parties as before and read the new rule at the end, and `EndsDecapsulate` counts their
decapsulations. As written they draw whole tables, as the head of `GyreHelped.Links.Statement.Simulator` says under Cost, and
the rule ranges over all names of runs, keys and views. `GyreHelped.Links.Statement.Lazy` states the bounds for solvers
that draw by the names in use, and end on this rule written over the lists of the last state.

**Limits.** The model is that of `GyreHelped.Links.Statement.Real`: static corruption, one committee, no copy or restart, and classical
calls. The claims speak of `ρ` and `t` alone, and not of the name of the key or of the shares. They do not say that any party ends
key generation, or how a verifier learns the key. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)

/-- An honest party holds `pk = (ρ, t)` for run `r`: a helper opened it, a helper keeps it, or a holder stores it. -/
def State.Holds (s : State p L) (r : Run p) (pk : Rho × Vec 6 Fq) : Prop :=
  (∃ a x V f pr pt, s.keyProc (.inl a) r = some x ∧ V ++ [.listed f, .sealed pr, .sealed pt] <+: x.core.view ∧
      pk = (Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt)) ∨
    (∃ a, ∃ k ∈ s.helperKey expandA sl a r, pk = (k.2.rho, k.2.t)) ∨ ∃ i, ∃ k ∈ s.holderKey expandA sl i r, pk = k.2.2
/-- Run `r` counts, and `pk` is the key that the game on links reads for it. -/
def State.Counts (s : State p L) (r : Run p) (pk : Rho × Vec 6 Fq) : Prop :=
  r ∈ s.born ∧ ((pk.1, expandA pk.1), pk.2) = s.keyOf expandA r
/-- An honest helper has opened `rho` for run `r`, as its first sealed list after the test of form. -/
def State.Opened (s : State p L) (r : Run p) (rho : Rho) : Prop :=
  ∃ a x V f pr, s.keyProc (.inl a) r = some x ∧ V ++ [.listed f, .sealed pr] <+: x.core.view ∧ rho = Key.rhoOf (Key.atZero 32 pr)
/-- Some honest party holds a key, or has opened a `ρ`, of a run that does not count, or another one than the game reads. -/
def State.Strays (s : State p L) : Prop :=
  (∃ r pk, s.Holds expandA sl r pk ∧ ¬ s.Counts expandA r pk) ∨
    ∃ r rho, s.Opened r rho ∧ ¬ (r ∈ s.born ∧ rho = (s.keyOf expandA r).1.1)
/-- The stock verifier accepts under `pk`. It draws nothing, so the chance is 0 or 1. -/
def Verifies (pk : Rho × Vec 6 Fq) (m : Bytes) (σ : Sig) : Prop :=
  Env.closed.Pr (accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (PK.of (pk.1, expandA pk.1) pk.2) m σ) = 1
/-- The wider rule for winning: a forgery under the key that counts or under a key that an honest party holds, within the caps
of the game on links, or a play that strays. -/
def HeldWins (count n : ℕ) (y : Run p × Bytes × Sig) (s : State p L) : Prop :=
  (∃ pk, (s.Counts expandA y.1 pk ∨ s.Holds expandA sl y.1 pk) ∧ Verifies H expandA pk y.2.1 y.2.2) ∧ ¬ s.Signed y.1 y.2.1 ∧
      s.born.length ≤ count ∧ (∀ r ∈ s.born, #(s.lanes r) ≤ n) ∨
    s.Strays expandA sl
/-- The play of the game on links, ended by the rule `φ` on the adversary's output and the parties' last state. -/
def ends (cap : ℕ) (φ : Run p × Bytes × Sig → State p L → Prop) (𝒜 : Adversary p L κ) : (net p L).Client κ := fun keys =>
  (fun y => φ y.1 y.2) <$> aside In.law ((served cap H expandA sl 𝒜 keys).via wired)

/-- **What the wider rule adds.** The game on links is a play ended by some rule, and the wider rule is that rule or a stray. -/
def Wider : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (count n : ℕ),
  ∃ φ : Run p × Bytes × Sig → State p L → Prop,
    (∀ (κ : Capsule Key) (cap : ℕ) (𝒜 : Adversary p L κ), game cap H expandA sl count n 𝒜 = ends H expandA sl cap φ 𝒜) ∧
    ∀ y s, HeldWins H expandA sl count n y s ↔ φ y s ∨ s.Strays expandA sl
/-- **One key on real links.** A play strays with chance at most the design's terms for links. -/
def OneKey : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ), p.Ok → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
  let B := Net.onKem cap.runs (ends H expandA sl cap.n (fun _ s => s.Strays expandA sl) 𝒜)
  Kem.chance (net p L).host false B ≤ terms B Q Nn
/-- **The bound of `Linked` under the wider rule.** -/
def HeldLinked : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (count n Q Nn Qc QG Qb Rk : ℕ), p.Ok →
    Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
  let B := Net.onKem cap.runs (ends H expandA sl cap.n (HeldWins H expandA sl count n) 𝒜)
  Kem.chance (net p L).host false B ≤
    (Layer.W H expandA).Pr (Engine.game H expandA sl count n (simulator cap H expandA sl 𝒜)) + terms B Q Nn

section Joined
open Common.Regularity
/-- **The bound of `Unforgeable` under the wider rule.** -/
def HeldUnforgeable : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let B := Net.onKem cap.runs (ends H expandA sl cap.n (HeldWins H expandA sl count n) 𝒜)
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false B ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H expandA true (B₁ g) τ) -
        W.mlwe maskKey (Online.lieTest H expandA false (B₁ g) τ) + W.mlwe maskKey (prep.test H expandA passes (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms B Q Nn
/-- **The bound of `Unforgeable65` under the wider rule.** -/
def HeldUnforgeable65 : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let B := Net.onKem cap.runs (ends H expandA sl cap.n (HeldWins H expandA sl count n) 𝒜)
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false B ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms B Q Nn
end Joined
/-- **Decapsulations asked for**, under any rule at the end: against an adversary that makes at most `a` moves `second` and
`third`, each distinguisher of the KEM asks for at most `(M + N) a` decapsulations. -/
def EndsDecapsulate : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (φ : Run p × Bytes × Sig → State p L → Prop) (a : ℕ),
    (∀ keys, (𝒜 keys).Calls (fun | .second .. | .third .. => true | _ => false) a) →
  ∀ m w, (Kem.opener (net p L).host (Net.onKem cap.runs (ends H expandA sl cap.n φ 𝒜)) m w).Calls Sum.isRight ((p.M + p.N) * a)
end GyreHelped.Links
