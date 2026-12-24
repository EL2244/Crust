import LowerBounds.Common.Entropy
import LowerBounds.Copies.Statement.Robust
/-!
# New voters whose dealing fails

A dealt seed needs a dealing among the voters of each new committee, before their epoch. This file bounds three ways to
go on when that dealing fails: keep the old voters, deal earlier, or let the dealing survive a restart. What dealing
earlier costs in storage is in `Statement/Lasting.lean` and `Statement/Linear.lean`.
-/
noncomputable section
namespace LowerBounds.Votes.Voters
open Classical Finset Common LowerBounds.Entropy LowerBounds.Copies
open scoped ENNReal Polynomial

/-! ## Keeping the old voters -/

/-- A change of committee, just after the last block of an epoch. `faulty` are the faulty voters of the old committee,
and `cheaters` are the joiners that have cheated. Silent joiners may be honest and unheard, so they count as no fault. -/
structure Change (P : Type) [DecidableEq P] where
  old : Finset P
  new : Finset P
  faulty : Finset P
  cheaters : Finset P
  faulty_old : faulty ⊆ old
  cheaters_join : cheaters ⊆ new \ old

/-- The faults among the new committee once the old voters `stop` have stopped. The bound on faults follows the new
committee, which would sit without the rule, so a party that leaves may stop at no cost. -/
def Change.faults {P : Type} [DecidableEq P] (c : Change P) (stop : Finset P) : Finset P :=
  c.cheaters ∪ (c.faulty ∪ stop) ∩ c.new

/-- A committee that bears `f` faults needs all but `f` of its voters, and has no quorum once more have stopped. -/
def Halts {P : Type} [DecidableEq P] (committee stop : Finset P) (f : ℕ) : Prop := #(committee \ stop) + f < #committee

/-- **Keeping the old voters can halt the chain.** Let the old committee bear `f₀` faults and the new one `f`, in a run within
that bound. Some old voters can stop, so that the old committee has no quorum while the new one stays within `f` faults,
exactly when the leavers and `f` together pass `f₀` and the cheaters. At `f = f₀` with no cheater, one leaver suffices. -/
def ClaimKeep : Prop :=
  ∀ (P : Type) [DecidableEq P] (c : Change P) (f₀ f : ℕ), f₀ < #c.old → #(c.faults ∅) ≤ f →
    ((∃ stop ⊆ c.old, Halts c.old stop f₀ ∧ #(c.faults stop) ≤ f) ↔ f₀ + #c.cheaters < #(c.old \ c.new) + f)

/-! ## Dealing earlier -/

/-- **A late voter adds nothing.** The point `p.1` holds the dealing and the coins of all other parties, and it fixes the
seed. The late voter's coins `p.2` are independent of it. The public data and the other votes, `seen`, read these coins only
through its public key, since it neither gets nor deals a value. Its vote may read all this and its coins. Then the seed
has the same entropy with this vote as without it. So if a certificate fixes the seed, its other votes do. The claim is
for one message; that later votes of the party add nothing either needs an induction over views, which the proof of Proposition 6 in
`proofs/lower-bounds/votes.md` gives if all that the voter sends or receives is public and the other votes read nothing that it sends from its vote on. -/
def ClaimLate : Prop :=
  ∀ (Ω C K Y Z S : Type) [Fintype Ω] [Fintype C] (w : Ω → ℝ) (w' : C → ℝ) (key : C → K) (seed : Ω → S)
    (seen : Ω → K → Y) (vote : Y → C → Z), IsProb w → IsProb w' →
    let known (p : Ω × C) : K × Y := (key p.2, seen p.1 (key p.2))
    Hc (fun p => w p.1 * w' p.2) (fun p => seed p.1) (fun p => (known p, vote (known p).2 p.2)) =
      Hc (fun p => w p.1 * w' p.2) (fun p => seed p.1) known

/-- Party `i` holds the value at `α i` of a polynomial of degree below `D`. The parties `Q` open its value at 0. -/
def Opens {F P : Type} [Field F] (α : P → F) (D : ℕ) (Q : Finset P) : Prop :=
  ∀ g g' : F[X], g.degree < D → g'.degree < D → (∀ i ∈ Q, g.eval (α i) = g'.eval (α i)) → g.eval 0 = g'.eval 0

/-- **Each corrupt leaver saves one vote.** Let old voters and joiners hold one point each of one polynomial. If one
certificate of `T` points opens the seed, so do the points of `c` leavers with those of any `T - c` voters. Leavers and
voters are names here: the claim says that opening depends on the number of points alone. -/
def ClaimLeavers : Prop :=
  ∀ (F P : Type) [Field F] [DecidableEq P] (α : P → F) (D : ℕ) (cert leavers voters : Finset P),
    Function.Injective α → (∀ i, α i ≠ 0) → Opens α D cert → Disjoint leavers voters → #leavers + #voters = #cert →
    Opens α D (leavers ∪ voters)

/-! ## Surviving a restart

Each party deals a pad `x` and a mask `r`. The chain's log decides which dealings count, and once the decision is held a
shared coin `Δ` and the check values `r + Δ x` are opened. The network is that of `LowerBounds.Copies`: the attacker is the corrupt
parties, the network and the log, and it may start a process from an honest party's disk while the old process lives
on. Coins lie in a ring `R` that acts on the pads, such as a field or a ring of matrices.

From `LowerBounds.Copies`: `running D A b` is the set of processes on branch `b` when the parties `D` run from a copy of their disk
and the parties `A` are silent; `Prepared.sets U U'` puts the processes `U` and `U'` in two worlds that do not hear each other;
`alone` plays one world and silences the rest, and `merged` plays all worlds at once. -/

/-- A dealing at the moment when the log forks. The point `ω` fixes the states, the corrupt parties' record, and the pads
and masks of the parties `early`, which have dealt by then. `G` is the set of honest parties, and the process `.inr b` holds
what is fresh on the branch `b` of the log. `read` finds the decision that is held on a branch, if there is one, in what
its world has heard. A decision shows a coin and check values. `opens d Q x` computes its seeds from pads `x` of `Q`. -/
structure Dealing (Ω K G St In Out R M P Dec S : Type) where
  start : PMF Ω
  net : Net (Lives G) St In Out
  first : Ω → Lives G → St
  record : Ω → K
  pad : Ω → P → M
  mask : Ω → P → M
  early : Finset P
  read : K → Bool → List (Option Out) → Option Dec
  coin : Dec → R
  check : Dec → P → M
  seed : Ω → Dec → S
  opens : Dec → (Q : Finset P) → (Q → M) → S

namespace Dealing
variable {Ω K G St In Out R M P Dec S : Type} [Ring R] [AddCommGroup M] [Module R M]
  (E : Dealing Ω K G St In Out R M P Dec S) (quiet : In) (n : ℕ)

/-- The decision `d` is on the masks of the early parties: it shows `r + Δ x` for each, and any `T` of their pads give its seeds. -/
def Fits (T : ℕ) (ω : Ω) (d : Dec) : Prop :=
  (∀ k ∈ E.early, E.check d k = E.mask ω k + E.coin d • E.pad ω k) ∧
    ∀ Q ⊆ E.early, #Q = T → E.opens d Q (fun k => E.pad ω k) = E.seed ω d

/-- The decision that is held on the branch `b` after `n` steps, when only the processes `U` run and the corrupt side
plays `β`. -/
def held (U : Set (Lives G)) (β : K → List (Option Out) → In) (b : Bool) (ω : Ω) : PMF (Option Dec) :=
  (E.net.run ((Prepared.sets U ∅).alone E.net.who (fun _ => β (E.record ω)) quiet (.inr b)) n (E.first ω, [])).map
    fun x => E.read (E.record ω) b ((Prepared.sets U ∅).heard E.net.who (.inr b) x.2)

/-- This run ends on a decision with chance at least `φ ω`, and only on decisions that fit. -/
def Ends (U : Set (Lives G)) (β : K → List (Option Out) → In) (b : Bool) (T : ℕ) (φ : Ω → ℝ≥0∞) : Prop :=
  ∀ ω, φ ω ≤ (E.held quiet n U β b ω).toOuterMeasure {d | d.isSome} ∧
    ∀ d, some d ∈ (E.held quiet n U β b ω).support → E.Fits T ω d

/-- The attacker's pads: the difference of two check values, divided by the difference of the coins. -/
def guess (d d' : Dec) (k : P) : M := Ring.inverse (E.coin d - E.coin d') • (E.check d k - E.check d' k)

/-- The attacker plays `β` with the processes `U` on one branch and `β'` with `U'` on the other, at once. This is the chance that
both decisions are held and that the guessed pads of `Q` give the seeds of both. No vote is read. -/
def win (U U' : Set (Lives G)) (β β' : K → List (Option Out) → In) (Q : Finset P) : ℝ≥0∞ := mean E.start fun ω =>
  let π := Prepared.sets U U'
  (E.net.run (π.merged E.net.who fun w => if w = some false then β (E.record ω) else β' (E.record ω)) n
    (E.first ω, [])).toOuterMeasure {x | ∃ d d',
      E.read (E.record ω) false (π.heard E.net.who (.inr false) x.2) = some d ∧
      E.read (E.record ω) true (π.heard E.net.who (.inr true) x.2) = some d' ∧
      E.opens d Q (fun k => E.guess d d' k) = E.seed ω d ∧ E.opens d' Q (fun k => E.guess d d' k) = E.seed ω d'}

/-- The chance that independent lone runs end on coins whose difference has no inverse. In a field these are equal
coins. One party that deals late, so that one decision alone counts its part of the coin, is meant to keep it small. -/
def clash (U U' : Set (Lives G)) (β β' : K → List (Option Out) → In) : ℝ≥0∞ := mean E.start fun ω =>
  (both (E.held quiet n U β false ω) (E.held quiet n U' β' true ω)).toOuterMeasure
    {r | ∃ d d', r = (some d, some d') ∧ ¬ IsUnit (E.coin d - E.coin d')}
end Dealing

/-- **A dealing that survives a restart opens on a fork.** Suppose that the dealing ends on the same masks, with chance at least `φ ω` for one function `φ` of
mean `p`, whenever at most one honest party has restarted and at most `f` are silent, and that any `T` early pads give the seeds.
Let at least `T` parties have dealt early. Take one branch on which the parties `A` are silent and the party `D` runs from a copy of its disk, and another on which `A'`
are silent, each set of at most `f` parties, such that no process runs on both. Then the attacker gets two decisions held and all seeds opened with chance
`p²`, less the chance of a clash of coins, for every such choice. With at most `2f + 1` honest parties, as at `N = 3f + 1`,
such branches exist for any two honest parties `x ≠ y` with `D = {x}`, `y` silent on the first branch alone. The toy of
`Witness/Voters.lean`, whose coin holds an invertible part of `y` exactly when `y` has run, then has no clash. That the decisions then read
different coins is the step that makes this an attack; Lean shows it for that dealing alone, and proofs/lower-bounds/votes.md, after Theorem 8, bounds the
chance of a clash for coins that sum one uniform part of each counted dealing. -/
def ClaimRestart : Prop :=
  ∀ (Ω K G St In Out R M P Dec S : Type) [Fintype G] [Ring R] [AddCommGroup M] [Module R M]
    (E : Dealing Ω K G St In Out R M P Dec S) (β : Finset G → Finset G → Bool → K → List (Option Out) → In) (quiet : In)
    (n f T : ℕ) (φ : Ω → ℝ≥0∞),
    (∀ D A b, #D ≤ 1 → #A ≤ f → E.Ends quiet n (running D A b) (β D A b) b T φ) →
    (∀ D A A' Q, #D ≤ 1 → #A ≤ f → #A' ≤ f → Disjoint (running D A false) (running ∅ A' true) → Q ⊆ E.early → #Q = T →
      mean E.start φ ^ 2 ≤ E.win n (running D A false) (running ∅ A' true) (β D A false) (β ∅ A' true) Q +
        E.clash quiet n (running D A false) (running ∅ A' true) (β D A false) (β ∅ A' true)) ∧
    (Fintype.card G ≤ 2 * f + 1 → ∀ x y : G, x ≠ y → ∃ A A' : Finset G, y ∈ A ∧ y ∉ A' ∧ #A ≤ f ∧ #A' ≤ f ∧
      Disjoint (running {x} A false) (running ∅ A' true))

end LowerBounds.Votes.Voters
