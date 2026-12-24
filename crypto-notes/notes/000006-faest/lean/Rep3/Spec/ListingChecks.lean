import Rep3.Spec.Completeness
import Rep3.Spec.Plans
import Rep3.Spec.ListingStatement
import Rep3.Spec.KeyGenListing
/-!
# The checks of the listings

The gates of the implemented check fit the products of the listings, and step V1 stops an honest run with probability about `2^-64` for
each check. The proofs are in `Rep3/EndToEnd/ListingChecks.lean`.
-/
namespace Faest.Rep3.Three
open Prog hiding pure bind

/-- The products of `N` have the numbers `place 0`, `place 1`, … among `ps`. Then one gate of kind `k` records them all. -/
def FitsGate (N : Netlist) (k : Kind) : Prop := ∀ (ps : List Product) (place : Nat → Nat),
  (∀ n, n < N.length → ps[place n]? = N[n]?.map fun g => g.2.product g.1) →
  ∃ e : Recorded, e.Of ps k ∧ ∀ n, n < N.length → ∃ r < k.relations.length, place n ∈ (e.terms r).map (·.2)

/-- The S-box in four rounds is an inversion gate, and a row of `χ` is a `χ` gate. -/
def GatesFit : Prop := (∀ t x stage i, FitsGate ((Sbox.direct t x).run stage i).2 .inversion) ∧
  ∀ t y z A stage i, FitsGate ((Keccak.chiCircuit t (tab 5 (Keccak.index · y z)) A).run stage i).2 .chi

/-- The first toss of a check of `n` products has at most `2n + 13` entries. -/
def Settings.Short (S : Settings) : Prop := ∀ before, (S.plan before).vars ≤ 2 * (unchecked before).length + 13

/-- This holds for the simple plan, and for the implemented plan if it has at most two blocks for each product, as one with a gate for each
small product has. -/
def ShortPlans : Prop := plainSettings.Short ∧ (∀ (T : Transcript) ps, T.Records ps → T.plan.vars ≤ T.blocks + 13) ∧
  ∀ ps, ∃ T : Transcript, T.Records ps ∧ T.blocks ≤ 2 * ps.length ∧ ∀ t ∈ T.large, isSmall ps t = false

/-- The conclusion of `RarelyStops`, for one listing with any valid and short settings. -/
def StopsAtMost (L : Listing) (P : Program) (w : Nat) : Prop := ∀ (S : Settings) B ident, S.Short → Choice.Valid ⟨L, S⟩ P B →
  ∃ n, ∀ input h, Fair ident input n h → ∀ (E : Setting) i, E.corrupt = none →
    Prog.prob ((bits B).bind fun σ => .pure ((E.real (protocol P.inputs fun _ => ⟨L, S⟩) σ.getLsbD h).status i matches .stopped)) ≤
      (w : Rat) / 2 ^ 128

def checkCount (l : List Instr) : Nat := l.countP (· matches .check)

/-- The schedule of `N` has no more products than `N`, and at most `c` early checks among them. -/
def Early (sched : Scheduler) (N : Netlist) (c : Nat) : Prop := (products (sched N)).length ≤ N.length ∧ checkCount (sched N) ≤ c

/-- Presigning has one check with option O2 and otherwise two, besides the early checks: `c` before the key check is opened, `d` after. -/
def PresignRarelyStops : Prop := ForAllPresigners fun P => ∀ c d : Nat,
  (∀ ivpre, Early P.sched ((P.circuit ivpre).run 0 0).2 c) → (∀ a, Early P.sched ((P.timesKeys a).run 1 0).2 d) →
  StopsAtMost P.listing (presignProgram _ P.H P.pk P.batch)
    ((c + if P.batch.early then 1 else d + 2) * (2 ^ 64 + 2 ^ 44 * (P.batch.size + 1)))

/-- Key generation has one check for each candidate, and two more. Its circuits, single products and the one-way function, are too small for
early checks. -/
def KeyGenRarelyStops : Prop := ∀ (s : ParamSet) (T : Tables s.params) (sk : Bool) (sched : Scheduler) (plan : List Stretch) (retries : Nat),
  s.params.lam = 128 → (plan.map Stretch.depth).sum = 10 →
  (∀ N : Netlist, N.length ≤ 1 → Early sched N 0) → (∀ stage x k, Early sched ((owfCircuit s T sk plan 0 x k).run stage 0).2 0) →
    StopsAtMost (keyGenListing s T sk sched plan retries) (keyGenProgram (faest s T sk) retries) ((retries + 3) * (2 ^ 64 + 2 ^ 24))

end Faest.Rep3.Three
