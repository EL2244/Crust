import Gyre.Party.Statement.Claim
import Gyre.Band.Keyed.Statement
/-! # The party on bytes with either width of masks

The steps of `Gyre.Party.Statement.Claim` for both circuits, and the claim with wide masks on the specification's machine. It ends in
the ML-DSA-65 signer on ideal draws with all of `t` shown, the identity signatures, the KEM with its failures, and a term on ExpandA. No
lattice problem appears beside these. The term on ExpandA is a premise for a fixed function, and it is 1 for some functions.

Model: each label of cSHAKE256 is a random oracle, and `Q` counts its calls; the terms for guesses and collisions are its price. The hash
`H` of ML-DSA is a fixed function, whose calls are not counted. A win needs a key on the disk of an honest party.

Scope: one record, a fixed set of at most `f < T / 2` corrupt parties of at most 128, classical calls of the hash, and messages excused as in
`Gyre.Party.Statement.Claim`. All parties use one width for the whole game: a job names no width, so a run that mixes widths under the same keys is outside, and the member's
refusal of a share of the other width never fires.
No claim counts time, the requests to the identity signers or the decapsulations. `Gyre.Party.Statement.WideMore` counts the signing
requests and goes on to `t₁` alone, to FIPS 204 as written and to a uniform ExpandA.

Names: `NG` bounds the key generations and `N` the signing attempts of a win, `Q` the calls of the hash, `a` the other moves, `F` the
bytes and `G` the frames as `Bounded` counts them, and `L` the signer's loop. -/
noncomputable section
namespace Gyre.Party.Bridge
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators
open Gyre.Keyed (chance)

/-- The circuit of a width. -/
def suiteOf (wide : Bool) : Suite := if wide then Band.Engine.band else Engine.gyre
/-- The rows of a dealing are those of the code. -/
def CodedFor (wide : Bool) (p : Setup) : Prop := (∀ m, p.used none m = (2944 + 11544) ⌈/⌉ (p.T - p.f)) ∧
  (∀ B m, p.used (some B) m = (2944 + B * (suiteOf wide).len) ⌈/⌉ (m - p.f)) ∧
  ∀ B ≤ 64, ∀ m, p.T ≤ m → m ≤ p.T + p.f → p.used none m ≤ p.rows ∧ p.used (some B) m ≤ p.rows
/-- `Translates` for a width. -/
def TranslatesFor (wide : Bool) : Prop := ∀ (p : Setup) κ H E Ends (𝒜 : Party.Adversary) (NG N Q a F G : ℕ), p.Ok → CodedFor wide p → Sizes κ →
  Bounded 𝒜 Q a F G → Drawn.game (p := p) κ H E Ends wide NG N 𝒜 ≤
    chance p.C False (Gyre.Keyed.Typed.client enc (mat E) (suiteOf wide) H E NG N (translator κ wide H E Ends 𝒜)) + twins (callsOf p Q a F)
/-- `Counts` for a width. -/
def CountsFor (wide : Bool) : Prop := ∀ (p : Setup) κ H E Ends (𝒜 : Party.Adversary) (Q a F G : ℕ), p.Ok → Bounded 𝒜 Q a F G →
  Gyre.Keyed.Typed.Counted enc (mat E) (suiteOf wide) H E (translator (p := p) κ wide H E Ends 𝒜) (callsOf p Q a F) (movesOf p a G) ∧
  ∀ keys, (inner (p := p) κ wide H E Ends 𝒜 keys).Calls Sum.isRight (callsOf p Q a F)
/-- The premises of the claim on bytes, with the rows for wide masks. -/
def WidePremises (p : Setup) (κ : Fixed) (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes) (𝒜 : Party.Adversary) (Q a F G L : ℕ) : Prop :=
  Function.Injective enc₀ ∧ p.Ok ∧ CodedFor true p ∧ 2 ≤ p.T ∧ p.rows ≤ 2 ^ 24 ∧ Sizes κ ∧ Bounded 𝒜 Q a F G ∧ a < 2 ^ 64 ∧
    callsOf p Q a F ≤ 2 ^ 250 ∧ movesOf p a G ≤ 2 ^ 250 ∧ 6 ≤ L
/-- The bound with wide masks. `S` is the simulator over the extractor over the translator, and its forger is `toStock` over
`toBand`. As written, these reductions draw `2 ^ 25` values for each call of a stream, and `toBand` draws
`procs (rows + 16) (f + 1)` values at the start. `toStock` simulates about `L` passes for each attempt in the mean, and `208 L ^ 2` at most. No premise ties `procs` to `a`. -/
def wideBound (p : Setup) (κ : Fixed) (H : Bytes → Out) (E : Rho → Mat) (Ends : Rho → Prop) (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes)
    (𝒜 : Party.Adversary) (NG N Q a F G L : ℕ) : ℝ :=
  let 𝒯 := translator κ true H E Ends 𝒜; let W := World.plain H E
  let S := Gyre.Keyed.simulator enc₀ Band.Engine.band H E (Gyre.Keyed.Typed.extractor enc (mat E) Band.Engine.band H E 𝒯)
  ∑ g ∈ range NG, W.euf65 true L (Band.toStock W L (Band.Engine.toBand H E g N S)) +
    NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Common.Regularity.fine (E rho)))) + N / 2 ^ 299) +
    Band.Keyed.primitives p (Gyre.Keyed.Typed.client enc (mat E) Band.Engine.band H E NG N 𝒯) +
    Band.Keyed.oracle p (callsOf p Q a F) (movesOf p a G) + twins (callsOf p Q a F) + Drawn.guessed p Q a
/-- The party on bytes with wide masks is unforgeable: the chance of a forgery is at most `wideBound`. -/
def WideUnforgeable : Prop := ∀ (p : Setup) κ H E Ends (enc₀ : Gyre.Keyed.Text p (prims κ).bare → Bytes) (𝒜 : Party.Adversary)
  (NG N Q a F G L : ℕ), WidePremises p κ enc₀ 𝒜 Q a F G L →
  Party.game p κ (fun g => machine (Party.oracles κ g) H E Ends true) H E NG N 𝒜 ≤ wideBound p κ H E Ends enc₀ 𝒜 NG N Q a F G L
end Gyre.Party.Bridge
