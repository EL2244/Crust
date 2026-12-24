import Gyre.Party.Many.Statement.Counter
import Gyre.Party.Many.Statement.More
/-! # The party on bytes with many records, under a cap for each process

The claims of `Claim` and `More`, with the same games and bounds. The premise of under `2 ^ 64` moves in all gives way to `Spread`: each process gets fewer
than `2 ^ 64` deliveries. The count `a` of all moves beside the hash is then capped only through `callsOf` and `movesOf`. At 17 of 25 a signature takes under `2 ^ 9`
moves, so `2 ^ 74` moves carry `2 ^ 64` signatures (counted outside Lean). The counted requests of the solvers for identity keys and for the KEM grow with `a`, and
pass `2 ^ 64` there. -/
noncomputable section
namespace Gyre.Party.Many.Each
open Common Classical
open Finset hiding image
open Gyre.Engine (Setup)
open Gyre.Records (Text)
open Gyre.Reshare (luck)
open Gyre.Party.Bridge (Sizes twins)
open Fips204 (matrixOf)
open scoped BigOperators

/-- `Many.Premises`, with `Spread` in the place of `a < 2 ^ 64`. -/
def Premises (wide : Bool) (p : Setup) (κ : Fixed) (K : ℕ) (dec : Decoder) (enc₀ : Text p (primitives p κ K).bare → Bytes) (𝒜 : Adversary p)
    (Q a F G L : ℕ) : Prop :=
  enc₀.Injective ∧ Coded wide p ∧ p.N ≤ 2 ^ 20 ∧ p.rows ≤ 2 ^ 24 ∧ K ≤ 2 ^ 40 ∧ Sizes κ ∧ Decoder.Good dec ∧ Bounded 𝒜 Q a F G ∧ Spread 𝒜 ∧
    callsOf p Q a F ≤ 2 ^ 250 ∧ movesOf a G ≤ 2 ^ 250 ∧ 6 ≤ L
/-- The premises of `Claim` give these. -/
def Covers : Prop := ∀ wide p κ K dec enc₀ 𝒜 (Q a F G L : ℕ), Many.Premises wide p κ K dec enc₀ 𝒜 Q a F G L → Premises wide p κ K dec enc₀ 𝒜 Q a F G L
/-- The party on bytes is unforgeable, with short masks and with wide ones. -/
def Unforgeable : Prop := ∀ (p : Setup) κ K H E Ends dec enc₀ (𝒜 : Adversary p) (NG N Q a F G L : ℕ),
  (Premises false p κ K dec enc₀ 𝒜 Q a F G L → game p κ K (fun g => machine (oracles κ g) H E Ends dec) false H E NG N 𝒜 ≤
    bound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L) ∧
  (Premises true p κ K dec enc₀ 𝒜 Q a F G L → game p κ K (fun g => machine (oracles κ g) H E Ends dec) true H E NG N 𝒜 ≤
    wideBound p κ K H E Ends enc₀ 𝒜 NG N Q a F G L)
/-- Against the signer with `t₁` alone, whose forgers ask for at most `N + n` signatures. -/
def HighBits : Prop := ∀ p κ K H E Ends dec enc₀ 𝒜 wide (NG N Q a F G L n : ℕ) pre R, Premises wide p κ K dec enc₀ 𝒜 Q a F G L →
  game p κ K (fun g => machine (oracles κ g) H E Ends dec) wide H E NG N 𝒜 ≤ highBound p κ K H E Ends enc₀ 𝒜 wide NG N Q a F G L n pre R ∧
  ∀ g pk, (LowBits.reduce (.plain H E) pre R n (forger p κ K H E Ends enc₀ 𝒜 wide N L g) pk).Calls Sum.isRight (N + n)
/-- Against FIPS 204 as written, with the terms of `Gyre.Standard`. -/
def ToStandard : Prop := ∀ p κ K Ends dec enc₀ (𝒜 : Attacker p) wide (NG N Q a F G n : ℕ) X b pre R, b.ball ≤ 256 →
  Premises wide p κ K dec enc₀ (decoded 𝒜) Q a F G b.tries →
  let H := X.out; let E := matrixOf X.G b; let B := forger p κ K H E Ends enc₀ (decoded 𝒜) wide N b.tries
  onBytes p κ K (fun g => machine (oracles κ g) H E Ends dec) wide X b NG N 𝒜 ≤
    ∑ g ∈ range NG, Standard.forging X b pre R n false (B g) N + others p κ K H E Ends enc₀ (decoded 𝒜) wide NG N Q a F G b.tries ∧
  ∀ g, Standard.Requests X b pre R n (B g) N
/-- At `2 ^ 128` calls of the hash, `2 ^ 74` other moves, `2 ^ 90` units of nine bytes and `2 ^ 80` frames, the term for luck is at most `2 ^ -84` up to 128 members
and `2 ^ -188` up to 25, where all terms for the oracle are at most `2 ^ -120` together, beside the chance of two equal link keys. If one link key has
chance at most `2 ^ -250`, `ahead` is at most `2 ^ -128`. -/
def Figures : Prop := ∀ (p : Setup) κ (K Q a F G : ℕ), p.N ≤ 2 ^ 20 → p.rows ≤ 2 ^ 24 → K ≤ 2 ^ 40 → Q ≤ 2 ^ 128 → a ≤ 2 ^ 74 → F ≤ 2 ^ 90 → G ≤ 2 ^ 80 →
  let Q₀ := callsOf p Q a F; let a₀ := movesOf a G; let π := primitives p κ K
  let z := ((p.T + 1) * (Q₀ + 3 * a₀) + (p.N + p.T) * (p.N + 5 * a₀)) * luck p
  (p.T ≤ 128 → z ≤ 1 / 2 ^ 84 ∧ (kemSpread κ ≤ 1 / 2 ^ 250 → ahead p κ K a ≤ 1 / 2 ^ 128)) ∧ (p.T ≤ 25 → z ≤ 1 / 2 ^ 188 ∧
    Band.Records.Typed.oracle p π Q₀ a₀ + twins Q₀ + Drawn.guessed p K Q a ≤ 1 / 2 ^ 120 + K ^ 2 * π.clash)
end Gyre.Party.Many.Each
