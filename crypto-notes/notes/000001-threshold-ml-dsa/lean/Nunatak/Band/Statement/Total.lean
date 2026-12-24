import Nunatak.Band.Statement.Loss
import Common.LowBits.Mean.Statement
/-! # The whole loss as one number, and the cost of the protocol layer

`Total` composes the layers: the protocol with a MAC on 26 blocks, the online game, the bounds on the two views, and the step to
the standard's public key with `2^38` probes. The layer of the salted words pays `M.loss` once more, through `Opens` and a
forger that no claim writes (`Statement.Protocol`), and `2^-131` survives that second payment with `n` tripled (arithmetic, in no claim). `Total` takes the mean
over a uniform table of `H` and a uniform ExpandA, as
`Common.LowBits.Mean` does, so it says nothing of SHAKE256 or SHAKE128. `N` counts signing requests, two for an attempt if both
signers are honest. With one attempt at a time and about 5.8 attempts a signature, `2^64` signatures take under `12 · 2^64`
requests, and the loss is then under `2^-131`. This count rests on the rate of 0.174 that code/calc/variants/unsent_bits_costs.py computes, which no claim proves. The rate of
about `1/10` of `Statement.Rate` is proved at the zero key alone (`Witness.runRate`), and the mean over keys is bounded by 0.023
alone (`Statement.StockKey`). Even read as a rate for each key, which it is not, 0.023 means 43 attempts a signature and `87 · 2^64`
requests, where the loss lies between `2^-129` and `2^-128` (`Witness.stockKeyFigures`). A rate of `1/10` gives 10 attempts a signature, and sets of 8 parallel
attempts at the rate 0.174 take 10.2.
Both come to about `20 · 2^64` requests, where the loss lies between `2^-131` and `2^-130` (arithmetic, in no claim). The time of the solver for `t₀` is not
counted. The stock signer is asked up to `N + 2^38` times (`StockAsks`), which passes
the usual limit of `2^64` queries. It draws its key and its nonces uniformly: the step to derived keys and nonces
(`Fips204`) is in the random oracle model and is not composed here.

`Total` is a mean over fixed tables of `H`, and no claim ties it to the world with a random oracle (`World.rom`). No bound on forgers
is stated in a world whose hash is a call, so the counts of calls (`Hashes`) and the bounds never hold in one world. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Common MeasureTheory
open Nunatak.Protocol (Corruption)
open scoped BigOperators ENNReal

/-- The forger of the stock signer whose key shows `t₁` alone: the forger of the protocol under the three reductions. -/
def toStandard (W : World) {M : Mac} (c : Corruption) (L : ℕ) (pre : Bytes) (S : LowBits.Solver) (B : Forger W M) :
    LowBits.Forger W (Bytes × Sig) := LowBits.reduce W pre S (2 ^ 38) (toStock W L (toOnline W c B))
/-- The whole loss for `N` signing requests: `2^-199` a request for the views, `2^-250` a request for the MAC, the capped loops
and dropped answers, and `2^-202` for atypical keys, the cone, a guessed probe, the queries to `𝖦` and the requests to the
dealer. -/
def wholeLoss (N : ℕ) : ℝ := N * (1 / 2 ^ 199 + 1 / 2 ^ 250) + 1 / 2 ^ 202
/-- The mean over a uniform ExpandA and a uniform table of `H`. The mean over tables is the upper one, the least integral of a
measurable function above the chance, since a forger that depends on the table need not give a measurable chance. For a
measurable chance it is the integral itself. No claim shows that the composed forger's chance is
measurable, or ties this mean to the game with a random oracle. -/
def upperMean (f : (H : Bytes → Out) → (Rho → Mat) → ℝ) : ℝ≥0∞ :=
  ⨅ (F : (Bytes → Out) → ℝ) (_ : Measurable F) (_ : ∀ H, 𝔼 E : Rho → Mat, f H E ≤ F H),
    ∫⁻ H, .ofReal (F H) ∂LowBits.Mean.tables
/-- **The whole loss.** Take a MAC on 26 blocks over a field with `2^256` elements, `814 ≤ L ≤ 2^64` passes a call, `N` signing requests, and at most `2^128` queries
to `𝖦` and requests to the dealer in all. In the mean over `H` and ExpandA, a forger of the protocol wins at most `wholeLoss N` more often than a forger of the
stock signer whose key shows `t₁` alone, in the ordinary and in the strong game. The forger may depend on both functions.
One that does can hold a collision of `H` with no call, and the forger of the stock signer then holds it too. At `12 · 2^64`
requests the loss is under `2^-131`. -/
def Total : Prop := (∀ (M : Mac) (c : Corruption) (N n L : ℕ) (pre : Bytes) (S : LowBits.Solver)
    (B : (H : Bytes → Out) → (E : Rho → Mat) → Forger (.plain H E) M) (strong : Bool),
  M.blocks = 26 → Fintype.card M.F = 2 ^ 256 → 814 ≤ L → L ≤ 2 ^ 64 → n ≤ 2 ^ 128 → (∀ H E, (B H E).Bounded N n) →
  (upperMean fun H E => (World.plain H E).Pr (game _ M strong c (B H E))) ≤
    (upperMean fun H E =>
      if strong then (World.plain H E).suf65 false L (toStandard _ c L pre S (B H E))
      else (World.plain H E).euf65 false L (toStandard _ c L pre S (B H E))) + .ofReal (wholeLoss N)) ∧
  wholeLoss (12 * 2 ^ 64) ≤ 1 / 2 ^ 131
/-- The composed reduction asks the stock signer at most `N + 2^38` times. -/
def StockAsks : Prop := ∀ (W : World) (M : Mac) (c : Corruption) (N n L : ℕ) (pre : Bytes) (S : LowBits.Solver)
    (B : Forger W M), B.Bounded N n → ∀ k, (toStandard W c L pre S B k).Calls Sum.isRight (N + 2 ^ 38)
/-- **The protocol layer's calls of the hash.** Where one hash value costs one call, the simulator makes at most four calls
for each signing request, at the step 2 that follows it, and four for each request to the dealer, beside the forger's own `k`
and `k'` calls in its two stages. As for `Band.Hashes`, the count has content only in a world whose hash is a call. -/
def Hashes : Prop := ∀ (W : World) (M : Mac) (c : Corruption) (N n k k' : ℕ) (B : Forger W M),
  (∀ x, (W.hash x).Calls (fun _ => true) 1) → B.Bounded N n → (∀ pk, (B.first pk).Calls (fun _ => true) k) →
  (∀ x, (B.rest x).Calls (!·.isRight) k') → ∀ pk, (toOnline W c B pk).Calls (!·.isRight) (4 * (N + n) + k + k')
end Nunatak.Band.Protocol
