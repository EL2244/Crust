import DealtWrap.Protocol.Statement.Simulator
/-! # The dealt wrap with whole responses: the claims

A forger against the protocol of one honest dealer and `T` signers gives a forger in the game with a stored value, up to guesses and
collisions in the random oracle `G` and the chance of a second short key (`Reduces`). With the theorem on that game it gives a forger of
the stock signer and distinguishers for ML-DSA-65's own MLWE problem (`Unforgeable`). Read `Statement/Shares`, `Statement/Game`, which lists
how the game reads the protocol, and `Statement/Simulator`. `Witness/Statement` shows honest runs, and what fails without a rule.

**The model.** The adversary corrupts fewer than `T` parties at the start and calls `G` classically. `H` and ExpandA are arbitrary fixed
functions, and `G` is drawn after them, so SHAKE256 under a prefix does not serve as `G`. There is one key, which signs in this form alone,
and one dealer. Calls are counted, and running time is not. For each call the simulator draws at most one share for each party and
reads its table at most twice.

**The dealer and the threshold.** The dealer acts for each set and each attempt, knows all shares and nonces, and reads the key from
`D` or from one signature. No claim is against it. So loading, which lets a dealer with no key serve a set, buys nothing in the bound,
and costs `q^-9` for a guess and the second key. The threshold does two things: each set has an honest member, and the points of the
corrupt parties are uniform. If no set loads, neither the dealer nor a party reads the sharing, and the adversary still gets its
points.

**The terms.** The stock game shows all of `t` and draws its key and nonces, and `L ≥ 814` is the instance to quote. `N` counts each attempt
that one honest party starts, failed and spoiled ones too, about 5.4 for a signature, and the adversary starts them at will. The sizes
of `second`, `fine` and each MLWE term are premises on a fixed ExpandA. For a uniform one `second` has a mean of at most `2^-3000` (`SecondMean`), and
at the zero matrix it is 1. At `Q_h = 2^64` the guesses cost about `2^-143` with loading and `2^-156` without, and the bound is void from `2^207` and `2^220`
reads on (computed).

**Where the terms differ from proofs/dealt-wrap.md.** The advantage against the generator of seeds is left out, since seeds are ideal.
`Q_h` charges five reads for each call of the dealer or a party. A signature counts as given only on the true digest and a true pass,
so the strong claim is stronger than the one in that file.

**What is left out.**
* The generator and the channel for seeds, the tests on names, descriptions and the digest of `t`, marks and records that never move
  back, and the 64 fresh bytes in the name of a set. Parties read the members, the bit and `dg_S` of a set from the dealer's record.
* Tests that types give for free, and that a party must make: the ranges and lengths of `D'`, `κ'`, `ψ*` and `ct_V`, and distinct members.
  A vector `D + q` passes the check at loading and shifts the key modulo `M`. The formatted message is the unit of approval.
* Consent lies at step 1. A message is barred in the ordinary game from then on, also on false or differing digests, so no claim says that a party which
  closes an attempt later stops the signature.
* Parties answer on stored attempts alone, which no party can test. That this loses nothing is argued in lean/DealtWrap/Protocol/Statement/Game.lean and is no
  claim. It costs one more call, of five reads, for each attempt that is not yet written.
* Bytes: encodings, samplers by rejection and the instantiation of `G`. The form that opens the low part first (`LowFirst`), and the filter of ideas/test-opened/dealt-wrap.md. Key
  generation, several keys or dealers, adaptive corruption, quantum calls of `G`, progress and the rate of signatures. -/
noncomputable section
namespace DealtWrap.Protocol
open Common Common.Regularity Finset Classical
open scoped BigOperators
variable {S : Setting}

/-- The adversary makes at most `n` calls of `G` and at most `m` other calls. -/
def Within (B : Adversary S) (n m : ℕ) : Prop := ∀ i, (B i).Calls Call.isOracle n ∧ (B i).Calls (!·.isOracle) m
/-- `Q_h`, a bound on all inputs of `G` that are read, by the adversary, the dealer or honest parties. -/
def reads (n m : ℕ) : ℕ := n + 5 * m
/-- Some short `s'` other than `s₁` has the first two polynomials of `t - A s'` short. -/
def Second (A : Mat) (s : Pair) : Prop := ∃ s' : Vec 5 Fq, s' ≠ modq s.1 ∧ ∀ j, (checked A (image A s) s' j).valMinAbs.natAbs ≤ 4
/-- `δ_key`, the chance of a second short key. -/
def second (expandA : Rho → Mat) : ℝ := 𝔼 rho, (Stock.key.toOuterMeasure {s | Second (expandA rho) s}).toReal
variable (S) in
/-- The machinery: guesses, collisions and a second short key. If no set loads the key, a guess costs `M^-11` in place of `q^-9`, and the last
term falls away. -/
def machinery (expandA : Rho → Mat) (Q : ℕ) : ℝ :=
  Q * ((if S.loads then 1 / (q : ℝ) ^ 9 else 1 / (M : ℝ) ^ 11) + 1 / 2 ^ 255) + Q ^ 2 / 2 ^ 511 + if S.loads then second expandA else 0

/-- **From the protocol to the game with a stored value,** ordinary and strong. -/
def Reduces : Prop := ∀ (S : Setting) H expandA strong (B : Adversary S) n m, S.Valid → Within B n m →
  chance H expandA strong B ≤ (World.plain H expandA).Pr (game _ strong (reduce H expandA B)) + machinery S expandA (reads n m)
/-- The reduction's queries of the sorts Sign and Spoil stay within the cap on started attempts. -/
def Counts : Prop := ∀ (S : Setting) H expandA (B : Adversary S), form.Starts _ (reduce H expandA B) S.attempts
/-- **Theorem 2** for the form with whole responses, on stored attempts and ideal seeds, with `N` the cap on started attempts. -/
def Unforgeable : Prop := ∀ (S : Setting) H expandA (B : Adversary S) n m L, S.Valid → Within B n m → 3 ≤ L →
  let W : World := .plain H expandA; let N := S.attempts; let C := reduce H expandA B
  let loss : ℝ := machinery S expandA (reads n m) + N * (𝔼 rho, min 1 (1.02 * fine (expandA rho))) + N / 2 ^ 299
  chance H expandA false B ≤ W.euf65 true L (toStock W L C) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W false L C τ) + loss ∧
  chance H expandA true B ≤ W.suf65 true L (toStock W L C) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W true L C τ) + loss
    + N * L / 2 ^ 25600
/-- For a uniform matrix and each short key, a second short key has a chance under `2^-3000`. -/
def SecondRare : Prop := ∀ s : Pair, size s.1 ≤ 4 → size s.2 ≤ 4 → (unif Mat).toOuterMeasure {A | Second A s} < 2⁻¹ ^ 3000
/-- So `δ_key` is at most `2^-3000` in the mean over a uniform ExpandA. -/
def SecondMean : Prop := 𝔼 E, second E ≤ 1 / 2 ^ 3000
/-- The sizes of the two fields of keys. -/
def Sizes : Prop := (2 : ℝ) ^ 206 < q ^ 9 ∧ (2 : ℝ) ^ (219.99 : ℝ) < M ^ 11 ∧ M.Prime
end DealtWrap.Protocol
