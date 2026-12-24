import DealtWrap.LowFirst.Statement.Simulator
/-! # The dealt wrap in both forms: the claims

A key serves sets with whole responses and sets with the low part first. A forger against this protocol, with one honest dealer and
`T` signers, gives a forger in the game with a stored value, up to guesses and collisions in the random oracle `G` and the chance of a
second short key (`Reduces`). With the theorem on that game it gives a forger of the stock signer and distinguishers for ML-DSA-65's own
MLWE problem, at the terms of the first form (`Unforgeable`, and `UniformExpand` for a uniform ExpandA). Read `Protocol/Statement` with its
three files first, then `Statement/Game` and `Statement/Simulator` here. `Witness/Statement` shows honest runs of the second form, and what
fails without its rules.

**The model, the dealer and what is left out** are those of `Protocol/Statement`, for a key that signs in these two forms alone: fewer
than `T` static corruptions, classical calls of `G`, which is drawn after `H` and ExpandA, one honest dealer that could sign alone, ideal seeds
and marks with no term for the generator, values in place of bytes, and answers on stored attempts alone. Consent lies at step 1, so no
claim says that a refusal of step 3 or 4 stops a signature. Running time is not counted. For each call the simulator draws at most
three shares for each party, reads its table at most twice and multiplies by `A` at most twice.

**The terms.** The stock game shows all of `t`, and `L ≥ 814` is the instance to quote. `N` counts each started attempt of either form, failed,
spoiled and dropped ones too. No party keeps the cap, so it is a premise on the adversary. The bounds hold for each `N` from the smaller
of the cap and `m` on, so at `N = m` they need no cap in a setting whose cap is at least `m` or the number of all names, where the
refusal is never met (no claim). The sum of MLWE terms costs 64 bits at `N = 2^64`. A set with the low part first always
loads the key. So the claims say nothing on this form in a setting that does not load, and the form always pays `q^-9` for a guess and the
second short key, which is 1 at the zero matrix. The sizes of `second`, `fine` and each MLWE term are premises on a fixed ExpandA. `Q_h` charges
five reads for each call of the dealer or a party. An adversary that starts `N` attempts makes at least `2 N` calls, so `Q_h` is then at least
`10 N`. For `2^64` started attempts the guesses cost `2^-139.7` at least, and `2^-134.6` if 17 honest members run all steps. The bound is void from `2^207` reads on (computed).

**What the second form adds.** The adversary gets the whole correction of `x`, and in step 2 each whole share of `ψ` and `ψ'` at once, so it gets
more than the bits that the protocol stores and sends. No claim covers the cut shares, the early drop of an attempt on low bits or
what it saves, or a second challenge on a nonce whose low part alone has opened. On a false digest all shares of `κ` can leave, and `κ_V`
alone keeps the mask shut. Types give these for free, and a party or the dealer must keep them: the ranges of the key and the text in
step 4 and of `ψ*` in step 3, uses of `G` that are apart from those of the first form, one reading of the pair of keys, `dg_V` and `w₁` that
are written once in step 2, and a form that the name of the set fixes for the parties and the dealer. A dealer that deals key shares
in this form, and the filter, are left out. -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Common.Regularity Finset Classical DealtWrap.Protocol
open scoped BigOperators
variable {S : Setting}

/-- The adversary makes at most `n` calls of `G` and at most `m` other calls. -/
def Within (B : Adversary S) (n m : ℕ) : Prop := ∀ i, (B i).Calls Call.isOracle n ∧ (B i).Calls (!·.isOracle) m

/-- **From the protocol to the game with a stored value,** ordinary and strong. -/
def Reduces : Prop := ∀ (S : Setting) H expandA strong (B : Adversary S) n m, S.Valid → Within B n m →
  chance H expandA strong B ≤ (World.plain H expandA).Pr (game _ strong (reduce H expandA B)) + machinery S expandA (reads n m)
/-- The reduction's queries of the sorts Sign and Spoil stay within the cap on started attempts, and within the number of other calls. -/
def Counts : Prop := ∀ (S : Setting) H expandA (B : Adversary S), form.Starts _ (reduce H expandA B) S.attempts ∧
  ∀ n m, Within B n m → form.Starts _ (reduce H expandA B) m
/-- **Theorem 3,** on stored attempts and ideal seeds, with `N` at least the cap on started attempts or the number of other calls. -/
def Unforgeable : Prop := ∀ (S : Setting) H expandA (B : Adversary S) n m L N, S.Valid → Within B n m → 3 ≤ L → min S.attempts m ≤ N →
  let W : World := .plain H expandA; let C := reduce H expandA B
  let loss : ℝ := machinery S expandA (reads n m) + N * (𝔼 rho, min 1 (1.02 * fine (expandA rho))) + N / 2 ^ 299
  chance H expandA false B ≤ W.euf65 true L (toStock W L C) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W false L C τ) + loss ∧
  chance H expandA true B ≤ W.suf65 true L (toStock W L C) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W true L C τ) + loss
    + N * L / 2 ^ 25600
/-- The stock forger asks for at most as many signatures as the smaller of the cap and `m`. -/
def Asks : Prop := ∀ (S : Setting) H expandA (B : Adversary S) n m L pk, Within B n m →
  (toStock (.plain H expandA) L (reduce H expandA B) pk).Calls Sum.isRight (min S.attempts m)
/-- **For a uniform ExpandA,** the bound in the mean. `H` is fixed first. The forger and each distinguisher hold the whole table of ExpandA, with
no count of reads, and the step from these means to the problems on one uniform matrix is not written. -/
def UniformExpand : Prop := ∀ (S : Setting) H (B : (Rho → Mat) → Adversary S) n m L N, S.Valid → (∀ E, Within (B E) n m) → 3 ≤ L →
  min S.attempts m ≤ N → let Q : ℝ := reads n m; let W E : World := .plain H E; let C E := reduce H E (B E)
  let rest : ℝ := Q * (1 / (q : ℝ) ^ 9 + 1 / 2 ^ 255) + Q ^ 2 / 2 ^ 511 + 1 / 2 ^ 3000 + N / 2 ^ 394 + N / 2 ^ 299
  (𝔼 E, chance H E false (B E)) ≤ (𝔼 E, ((W E).euf65 true L (toStock _ L (C E)) +
    ∑ τ ∈ range N, (W E).mlwe65 (toMlwe _ false L (C E) τ))) + rest ∧
  (𝔼 E, chance H E true (B E)) ≤ (𝔼 E, ((W E).suf65 true L (toStock _ L (C E)) +
    ∑ τ ∈ range N, (W E).mlwe65 (toMlwe _ true L (C E) τ))) + rest + N * L / 2 ^ 25600
end DealtWrap.LowFirst
