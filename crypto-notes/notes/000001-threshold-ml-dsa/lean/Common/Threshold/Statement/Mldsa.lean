import Common.Threshold.Statement.Gather
import Common.Threshold.Statement.VotesForge
import Common.LowBits.Statement
/-! # The lists over ML-DSA-65

Under a loop bound, which FIPS 204 allows, ML-DSA's signer gives up after `L` passes of its loop, so it never signs for certain, and the claims of `Statement/Gather`
and the control of `Statement/Lists` take the chance `δ` that one signature fails. Here `δ` is bounded for ML-DSA-65 in
the random oracle model. With keys from ML-DSA-65's distribution, the signer gives up on a message with chance at most
`0.98^L + 2^-204` for `L ≤ 2^64` passes, and each signature that it gives passes the verifier. The bound is about
`2^-23.7` at the standard's least bound of 814 passes, and below `2^-203` at 13,107 passes. Nonces are fresh in this
model, and the standard's two-byte counter repeats after 13,107 passes. Nothing here carries giving up, stalling or framing
to the standard's signer on bytes: `Fips204/Statement/Derived` relates only chances of forgery. The rate `0.98` is loose, since about one pass in five is accepted. The estimate of FIPS 204 (Appendix C) from one accepted pass
in 5.1 puts the chance of giving up at 814 passes near `2^-256`; that estimate is not proved here.

The last part is about the votes of `Statement/Votes` over ML-DSA-65, in the random oracle model. They reach a signature,
meet the goals of a session and level 1 of unforgeability, and fail level 2. The bounds on a session grow with the number
of signatures: at 814 passes they pass 1 from `2^24` signatures on (`MldsaNumbers`). Of these claims, only the explanation
of aborts and level 1 are shown for a fixed hash function too. The deterministic signer is not modelled. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Common

/-- **ML-DSA-65 signs except with a small chance.** In the random oracle model, with keys from ML-DSA-65's distribution, at
most `L ≤ 2^64` passes of the signer's loop and the standard's limit of 55 hints, one signature on any message under a
fresh key fails with chance at most `0.98^L + 2^-204`. -/
def MldsaSignsExcept : Prop := ∀ (full : Bool) (L : ℕ) (m : Bytes), L ≤ 2 ^ 64 →
  SignsExceptIn (World.rom.mldsa full Stock.key L 55) World.rom.env m (0.98 ^ L + 1 / 2 ^ 204)

/-- **The list over ML-DSA-65 reaches a signature.** With the premises of `ListReaches` on the request, in the random oracle
model, the network `gather` reaches a valid signature except with chance `#signers · (0.98^L + 2^-204)`, and except with
chance `#signers · 2^-203` at `L = 13107` passes. -/
def MldsaListReaches : Prop := ∀ (full : Bool) (L N : ℕ) (code : Statement N → Bytes) (C : Finset (Fin N))
  (r : Request (ListTypes N (World.rom.mldsa full Stock.key L 55))) (i : Fin N), L ≤ 2 ^ 64 →
  r.share.com = committeeOf r.share.key → r.signers ⊆ r.share.key.2 → r.share.key.1 ≤ #r.signers → i ∉ C →
  #(r.share.key.2 ∩ C) < r.share.key.1 →
  (listModel code).Reaches World.rom.env C (gather code r i) (#r.signers * (0.98 ^ L + 1 / 2 ^ 204)) ∧
  (L = 13107 → (listModel code).Reaches World.rom.env C (gather code r i) (#r.signers / 2 ^ 203))

/-- **A control.** In each world, at each fixed oracle and for each bound on the loop, ML-DSA-65 does not sign for certain:
for the key with `s₁ = 0`, a pass whose nonce has every coefficient at `γ₁` is rejected, and all passes can draw it. So no
claim that asks `Signs` reaches ML-DSA-65, and the claims above ask `SignsExcept` instead. -/
def MldsaNeverSigns : Prop := ∀ (W : World) (g : (x : W.Q) → W.R x) (full : Bool) (L ω : ℕ),
  ¬ Signs (W.mldsa full Stock.key L ω) g

/-- **The careless list over ML-DSA-65 loses.** In the random oracle model, with no corrupt party, the careless list over
ML-DSA-65 loses at each level, counted at approval or at release, with chance at least `1 - (0.98^L + 2^-204)`. -/
def MldsaCarelessLoses : Prop := ∀ (full : Bool) (L N : ℕ) (hN : 0 < N) (code : Statement N → Bytes) (m : Bytes)
  (level : Fin 5), L ≤ 2 ^ 64 →
  let M := Model.static (S := careless (Γ := World.rom.mldsa full Stock.key L 55) code) fun c => c.T - 1
  1 - (0.98 ^ L + 1 / 2 ^ 204) ≤ M.adv World.rom.env ∅ (M.unapproved level) (grab code hN m) ∧
    1 - (0.98 ^ L + 1 / 2 ^ 204) ≤ M.adv World.rom.env ∅ (M.unanswered level) (grab code hN m)

/-! ## The votes -/
/-- ML-DSA-65's verifier, with the hash as an oracle, draws nothing, and it refuses some signature under each key and on
each message. So the claims and controls that ask only this of the verifier apply to it. -/
def MldsaVerifier : Prop := ∀ (full : Bool) (χ : PMF Pair) (L ω : ℕ), DetVerifier (World.rom.mldsa full χ L ω) ∧
  ∃ s, ∀ pk m, Leaves Not ((World.rom.mldsa full χ L ω).verify pk m s)
/-- **The votes over ML-DSA-65 reach a signature.** In the random oracle model, for a request that the network can drive,
the networks of `VotesReach` reach a valid signature except with chance `#signers · (0.98^L + 2^-204)`. -/
def MldsaVotesReach : Prop := ∀ (full : Bool) (L N : ℕ) (code : Ballot N → Bytes) (C : Finset (Fin N))
  (r : Request (VoteTypes N (World.rom.mldsa full Stock.key L 55))), L ≤ 2 ^ 64 → Drivable C r →
  (voteModel (Γ := World.rom.mldsa full Stock.key L 55) code fair).Reaches World.rom.env C (helping code fair C r)
    (#r.signers * (0.98 ^ L + 1 / 2 ^ 204)) ∧
  (r.share.key.1 ≤ #(r.signers \ C) → (voteModel (Γ := World.rom.mldsa full Stock.key L 55) code fair).Reaches
    World.rom.env C (network code fair C r) (#r.signers * (0.98 ^ L + 1 / 2 ^ 204)))
/-- A usual pair of keys: the public key belongs to a secret in the range of ML-DSA-65's distribution, the low part `t₀` is
not much longer than on average, and the matrix is regular (`LowBits.Unusual` fails). -/
def Usual (full : Bool) (k : ((Rho × Mat) × Vec 6 Fq) × (Rho × Mat) × Pair) : Prop :=
  k.1 = (k.2.1, shown full (image k.2.1.2 k.2.2)) ∧ k.2.2 ∈ Stock.key.support ∧ ¬ LowBits.Unusual k.2.1 k.2.2
/-- **ML-DSA-65 meets the premises of `VotesMeetRandom`.** A fresh key is usual except with chance `2^-204`. Under a usual
key, on each message and whatever `n` values of the hash are fixed, one signature fails with chance at most
`0.98^L`, for `n + 2 L + 2 ≤ 2^80`. -/
def MldsaSignsUnderUsual : Prop := ∀ (full : Bool) (L n : ℕ), n + 2 * L + 2 ≤ 2 ^ 80 →
  let Γ := World.rom.mldsa full Stock.key L 55
  Costs Γ (2 * L + 4) ∧ RareOutside Γ World.rom.env (Usual full) (1 / 2 ^ 204) ∧
    SignsUnderRandom Γ (fun _ => unif Out) (Usual full) n (0.98 ^ L)
instance (W : World) (full : Bool) (χ : PMF Pair) (L ω : ℕ) : Nonempty (W.mldsa full χ L ω).Sig :=
  ⟨(⟨[], 0, fun _ => false⟩ : Sig)⟩
/-- **The votes over ML-DSA-65 meet both kinds of goal.** In the random oracle model, take an adversary with `q` commands to
sign, `s` steps and `h` calls of the hash, where `h + (2 L + 4) (N + s + 1) ≤ 2^80`. It stalls a session, or frames a party,
with chance at most `N 2^-204 + q 0.98^L`. No adversary leaves an abort unexplained. For a one-to-one code, a
forgery at level 1 is bounded by EUF-CMA of ML-DSA-65, and at 2 of 2 level 2 is lost. -/
def MldsaVotesMeet : Prop := ∀ (full : Bool) (L : ℕ),
  let Γ := World.rom.mldsa full Stock.key L 55; let E := World.rom.env
  (∀ (N : ℕ) (code : Ballot N → Bytes) (C : Finset (Fin N)),
    let M := voteModel (Γ := Γ) code fair; let W := voteWire (Γ := Γ) code fair
    (∀ q s h : ℕ, h + (2 * L + 4) * (N + s + 1) ≤ 2 ^ 80 →
      let bound : ℝ := N / 2 ^ 204 + q * 0.98 ^ L
      (∀ A, Counted A q s h → M.adv E C (M.stalled W 1) A ≤ bound) ∧ ∀ A, Counted A q s h → M.adv E C M.framed A ≤ bound) ∧
    (∀ A, M.adv E C (M.unexplained W 1) A = 0) ∧
    (Function.Injective code → ∀ A,
      M.adv E C (M.unanswered 1) A ≤ ∑ j ∈ univ \ C, World.rom.euf65 full L (votesToEuf M C A j))) ∧
  ∀ (code : Ballot 2 → Bytes) (m : Bytes), L ≤ 2 ^ 64 → let M := voteModel (Γ := Γ) code fair
    1 - 2 * (0.98 ^ L + 1 / 2 ^ 204) ≤ M.adv E ∅ (M.unapproved 2) (mix code m)
/-- **A control on the split of keys.** The model draws the matrix uniformly, so each matrix can occur. Under the zero
secret and the matrix with `-γ₂` on its diagonal, one pass is accepted with chance at most `0.000454`, whatever the hash.
So with `ε = 0` either premise forces `δ ≥ 1 - 0.000454 L`, which is 0.63 at 814 passes. This proof says nothing from
`L = 2203` on. -/
def MldsaNotEveryKey : Prop := ∀ (full : Bool) (L ω : ℕ) (G) (δ : ℝ),
  let Γ := World.rom.mldsa full Stock.key L ω
  (∀ g, RareOutside Γ (.fixed g) G 0 → SignsUnder Γ g G δ → 1 - 0.000454 * L ≤ δ) ∧
  ∀ n, RareOutside Γ World.rom.env G 0 → SignsUnderRandom Γ (fun _ => unif Out) G n δ → 1 - 0.000454 * L ≤ δ
/-- **Where the bounds have content.** The term `0.98^L` lies between `2^-24` and `2^-23` at 814 passes, so `q 0.98^L` passes 1
from `q = 2^24` on. It is below `2^-128` at 4392 passes, and below `2^-380` at 13,107, the most before the standard's
counter repeats. The error of `MldsaVotesReach` for 67 signers is below `2^-17` at 814 passes and below `2^-197` at
13,107. -/
def MldsaNumbers : Prop :=
  let δ (L : ℕ) : ℝ := 0.98 ^ L
  δ 814 ∈ Set.Ioo (1 / 2 ^ 24) (1 / 2 ^ 23) ∧ δ 4392 < 1 / 2 ^ 128 ∧ δ 13107 < 1 / 2 ^ 380 ∧
    67 * (δ 814 + 1 / 2 ^ 204) < 1 / 2 ^ 17 ∧ 67 * (δ 13107 + 1 / 2 ^ 204) < 1 / 2 ^ 197
end Common.Threshold.Witness
