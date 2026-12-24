import Nunatak.Band.Statement.Attempt
/-! # The views of an attempt, and the online game with no lattice term

A coarse cell leaves 18 bits unsent on the side of `ψ` and 17 on the side of `ψ'`, of which 3 and 4 belong to the dithers. The
rest hold `15 · 1280 + 13 · 1536 = 39,168` bits, against the 35,328 of a vector of `R_q^6`. The band then opens up to
`190 · 12 = 2,280` of them, so the count alone gives no bound: the cap and the six bits left in the band decide it, and
code/calc/security/band-distance-second.py finds none at a cap of 240. `signerGap A` and `dealerGap A` are the true distances between what an attempt shows
before
its last opening and the simulated view, which reads no key, for a party in each role. `SmallSigner` and `SmallDealer` say
that their means over a uniform matrix are small. All that is particular to the unsent bits lies in these two claims.

In the online game the preprocessing is ideal, and the adversary sees all that an attempt shows at once. For each attempt
it names the piece that it lacks, the rounding `g`, its own pieces and a message. The design (ideas/test-opened/nunatak-unsent-bits.md) draws `g` and the pieces of the
key, and fixes the latter once, so naming them only helps the adversary. A forger gives a forger of the stock signer, which
shows all of `t`, for every function in place of the hash and of ExpandA, and no other hard problem appears. The reduction
runs the forger once, leaves the hash alone and asks for at most one signature an attempt, by the coin of `Gyre.Online.asks`: its
chance is set from stock passes that the reduction simulates with no key. `fine A` bounds how far `A y` is from uniform, on the sets that one stock pass tells apart, for
the stock signer's nonce (`Common.Regularity`; the name is no kin to the fine cells), and `2^-299` an attempt pays for the loops
that the simulation caps.

**How to read the terms.** The statistical term reads the true distances, so `Unforgeable` alone gives it no size, and a form
that opened all bits would meet a claim of the same shape. `Statement.Loss` gives the size, `N/2^199` for a uniform matrix. For
a fixed ExpandA, such as the one from SHAKE128, a small mean over seeds is a premise. The claims hold for `L ≥ 6`, and the
standard asks for `L ≥ 814`, which is the instance to quote. The stock game shows `t₀` and draws its key and nonces uniformly.
`StandardKey` removes `t₀`, at the price of about `2^38` more signatures and a term for atypical keys.

**Cost.** The coin takes about `L` simulated stock passes an attempt and at most `208 L (L - 1)`, and a rejected view at most
128 uniform draws, each with two calls of the hash (`Hashes`). -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-! ## The views -/

/-- The distance between what an attempt shows before its last opening and the simulated view. -/
def gapAt (A : Mat) (H : Bytes → Out) (s : Pair) (n : Named) (mu : Bytes) : ℝ :=
  statDist (law ((·.1.1) <$> attempt (fixedHash H) A s n mu)) (law ((·.1) <$> flat (fixedHash H) A (image A s) n mu))
/-- The largest distance for a signer, which lacks `A` or `B`, over all hash functions, keys with coefficients of size at most 4,
named values and messages. -/
def signerGap (A : Mat) : ℝ :=
  ⨆ p : (Bytes → Out) × {s : Pair // size s.1 ≤ 4 ∧ size s.2 ≤ 4} × {n : Named // n.J ≠ 2} × Bytes,
    gapAt A p.1 p.2.1 p.2.2.1 p.2.2.2
/-- The largest distance for a dealer, which lacks `C` and names the offsets. -/
def dealerGap (A : Mat) : ℝ :=
  ⨆ p : (Bytes → Out) × {s : Pair // size s.1 ≤ 4 ∧ size s.2 ≤ 4} × {n : Named // n.J = 2} × Bytes,
    gapAt A p.1 p.2.1 p.2.2.1 p.2.2.2
/-- **A signer's view**: over a uniform matrix the mean distance is at most `2^-200`. -/
def SmallSigner : Prop := 𝔼 A, signerGap A ≤ 1 / 2 ^ 200
/-- **The dealer's view**: over a uniform matrix the mean distance is at most `2^-300`. -/
def SmallDealer : Prop := 𝔼 A, dealerGap A ≤ 1 / 2 ^ 300
/-- The statistical loss of one attempt. -/
def lossOf (A : Mat) : ℝ := max (signerGap A) (dealerGap A) + 7 / 4 * fine A
/-- The loss is small: over a uniform matrix the mean of `min 1 (lossOf A)` is at most `2^-199`. This follows from `SmallSigner`, `SmallDealer` and
`Common.Regularity.MeanFine`, since `2^-200 + 2^-300 + (7/4) 2^-395 ≤ 2^-199`. `Sizes` (`Statement.Loss`) states this step and
carries it to the statistical term of `Unforgeable`, which for a uniform matrix is at most `N 2^-199`. -/
def Small : Prop := 𝔼 A, min 1 (lossOf A) ≤ 1 / 2 ^ 199

/-! ## The game -/

/-- An ask names the values of an attempt and a formatted message. -/
abbrev Ask := Named × Bytes
section Game
variable (W : World)
/-- A forger calls the oracles, or starts a fresh attempt and sees all that it shows. -/
abbrev Forger := Key → Prog (W.Q ⊕ Ask) (Two W.R fun _ => Shown) (Bytes × Sig)
/-- The forger starts at most `N` attempts. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls Sum.isRight N
/-- The forger wins with a signature that the stock verifier accepts. In the ordinary game its message went to no attempt.
In the strong game no attempt gave that message and signature. An attempt gives its signature as soon as it takes its
message, if its true values pass the test. This game then shows `ψ` at once, from which the signature follows. -/
def game (strong : Bool) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  let pk := PK.of a (image a.2 s)
  let ((m, σ), log) ← (B (a, image a.2 s)).serve (σ := Log) (fun
    | .inl y, log => (·, log) <$> call y
    | .inr (n, m), log => do
      let r ← attempt W.hash a.2 s n (← digest W.hash pk m)
      pure (r.1, (m, r.2) :: log)) []
  pure ((← accepts W.hash 55 pk m σ) ∧ if strong then (m, some σ) ∉ log else m ∉ log.map Prod.fst)
end Game

/-! ## The reduction -/

section Reduction
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The first simulated view that is rejected, among 128. An empty rejected view stands in if all pass. -/
def failing (A : Mat) (t : Vec 6 Fq) (n : Named) (mu : Bytes) : Prog Q R Shown :=
  (·.getD (⟨0, 0, none, (∅, ∅), none, false⟩, none)) <$>
    firstSome ((fun x => if x.2 = none then some x else none) <$> flat hash A t n mu) 128
/-- An attempt with no key. It asks `signer` at most once, shows the answer if it fits, and else shows a rejected view. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (n : Named) (signer : Prog Q R (Option Sig)) (mu : Bytes) :
    Prog Q R Shown := do
  let σ ← if ← Gyre.Online.asks hash L t mu then signer else pure none
  (← σ.elim (pure none) (fit hash A t n)).elim (failing hash A t n mu) pure
variable (W : World)
/-- The forger of the stock signer. It knows no key, and answers each attempt by `simulated`. -/
def toStock (L : ℕ) (B : Forger W) : (W.mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  (B pk).via fun
    | .inl y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    | .inr (n, m) => do
      simulated hash L pk.1.2 pk.2 n (call (R := Two W.R fun _ => Option Sig) (Sum.inr m))
        (← digest hash (.of pk.1 pk.2) m)
end Reduction

/-! ## The claims -/

/-- **Unforgeability of the online game.** A forger that starts `N` attempts gives a forger of the stock signer with `L ≥ 6`
passes, in the ordinary and in the strong game, for every function in place of the hash and of ExpandA. The statistical
term is bounded only by `SmallSigner` and `SmallDealer`, and the claim says nothing where `N · lossOf ≥ 1`. In the strong game
a signature counts as given once its attempt has taken the message and its true values pass the test. So for a protocol
that reduces to this game, the claim says nothing of a forgery equal to the signature of an attempt that passed and was never
finished. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := (𝔼 rho, min 1 (N * lossOf (expandA rho))) + N / 2 ^ 299
  W.Pr (game W false B) ≤ W.euf65 true L (toStock W L B) + loss ∧
  W.Pr (game W true B) ≤ W.suf65 true L (toStock W L B) + loss + N * L / 2 ^ 25600
/-- The reduction asks for at most one signature for each attempt. -/
def Asks : Prop := ∀ (W : World) (L N : ℕ) (B : Forger W), Starts W B N → ∀ pk, (toStock W L B pk).Calls Sum.isRight N
end Nunatak.Band
