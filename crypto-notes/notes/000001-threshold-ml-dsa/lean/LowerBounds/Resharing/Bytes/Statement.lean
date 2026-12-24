import Common.Ladder.Statement.Stock
/-! # Late parties' ML-DSA signatures can be played without their keys

The bound on resharing (`LowerBounds.Resharing.Statement`) asks that an attacker can stand in for the signatures that late
parties make under their own keys, at a loss `ε`, and that the final verifier does not notice, at a loss `ν`. This
file bounds their sum for own keys of ML-DSA-65 in the random oracle model, when code may compute anything on
signatures.

A run has two parts, each one program with calls to the hash, to other oracles and to the late parties' signers. The
first part is everything up to the step at which the old parties have stopped. It returns the committee's public key
and the state that the attacker holds or can compute. The second part is the code of the coalition and of the late
parties, from that state. The attack runs the second part under the simulator of `Common.Ladder`, which signs from
`A` and `t` by writing hash values of its own, and hands the result to the stock verifier with the true hash. The
signer is `Common.Stock`, with drawn nonces. The step from the 32 fresh bytes of hedged signing to drawn nonces costs
about `qs n / 2^256` more and is not covered here. All of `t` is public, `t₀` included, apart from the last claim. The
attack costs what the run's own code costs, so the claims have content only for cheap code. -/
noncomputable section
namespace LowerBounds.Resharing.Bytes
open Common Common.Ladder
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {f : ℕ}

/-- The own keys of `f` late parties: seed and matrix, and the secret. -/
abbrev OwnKeys (f : ℕ) := Fin f → (Rho × Mat) × Pair
/-- What is public of them: seed, matrix and all of `t`. -/
abbrev Shown (f : ℕ) := Fin f → (Rho × Mat) × Vec 6 Fq
def shown (k : OwnKeys f) : Shown f := fun i => ((k i).1, image (k i).1.2 (k i).2)

/-- The calls of a run: the hash, another oracle, or a signature of late party `i` on a formatted message. -/
abbrev Ask (Z : Type) (f : ℕ) := (Bytes ⊕ Z) ⊕ (Fin f × Bytes)
abbrev Reply (V : Z → Type) (f : ℕ) : Ask Z f → Type := Two (Two (fun _ => Out) V) fun _ => Option Sig

/-- True answers: the oracles, and the stock signer with at most `L` attempts. -/
def signer (L : ℕ) (k : OwnKeys f) : (x : Ask Z f) → (World.romWith ν).Prog (Reply V f x)
  | .inl y => call (R := Two (fun _ => Out) V) y
  | .inr (i, m) => Stock.sign (World.romWith ν).hash 55 L (k i).1 (k i).2 m

/-- Played answers, from public data: the hash with the written points on top, and simulated signatures. -/
def player (L : ℕ) (k : Shown f) : (x : Ask Z f) → Written → (World.romWith ν).Prog (Reply V f x × Written)
  | .inl (.inl y), T => (·, T) <$> overlay ν T y
  | .inl (.inr z), T => (·, T) <$> call (R := Two (fun _ => Out) V) (.inr z)
  | .inr (i, m), T => do simAttempts ν (k i).1.2 (k i).2 (← digest (overlay ν T) (.of (k i).1 (k i).2) m) T L

/-- A run in two parts. `X` is the state that passes from the first to the second. -/
structure Run (V : Z → Type) (f : ℕ) (X : Type) where
  before : Shown f → Prog (Ask Z f) (Reply V f) (PK × X)
  after : Shown f → PK × X → Prog (Ask Z f) (Reply V f) Sig

variable {X : Type}
/-- The first part makes at most `qh₀` calls of the hash and asks for `qs₀` signatures. From each state that it can
return, on any answers and draws, the second part makes at most `qh` and `qs`. -/
def Run.Counts (R : Run V f X) (qh₀ qs₀ qh qs : ℕ) : Prop := ∀ k,
  (R.before k).Calls (· matches .inl (.inl _)) qh₀ ∧ (R.before k).Calls Sum.isRight qs₀ ∧
  Leaves (fun x => (R.after k x).Calls (· matches .inl (.inl _)) qh ∧ (R.after k x).Calls Sum.isRight qs) (R.before k)

/-- The honest run succeeds if the stock verifier accepts on `m`, under a key that is no late party's own key. -/
def honest (κ : PMF (OwnKeys f)) (L : ℕ) (R : Run V f X) (m : Bytes) : (World.romWith ν).Prog Prop := do
  let k ← sample κ
  let x ← (R.before (shown k)).via (signer ν L k)
  let s ← (R.after (shown k) x).via (signer ν L k)
  pure ((← accepts (World.romWith ν).hash 55 x.1 m s) ∧ ∀ i, x.1.encode ≠ (PK.of (shown k i).1 (shown k i).2).encode)

/-- The attack: the second part is played with no secret key, and judged with the true hash. -/
def attack (κ : PMF (OwnKeys f)) (L : ℕ) (R : Run V f X) (m : Bytes) : (World.romWith ν).Prog Prop := do
  let k ← sample κ
  let x ← (R.before (shown k)).via (signer ν L k)
  let s ← (R.after (shown k) x).serve (player ν L (shown k)) []
  accepts (World.romWith ν).hash 55 x.1 m s.1

/-- The loss `ε + ν`, for `n` calls of the hash in all: a call that meets the point of an attempt, a matrix under
which some commitment is likely, and a collision on 64 bytes. -/
def loss (f L qh₀ qs₀ qh qs : ℕ) : ℝ :=
  let n : ℝ := qh₀ + (2 * L + 2) * qs₀ + qh + (2 * L + 2) * qs + 4
  2 * (L * qs) * n / 2 ^ 6142 + f / 2 ^ 395 + n * (n + f) / 2 ^ 512

/-- **Signatures as bytes.** Let the late parties' secrets have coefficients in `[-4, 4]` and their matrices be
uniform, and let the formatted message not have 768 bytes, since a written point has 64 + 768. Then the attack succeeds as often as the honest run, up to
the loss. Signatures made before, for anyone, change nothing. -/
def Claim : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (f : ℕ) (X : Type) (κ : PMF (OwnKeys f))
  (L qh₀ qs₀ qh qs : ℕ) (R : Run V f X) (m : Bytes),
  (∀ k ∈ κ.support, ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4) → (∀ i, κ.map (fun k => (k i).1.2) = unif Mat) →
  R.Counts qh₀ qs₀ qh qs → m.length ≠ 768 →
  (World.romWith ν).env.Pr (honest ν κ L R m) ≤ (World.romWith ν).env.Pr (attack ν κ L R m) + loss f L qh₀ qs₀ qh qs

/-- **Any matrices,** such as those of a fixed ExpandA. The chance of an irregular matrix replaces `f / 2^395`. -/
def ClaimAnyMatrix : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (f : ℕ) (X : Type)
  (κ : PMF (OwnKeys f)) (L qh₀ qs₀ qh qs : ℕ) (R : Run V f X) (m : Bytes),
  (∀ k ∈ κ.support, ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4) → R.Counts qh₀ qs₀ qh qs → m.length ≠ 768 →
  (World.romWith ν).env.Pr (honest ν κ L R m) ≤ (World.romWith ν).env.Pr (attack ν κ L R m) +
    (loss f L qh₀ qs₀ qh qs - f / 2 ^ 395) + (κ.toOuterMeasure {k | ∃ i, 1 < Regularity.fine (k i).1.2}).toReal

/-- **The calls of the attack.** The played part calls the true hash at most `qh + (L + 2) qs` times. -/
def ClaimCalls : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (f L qh qs : ℕ) (k : Shown f)
  (p : Prog (Ask Z f) (Reply V f) Sig), p.Calls (· matches .inl (.inl _)) qh → p.Calls Sum.isRight qs →
  (p.serve (player ν L k) []).Calls Sum.isLeft (qh + (L + 2) * qs)

/-- The loss for drawn nonces, 33 late parties, 1,000 attempts, `2^64` calls of the hash and `2^40` signatures in each part. At these
counts the step from hedged signing to drawn nonces, which is left out, costs about `2^-151`. -/
def Size : Prop := loss 33 1000 (2 ^ 64) (2 ^ 40) (2 ^ 64) (2 ^ 40) ≤ 1 / 2 ^ 380

/-! ## Keys that have not signed before, with the low part of `t` hidden -/

/-- The run reads of each `t` only the high part `t₁`, as in a stock public key. -/
def Run.HighOnly (R : Run V f X) : Prop := ∀ k k' : Shown f, (∀ i, (k i).1 = (k' i).1 ∧ high (k i).2 = high (k' i).2) →
  R.before k = R.before k' ∧ R.after k = R.after k'
/-- Answers for a part that asks for no signature. -/
def silent : (x : Ask Z f) → (World.romWith ν).Prog (Reply V f x)
  | .inl y => call (R := Two (fun _ => Out) V) y
  | .inr _ => pure none
/-- A stock key: a uniform seed and matrix, and a secret from the standard's distribution. -/
def stockKey : PMF ((Rho × Mat) × Pair) := (unif (Rho × Mat)).bind fun a => Stock.key.map (a, ·)
/-- The public vector of a stock key, and the same with a low part drawn afresh. -/
def trueLow : PMF ((Rho × Mat) × Vec 6 Fq) := stockKey.map fun k => (k.1, image k.1.2 k.2)
def drawnLow : PMF ((Rho × Mat) × Vec 6 Fq) := trueLow.bind fun k => (refill (high k.2)).map (k.1, ·)
/-- Both parts of the attack, for given public vectors. -/
def play (L : ℕ) (R : Run V f X) (m : Bytes) (k : Shown f) : (World.romWith ν).Prog Prop := do
  let x ← (R.before k).via (silent ν)
  let s ← (R.after k x).serve (player ν L k) []
  accepts (World.romWith ν).hash 55 x.1 m s.1
/-- The attack with hidden low parts: the run is under the true keys `k`, and the simulator uses vectors `k'` that the
attacker drew from the high parts alone. -/
def attackHidden (L : ℕ) (R : Run V f X) (m : Bytes) : (World.romWith ν).Prog Prop := do
  let k ← sample (each f fun _ => trueLow)
  let k' ← sample (each f fun i => (refill (high (k i).2)).map ((k i).1, ·))
  let x ← (R.before k).via (silent ν)
  let s ← (R.after k x).serve (player ν L k') []
  accepts (World.romWith ν).hash 55 x.1 m s.1
/-- The distinguisher for place `j`: earlier keys have drawn low parts, later keys true ones. -/
def embed (L : ℕ) (R : Run V f X) (m : Bytes) (j : Fin f) : (World.romWith ν).Distinguisher (Vec 6 Fq) := fun a t => do
  let k ← sample (each f fun i => if i < j then drawnLow else trueLow)
  play ν L R m (Function.update k j (a, t))
/-- The same, with the low part of the sample drawn afresh. -/
def embedDrawn (L : ℕ) (R : Run V f X) (m : Bytes) (j : Fin f) : (World.romWith ν).Distinguisher (Vec 6 Fq) :=
  fun a t => do embed ν L R m j a (← sample (refill (high t)))

/-- **Unused keys.** If the late parties' stock keys have signed nothing in the first part, the attack needs no `t₀`.
It costs two terms of ML-DSA-65's MLWE for each late party. -/
def ClaimHidden : Prop := ∀ (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (f : ℕ) (X : Type)
  (L qh₀ qh qs : ℕ) (R : Run V f X) (m : Bytes), R.HighOnly → R.Counts qh₀ 0 qh qs → m.length ≠ 768 →
  (World.romWith ν).env.Pr (honest ν (each f fun _ => stockKey) L R m) ≤
    (World.romWith ν).env.Pr (attackHidden ν L R m) + loss f L qh₀ 0 qh qs +
    ∑ j, ((World.romWith ν).mlwe65 (embed ν L R m j) - (World.romWith ν).mlwe65 (embedDrawn ν L R m j))

end LowerBounds.Resharing.Bytes
