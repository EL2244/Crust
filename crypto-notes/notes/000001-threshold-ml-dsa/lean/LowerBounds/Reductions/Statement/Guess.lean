import Common.Lattice
import Common.Hardness
import LowerBounds.Reductions.Statement.Shown
/-! # A reduction that answers a token once must guess the request

A one-round signer can work from *tokens*. Write `Ā = [A | I]`, and let `t = Ā k` be the honest signer's part of the key.
Before the message this signer publishes `D = Ā R` and `d = Ā r`, for a secret matrix `R` with `m` columns and a secret
vector `r`. An *offer* puts a request to the oracles, which return a vector `u` of `m` ring elements with binary
coefficients and a challenge `c`. An answer `x` is valid if it is short and `Ā x = d + D u + c t`. A token is answered once.

A natural proof fixes one offer when it makes the token, and loses the chance of guessing which offer the adversary will
request. The claims say that a reduction which runs the adversary once cannot do much better, if its oracle answers are
nearly uniform and it opens each real token on one nonce. An adversary makes `Q`
offers, requests a uniform one, and finds `k` by exhaustive search if the answer is valid. A program `M` stands in for it
with no search. `M` copies the state of the reduction and asks each copy for the answer to one offer. If all valid answers
have the form `x = r + R u + c k`, and their points `(1, u, c)` lie on no hyperplane, then linear algebra over
`K = ℚ[X]/(X^256 + 1)` gives `k`. Points seldom crowd on a hyperplane, so `M` fails only if few offers have a valid answer,
and then the request seldom falls among them.

The claims bound probabilities of explicit programs, and running time is no part of the model. They have content because
`M` reads `k` from a solver of linear systems that sees only points and answers. It takes about `2 Q` steps of the
reduction, one exact solve, and the run of `rest`.

The problem has no interaction. `M` copies the whole state, so a signing oracle or a one-more oracle inside it would be
copied with its secret, and assumptions of that kind lie outside. A hash table in the first state, which all copies share,
is allowed. Outside are also rewinding, a trapdoor for `Ā`, rounded tokens,
wider digits, several attempts on a token, other formats than 6 by 5, and Gaussian columns with no cut on their tails. Neither the verifier
nor the game of unforgeability appears: the events `forged` and `wins` and the program `rest` are free. The two errors are
hypotheses on the reduction and no named problems, so the claims give no level in bits. -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset
open scoped ENNReal
variable {m n Q : ℕ} {X α : Type} {Y : X → Type}

/-! ## Few points on a hyperplane -/

/-- The point `(1, u, c)` lies on the hyperplane `a₀ + ⟨u, a⟩ + c a₁ = 0`. -/
def OnPlane {F : Type} [Field F] (a : F × (Fin m → F) × F) (u : Fin m → F) (c : F) : Prop :=
  a.1 + ∑ j, u j * a.2.1 j + c * a.2.2 = 0
/-- Some `k` of the values are equal. -/
def Share (k : ℕ) (c : Fin Q → α) : Prop := ∃ x, k ≤ #{i | c i = x}

/-- **Few points on a hyperplane, over any field.** Fix `Q` challenges of which no `ν + 1` are equal. Draw all entries of
the vectors `u i` independently, so that no value has a chance above `η`. Then some hyperplane through 0 holds more than `ν`
of the points `(1, u i, c i)` with chance at most `C(Q, ν + 1) 2^(ν + 1) η^(ν - m)`. -/
def FewOnPlane : Prop :=
  ∀ (F : Type) [Field F] (m Q ν : ℕ) (entry : PMF F) (η : ℝ≥0∞) (c : Fin Q → F), (∀ x, entry x ≤ η) → ¬ Share (ν + 1) c →
    chance (each Q fun _ => each m fun _ => entry) (fun u => ∃ a ≠ 0, ν < #{i | OnPlane a (u i) (c i)}) ≤
      Q.choose (ν + 1) * 2 ^ (ν + 1) * η ^ (ν - m)

/-- Values that pass through seeds: each of `Q` draws takes a seed, and a random function maps seeds to values. Two draws
with the same seed get the same value. -/
def hashed {S : Type} [Fintype S] (Q : ℕ) (seed : PMF S) (value : PMF α) : PMF (Fin Q → α) := do
  let s ← each Q fun _ => seed
  let g ← indep fun _ : S => value
  pure fun i => g (s i)

/-- **Few equal challenges.** If no seed has a chance above `ρ` and no value a chance above `κ`, then `k + 1` of the values
are equal with chance at most `C(Q, k + 1) (κ + k ρ)^k`. -/
def FewShare : Prop :=
  ∀ (S α : Type) [Fintype S] (Q k : ℕ) (seed : PMF S) (value : PMF α) (ρ κ : ℝ≥0∞), (∀ s, seed s ≤ ρ) →
    (∀ x, value x ≤ κ) → chance (hashed Q seed value) (Share (k + 1)) ≤ Q.choose (k + 1) * (κ + k * ρ) ^ k

/-- What the oracles return for an offer: the vector `u` and the challenge `c`. -/
structure Offer (m : ℕ) where (u : Fin m → Fin 256 → ℤ) (c : Fin 256 → ℤ)
/-- `r + ∑ⱼ uⱼ Rⱼ + c k`, for vectors of `n` elements of `S[X]/(X^256 + 1)`. -/
def combine {S : Type} [CommRing S] (o : Offer m) (r : Vec n S) (R : Fin m → Vec n S) (k : Vec n S) : Vec n S :=
  r + ∑ j, scale (o.u j) (R j) + scale o.c k
/-- Some hyperplane through 0 over `K` holds more than `ν` of the points. An element of `K` is a `Vec 1 ℚ`. -/
def Crowded (ν : ℕ) (o : Fin Q → Offer m) : Prop :=
  ∃ a : Vec 1 ℚ × (Fin m → Vec 1 ℚ) × Vec 1 ℚ, a ≠ 0 ∧ ν < #{i | combine (o i) a.1 a.2.1 a.2.2 = 0}
/-- A uniform ring element with binary coefficients. -/
def binary : PMF (Fin 256 → ℤ) := (fun b k => (b k).val) <$> unif (Fin 256 → Fin 2)
/-- `Q` offers under uniform oracle answers. Each `u` is uniform and binary. Each `c` comes from a uniform seed `c~` of 48
bytes, by SampleInBall on a uniform stream for each seed. Among `2^198` offers some seeds collide. -/
def ideal (m Q : ℕ) : PMF (Fin Q → Offer m) := do
  let c ← hashed Q (unif Seed) ballLaw
  let u ← each Q fun _ => each m fun _ => binary
  pure fun i => ⟨u i, c i⟩

/-- **Few points on a hyperplane, for ML-DSA-65.** Among at most `2^198` offers under uniform answers, no hyperplane holds
more than `5 m + 10` points, but for a chance of `2^-200`. -/
def FewOnPlane65 : Prop :=
  ∀ m Q : ℕ, 1 ≤ m → Q ≤ 2 ^ 198 → chance (ideal m Q) (Crowded (5 * m + 10)) ≤ 1 / 2 ^ 200

/-! ## Tokens, and the side that answers the adversary -/

/-- The matrix and the honest signer's part `t` of the key. -/
structure Key where (A : Mat) (t : Vec 6 Fq)
/-- A token `(D, d)`. -/
structure Token (m : ℕ) where (D : Fin m → Vec 6 Fq) (d : Vec 6 Fq)
/-- The adversary's calls. `offer a i` puts the `i`-th request on token `a` to the oracles, on a message with a new digest
`μ`, and `request a i` asks the honest signer to answer it. `other` stands for all else: hash queries, and the key parts of the corrupt signers. -/
inductive Call (X : Type) | key | token | offer (a i : ℕ) | request (a i : ℕ) | other (x : X)
/-- The replies. A signer that refuses gives an answer that is not valid. -/
abbrev Reply (m : ℕ) (Y : X → Type) : Call X → Type
  | .key => Key | .token => Token m | .offer .. => Offer m | .request .. => Pair | .other x => Y x
abbrev Adversary (m : ℕ) (Y : X → Type) := Prog (Call X) (Reply m Y)
/-- Makes offer `i` on token `a`. -/
def offer (a i : ℕ) : Adversary m Y (Offer m) := call (R := Reply m Y) (.offer a i)
/-- Requests the answer to offer `i` on token `a`. -/
def request (a i : ℕ) : Adversary m Y Pair := call (R := Reply m Y) (.request a i)

/-- The side that answers: the honest signer with true oracles, or a reduction that plays them. Its first state holds its
coins and the instance of its problem, with no secret oracle, so each reply is a function of the state. It sees the adversary's calls alone, once
and in order. -/
structure Host (m : ℕ) (Y : X → Type) where
  σ : Type
  start : PMF σ
  step : (x : Call X) → σ → Reply m Y x × σ
/-- The adversary's result and the host's last state, from the state `s`. -/
def Host.run (B : Host m Y) (p : Adversary m Y α) (s : B.σ) : PMF (α × B.σ) := lawWith (fun x s => pure (B.step x s)) p s
/-- The same for a whole run. What the host wins or outputs is a function of this pair. -/
def Host.law (B : Host m Y) (p : Adversary m Y α) : PMF (α × B.σ) := B.start.bind (B.run p)

/-- Both parts of `x` have coefficients of size at most `b`. -/
def Short (b : ℕ) (x : Pair) : Prop := size x.1 ≤ b ∧ size x.2 ≤ b
/-- `R` and `k` have size at most `b` and the images `D` and `t`. A token is *real* if it has such an opening. -/
def Opens (b : ℕ) (key : Key) (tok : Token m) (R : Fin m → Pair) (k : Pair) : Prop :=
  (∀ j, Short b (R j) ∧ image key.A (R j) = tok.D j) ∧ Short b k ∧ image key.A k = key.t
/-- Exhaustive search: the `k` of some opening, if the token is real. -/
def search (b : ℕ) (key : Key) (tok : Token m) : Option Pair :=
  if h : ∃ k R, Opens b key tok R k then some h.choose else none
/-- **One opening.** If `Ā` has no kernel vector of size up to `2 b` but zero, a token has at most one opening. -/
def OneOpening : Prop :=
  ∀ (m b : ℕ) (key : Key) (tok : Token m), (∀ x, Short (2 * b) x → image key.A x = 0 → x = 0) →
    ∀ R k R' k', Opens b key tok R k → Opens b key tok R' k' → R = R' ∧ k = k'

/-- The unknowns `r`, `R` and `k`, over the integers or over the rationals. -/
structure Unknowns (m : ℕ) (S : Type) where (r : Vec 5 S × Vec 6 S) (R : Fin m → Vec 5 S × Vec 6 S) (k : Vec 5 S × Vec 6 S)
/-- `r + R u + c k`. -/
def Unknowns.at {S : Type} [CommRing S] (z : Unknowns m S) (o : Offer m) : Vec 5 S × Vec 6 S :=
  (combine o z.r.1 (fun j => (z.R j).1) z.k.1, combine o z.r.2 (fun j => (z.R j).2) z.k.2)
/-- `z` solves the equations `r + R u + c k = x` over `K`, one for each pair of an offer and an answer `x`. -/
def Solves (z : Unknowns m ℚ) (E : Finset (Offer m × Pair)) : Prop :=
  ∀ e ∈ E, z.at e.1 = (fun i => (e.2.1 i : ℚ), fun i => (e.2.2 i : ℚ))
/-- A solver of linear systems, such as Gaussian elimination: it gives some solution if there is one. -/
def IsSolver (solve : Finset (Offer m × Pair) → Unknowns m ℚ) : Prop := ∀ E, (∃ z, Solves z E) → Solves (solve E) E
/-- Rounds each coefficient down. -/
def toInt (x : Vec 5 ℚ × Vec 6 ℚ) : Pair := (fun i => ⌊x.1 i⌋, fun i => ⌊x.2 i⌋)

/-- A token with its key and the `Q` offers made on it, and its number `a` among the tokens. -/
structure View (m Q : ℕ) where (key : Key) (a : ℕ) (tok : Token m) (offer : Fin Q → Offer m)
/-- `x` is a valid answer to offer `i`: it has size at most `b`, and `Ā x = d + D u + c t`. -/
def View.Valid (v : View m Q) (b : ℕ) (i : Fin Q) (x : Pair) : Prop :=
  Short b x ∧ image v.key.A x = combine (v.offer i) v.tok.d v.tok.D v.key.t

namespace Host
variable (B : Host m Y) (solve : Finset (Offer m × Pair) → Unknowns m ℚ) (bx bk : ℕ) (v : View m Q) (s : B.σ)
/-- The answer that a copy of the state `s` gives to offer `i`. -/
def answer (i : Fin Q) : Pair := (B.step (.request v.a i) s).1
/-- The offers that get a valid answer from a copy of `s`. -/
def answered : Finset (Fin Q) := {i | v.Valid bx i (B.answer v s i)}
/-- *One nonce*: under each opening `(R, k)` of the token, `x - R u - c k` is the same for all valid answers `x`. No claim
bounds the chance that this fails. It follows from MSIS only for a host that knows `R` and `k`. It fails for every host
that answers many spread offers on a token with two openings, so `bk` must be small enough to make openings unique. -/
def OneNonce : Prop :=
  ∀ R k, Opens bk v.key v.tok R k → ∃ r, ∀ i ∈ B.answered bx v s, B.answer v s i = (⟨r, R, k⟩ : Unknowns m ℤ).at (v.offer i)
/-- Solves the equations of the valid answers, rounds, and keeps `k` if the result opens the token. -/
def extract : Option Pair :=
  let z := solve ((B.answered bx v s).image fun i => (v.offer i, B.answer v s i))
  if Opens bk v.key v.tok (fun j => toInt (z.R j)) (toInt z.k) then some (toInt z.k) else none
end Host

/-! ## One token -/

/-- Asks for the key and one token, and makes `Q` offers on it. -/
def opening (Q : ℕ) : Adversary m Y (View m Q) := do
  let key ← call .key
  let tok ← call .token
  let o ← each Q fun i => offer 0 i
  pure ⟨key, 0, tok, o⟩

variable (Q) [NeZero Q] (bx bk : ℕ) (rest : Key → Option Pair → Adversary m Y α)
/-- The adversary. It requests a uniform offer, and searches for `k` if the answer is valid. `rest` is any program, which
is meant to sign a new message if it gets `k` and to stop if not. -/
def guesser : Adversary m Y α := do
  let v ← opening Q
  let j ← sample (unif (Fin Q))
  let x ← request v.a j
  rest v.key (if v.Valid bx j x then search bk v.key v.tok else none)
/-- The program `M`. It runs the host, plays the adversary, and solves in place of the search if more than `ν` offers have a
valid answer. -/
def Host.standIn (B : Host m Y) (solve : Finset (Offer m × Pair) → Unknowns m ℚ) (ν : ℕ)
    (rest : Key → Option Pair → Adversary m Y α) : PMF (α × B.σ) := do
  let (v, s) ← B.law (opening Q)
  let j ← unif (Fin Q)
  let J := B.answered bx v s
  B.run (rest v.key (if j ∈ J ∧ ν < #J then B.extract solve bx bk v s else none)) (B.step (.request v.a j) s).2
/-- The error `ε_st`: the distance of the host's answers to the offers from uniform ones. -/
def Host.nearUniform (B : Host m Y) : ℝ := statDist ((B.law (opening Q)).map (·.1.offer)) (ideal m Q)
/-- The error `ε_kf`: the chance that *one nonce* fails before the request. -/
def Host.twoNonces (B : Host m Y) : ℝ := (chance (B.law (opening Q)) fun r => ¬ B.OneNonce bx bk r.1 r.2).toReal

/-- **`M` stands in for the adversary.** For any `ν`, the host's run with the adversary and the run of `M` differ by at most
`ν/Q`, the chance of a crowded hyperplane and the chance that *one nonce* fails. -/
def StandsIn : Prop :=
  ∀ (m Q bx bk ν : ℕ) [NeZero Q] (X α : Type) (Y : X → Type) (B : Host m Y) (rest : Key → Option Pair → Adversary m Y α)
    (solve : Finset (Offer m × Pair) → Unknowns m ℚ), IsSolver solve →
    statDist (B.law (guesser Q bx bk rest)) (B.standIn Q bx bk solve ν rest) ≤
      ν / Q + (chance (B.law (opening Q)) fun r => Crowded ν r.1.offer).toReal + B.twoNonces Q bx bk

/-- **The loss on one token.** With `ν = 5 m + 10` and `Q ≤ 2^198`, a reduction wins with the adversary and `M` wins alone
with chances that differ by at most `ν/Q + ε_st + ε_kf + 2^-200`, in any game that reads the last state. -/
def LossOnToken : Prop :=
  ∀ (m Q bx bk : ℕ) [NeZero Q] (X α : Type) (Y : X → Type) (B : Host m Y) (rest : Key → Option Pair → Adversary m Y α)
    (solve : Finset (Offer m × Pair) → Unknowns m ℚ), IsSolver solve → 1 ≤ m → Q ≤ 2 ^ 198 →
    statDist (B.law (guesser Q bx bk rest)) (B.standIn Q bx bk solve (5 * m + 10) rest) ≤
      (5 * m + 10) / Q + B.nearUniform Q + B.twoNonces Q bx bk + 1 / 2 ^ 200

/-- The honest side, as the adversary needs it. Its token is real, it answers each offer validly but for a chance `ε`, and
`rest` forges with the `k` of an opening. -/
def Host.Honest (H : Host m Y) (rest : Key → Option Pair → Adversary m Y α) (forged : α × H.σ → Prop) (ε : ℝ≥0∞) : Prop :=
  (∀ r ∈ (H.law (opening Q)).support, (∃ k R, Opens bk r.1.key r.1.tok R k) ∧ ∀ (j : Fin Q) R k,
    Opens bk r.1.key r.1.tok R k → ∀ out ∈ (H.run (rest r.1.key (some k)) (H.step (.request r.1.a j) r.2).2).support, forged out) ∧
  ∀ j, chance (H.law (opening Q)) (fun r => j ∉ H.answered bx r.1 r.2) ≤ ε

/-- **The adversary forges** against the honest side, but for the chance `ε` of a refusal. -/
def GuesserForges : Prop :=
  ∀ (m Q bx bk : ℕ) [NeZero Q] (X α : Type) (Y : X → Type) (H : Host m Y) (rest : Key → Option Pair → Adversary m Y α)
    (forged : α × H.σ → Prop) (ε : ℝ≥0∞), H.Honest Q bx bk rest forged ε →
    chance (H.law (guesser Q bx bk rest)) (fun out => ¬ forged out) ≤ ε

/-- **The factors.** Let a proof bound the chance of a forgery, for this adversary, by `ε₀` plus a sum over reductions
`B i`, each with a factor `F i` on its advantage. The advantage is the distance of the chance to win from `base i`, which is 0
for a search and 1/2 for a hidden bit. Then the same sum for the programs `M`, with `ν/Q + ε_st + ε_kf + 2^-200` added to
each advantage, is at least `1 - ε - ε₀`. If `ε + ε₀` is small, and the advantages of `M` and both errors lie below `ν/Q`, the
factors sum to `Q/ν` or more, up to a small constant. Each step of a chain of games must be in the sum, since a step that is left in `ε₀` can make it near 1. -/
def LossFactor : Prop :=
  ∀ (m Q bx bk : ℕ) [NeZero Q] (X α ι : Type) [Fintype ι] (Y : X → Type) (H : Host m Y) (B : ι → Host m Y)
    (rest : Key → Option Pair → Adversary m Y α) (solve : Finset (Offer m × Pair) → Unknowns m ℚ)
    (forged : α × H.σ → Prop) (wins : ∀ i, α × (B i).σ → Prop) (base F : ι → ℝ) (ε ε₀ : ℝ),
    IsSolver solve → 1 ≤ m → Q ≤ 2 ^ 198 → 0 ≤ ε → (∀ i, 0 ≤ F i) → H.Honest Q bx bk rest forged (.ofReal ε) →
    (chance (H.law (guesser Q bx bk rest)) forged).toReal ≤
      ∑ i, F i * |(chance ((B i).law (guesser Q bx bk rest)) (wins i)).toReal - base i| + ε₀ →
    1 - ε - ε₀ ≤ ∑ i, F i * (|(chance ((B i).standIn Q bx bk solve (5 * m + 10) rest) (wins i)).toReal - base i| +
      ((5 * m + 10) / Q + (B i).nearUniform Q + (B i).twoNonces Q bx bk + 1 / 2 ^ 200))
end LowerBounds.Reductions.Guess
