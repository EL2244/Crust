import ExactSeeds.Statement.Carried
/-! # Further claims on the online game

These claims give numbers and links that the files on the online game leave open.

* `Tie` and `Joint`. A driver that tells no lie gets from the game what the steps on true values give. Many releases, with kept
  parts that pass from one message to another, lie near as many passes of the stock signer.
* `Often` and `Close`. One release lies within `2^-70` of a stock signature, under a premise on the matrix and a premise on the key and
  the hash. `Usual` says for how many matrices the first holds. No claim says for how many keys the second holds.
* `StandardKey`. The stock game shows `t₁` alone. `Statement.Standard` goes on to FIPS 204 as written.
* `StrongSizes`, `EightAtOnce` and `FactorRange`. The terms of the strong game, a schedule that spends more attempts, and the count
  of attempts at which the factor reaches 2.

The limits of `Statement.Online` hold here too: the engine is ideal, there is one key and no party, and the stock signer draws
its key and its nonces. -/
noncomputable section
namespace ExactSeeds.Further
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators

/-! ## Drivers that tell no lie -/

/-- A program that asks for steps of attempts, under a fixed function in place of the hash. -/
abbrev Asker := Prog (Empty ⊕ Ask) (Two (fun _ => Unit) Ask.Reply)
def ask (x : Ask) : Asker x.Reply := call (R := Two (fun _ => Unit) Ask.Reply) (Sum.inr x)
/-- The distribution of its result in the game, under the key `s`. -/
def played {α : Type} (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (P : Asker α) : PMF α :=
  law (Prod.fst <$> P.serve (host S (fun y => call y) (real (fixedHash H) S a s)) ⟨[], []⟩)
/-- Attempt number `j` on `msg`, on a new kept part or on that of the attempt `old`. It takes the steps in order, stops at a mark, and
gives its release. The flag says that it ended at the marks of its low part, so that its kept part is free. -/
def attemptOn (named : Vec 6 ℤ) (j : ℕ) (old : Option ℕ) (msg : Bytes) : Asker (Option Sig × Bool) := do
  let _ ← ask (.attempt old)
  let _ ← ask (.top j msg)
  if (← ask (.low j none)) ≠ some none then pure (none, true)
  else if (← ask (.nonce j none)) ≠ some none then pure (none, false)
  else do
    let _ ← ask (.window j named)
    pure ((← ask (.release j)).join, false)
/-- At most `n` attempts on one message, from number `j` on, up to the first release. A free kept part goes to the next attempt. -/
def signOn (S : Setting) (named : Vec 6 ℤ) (msg : Bytes) : ℕ → ℕ → Option ℕ → Asker (Option Sig)
  | 0, _, _ => pure none
  | n + 1, j, old => do
    let (o, free) ← attemptOn named j old msg
    o.elim (signOn S named msg n (j + 1) (if S.carry ∧ free then some j else none)) fun σ => pure (some σ)
/-- A user gives messages to attempts in turn, and picks each message after it has seen the earlier results. -/
abbrev User := Prog Bytes fun _ => Option Sig
/-- One attempt for a user. The state is the number of the attempt and the pool of attempts whose kept parts are free. The rule
`pick` names the part that is carried, whatever message it has served. A rule may hold parts back for later batches. -/
def pooled (S : Setting) (named : ℕ → Vec 6 ℤ) (pick : ℕ → List ℕ → Option ℕ) (msg : Bytes) (st : ℕ × List ℕ) :
    Asker (Option Sig × ℕ × List ℕ) := do
  let old := (pick st.1 st.2).filter fun j => S.carry ∧ j ∈ st.2
  let (o, free) ← attemptOn (named st.1) st.1 old msg
  pure (o, st.1 + 1, (if free then [st.1] else []) ++ st.2.filter fun j => some j ≠ old)
/-- The steps on true values, on a uniform nonce and a gate with a uniform hidden summand. -/
def single (H : Bytes → Out) (S : Setting) (A : Mat) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ) :
    Prog Empty (fun _ => Unit) (Option Sig) := do
  let y ← sample (nonce 5); let m ← sample (unif Gate)
  honest (fixedHash H) S.σ S.B A s mu y fun k => (m k).val + named k

/-- **The tie.** In the game, one attempt with no lie releases what `honest` gives, and a run of `n` attempts on one message
releases what `signing` gives. So `Exact`, `Online.Distribution` and `Online.Carried` speak of the game's own releases. -/
def Tie : Prop := ∀ (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (msg : Bytes) (named : Vec 6 ℤ) (n : ℕ),
  size s.2 ≤ 4 → (∀ k, 0 ≤ named k ∧ named k ≤ S.f * 1023) →
  let mu := digest (fixedHash H) (.of a (image a.2 s)) msg
  played H S a s (Prod.fst <$> attemptOn named 0 none msg) = law (mu >>= fun mu => single H S a.2 s mu named) ∧
  played H S a s (signOn S named msg n 0 none) = law (mu >>= fun mu => signing (fixedHash H) S a.2 s mu named n none)
/-- **Many releases together.** A user drives at most `N` attempts with no lie, on messages of its choice, and kept parts pass
between messages by any fixed rule on the pool. All that it gets lies within `N (0.195356 δ + ε_w + 2 ε_k)` of what it gets from as many single
passes of the stock signer. A user may run the signer's loop on each message, so this covers the joint distribution of many
signatures. It sees a signature or a refusal for each attempt, and no mark. -/
def Joint : Prop := ∀ (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (named : ℕ → Vec 6 ℤ)
    (pick : ℕ → List ℕ → Option ℕ) (α : Type) (U : User α) (N : ℕ),
  size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ j k, 0 ≤ named j k ∧ named j k ≤ S.f * 1023) → U.Calls (fun _ => true) N →
  statDist (played H S a s (Prod.fst <$> U.serve (pooled S named pick) (0, [])))
      (law (U.via (Stock.sign (fixedHash H) 55 1 a s))) ≤
    N * (0.195356 * S.σ.delta + wide S.B a.2 + if S.carry then 2 * kept a.2 else 0)

/-! ## The distance in numbers -/

/-- `p`, the chance that a stock pass signs. -/
def chance (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes) : ℝ :=
  ((law (Stock.attempt (fixedHash H) 55 A s mu)).toOuterMeasure {x | x ≠ none}).toReal
/-- The mean size of the 1,536 coefficients of `c t₀`, for the challenge `c` of the high bits `w₁`. -/
def spread (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) (w1 : Tops) : ℝ :=
  (∑ k, |scale (sampleInBall (H (take 48 (H (mu ++ w1Encode w1))))) (low t) k| : ℤ) / 1536
/-- The share of values `w₁` whose challenge is *calm*: `c t₀` has a mean size of at most 14,000, which gives about 41 hints. -/
def calm (H : Bytes → Out) (t : Vec 6 Fq) (mu : Bytes) : ℝ := 𝔼 w1, if spread H t mu w1 ≤ 14000 then 1 else 0
/-- The premise on the matrix: `ε + ε_w + 2 ε_k ≤ 2^-80`, for gates with values in `[0, B]`. -/
def Regular (B : ℕ) (A : Mat) : Prop := fine A + wide B A + 2 * kept A ≤ 1 / 2 ^ 80
/-- For `f ≤ 12`, all matrices but a share of `2^-116` meet the premise. For a given matrix nobody can compute these terms. -/
def Usual : Prop := ∀ f ≤ 12, 𝔼 A, (if Regular ((f + 1) * 1023) A then 0 else 1 : ℝ) ≤ 1 / 2 ^ 116
/-- **A stock pass signs often** if challenges are calm. Both norm tests pass with chance 0.1953 on uniform values, and the
exponential bounds the chance of more than 55 hints. It is 0.041 at a mean size of 13,200, which is usual for a uniform `t₀`, and
0.091 at 14,000. The share of calm challenges is a premise on the key and the hash, and it is zero for some pairs. -/
def Often : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  0.1953 * (𝔼 w1, max 0 (1 - Real.exp (spread H (image A s) mu w1 / 1022 - 16.1))) - fine A / 2 ≤ chance H A s mu ∧
  0.177 * calm H (image A s) mu - fine A / 2 ≤ chance H A s mu
/-- **Within `2^-70`.** Take the design's slots and a matrix that meets the premise. Let a stock pass sign with chance at least
0.132, or let three quarters of the challenges be calm. Then a release on a nonce of its own lies within `2^-70` of a stock
signature, and the result of `n` attempts on one message from a new nonce, with kept parts carried or not, lies as near to that of `n` stock passes. -/
def Close : Prop := ∀ (H : Bytes → Out) (f : ℕ) (carry : Bool) (A : Mat) (s : Pair) (mu : Bytes) (named : Vec 6 ℤ) (n : ℕ),
  let S : Setting := ⟨design, f, carry⟩
  let stock := Stock.attempt (fixedHash H) 55 A s mu
  size s.1 ≤ 4 → size s.2 ≤ 4 → (∀ k, 0 ≤ named k ∧ named k ≤ f * 1023) → Regular S.B A →
  0.132 ≤ chance H A s mu ∨ 3 / 4 ≤ calm H (image A s) mu →
  statDist (given (law (single H S A s mu named)) (· ≠ none)) (given (law stock) (· ≠ none)) ≤ 1 / 2 ^ 70 ∧
  statDist (law (signing (fixedHash H) S A s mu named n none)) (law (firstSome stock n)) ≤ 1 / 2 ^ 70
/-- At the design's slots and such a matrix, each attempt adds at most `0.12 · 2^-70` to the bound of `Joint`, with no premise on `p`.
Over `5.14 · 2^64` attempts this comes to about 1%. The `2^-70` of `Close` is for one signature. -/
def JointSize : Prop := ∀ (f : ℕ) (carry : Bool) (A : Mat),
  let S : Setting := ⟨design, f, carry⟩
  Regular S.B A → 0.195356 * S.σ.delta + wide S.B A + (if S.carry then 2 * kept A else 0) ≤ 0.12 / 2 ^ 70

/-! ## The standard's public key -/

/-- The terms of one attempt in the strong game. -/
def strongTerm (S : Setting) (L : ℕ) (A : Mat) : ℝ := S.term A + ((L + 1) / 2 ^ 3600 + fine A / 2 + wide S.B A)
/-- **With the standard's public key.** The forger of the online game, which sees all of `t`, gives a forger of the stock signer
whose key shows `t₁` alone. `Common.LowBits` asks `M` more signatures on random messages with the prefix `pre`, and solves for `t₀`.
The terms of that step are its own: the chance of an atypical key or matrix, which is a premise on the fixed functions, the
cone term (under `2^-256` at `M = 2^38`, above 1 for `M` under about `2^37.5`) and the guess of a probed message.
`LowerBounds.Exact.StandardKey` says more on them. The stock signer still draws its key and its nonces. -/
def StandardKey : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (S : Setting) (N L M : ℕ)
    (B : Forger (.plain H expandA)) (pre : Bytes) (solver : LowBits.Solver), Starts _ B N → S.σ.delta < 1 →
  let W : World := .plain H expandA
  let C := LowBits.reduce W pre solver M (toStock W S L B)
  let step : ℝ := LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512
  W.Pr (game W S false B) ≤ S.theta ^ N *
    (W.euf65 false (L + 1) C + step + (𝔼 rho, min 1 (N * S.term (expandA rho))) + N / 2 ^ 299) ∧
  W.Pr (game W S true B) ≤ S.theta ^ N *
    (W.suf65 false (L + 1) C + step + (𝔼 rho, min 1 (N * strongTerm S L (expandA rho))) + N / 2 ^ 299)

/-! ## Sizes -/

/-- The mean of a middle term of `N` attempts, over a uniform ExpandA. -/
def middle (N : ℕ) (term : Mat → ℝ) : ℝ := 𝔼 e : Rho → Mat, 𝔼 rho, min 1 (N * term (e rho))
/-- **The strong game.** At the count of `Online.Sizes` its middle term has mean under `2^-130`, or `2^-151` if nothing is carried. -/
def StrongSizes : Prop := ∀ (f N L : ℕ) (carry : Bool), f ≤ 12 → (N : ℝ) ≤ 5.14 * 2 ^ 64 → L + 1 ≤ 2 ^ 64 →
  middle N (strongTerm ⟨design, f, carry⟩ L) ≤ if carry then 1 / 2 ^ 130 else 1 / 2 ^ 151
/-- **Eight attempts at once** spend about 9.72 attempts for each signature (computed, not claimed). At `9.73 · 2^64` attempts
the factor is under 1.13. The middle terms have means under `2^-129`, or `2^-151` and `2^-150` if nothing is carried. -/
def EightAtOnce : Prop := ∀ (f N L : ℕ) (carry : Bool), f ≤ 12 → (N : ℝ) ≤ 9.73 * 2 ^ 64 → L + 1 ≤ 2 ^ 64 →
  let S : Setting := ⟨design, f, carry⟩
  S.theta ^ N ≤ 1.13 ∧ middle N S.term ≤ (if carry then 1 / 2 ^ 129 else 1 / 2 ^ 151) ∧
    middle N (strongTerm S L) ≤ if carry then 1 / 2 ^ 129 else 1 / 2 ^ 150
/-- **The range of the factor.** `N` counts all attempts, those that the adversary wastes too. At the design's slots the factor
reaches 2 between `0.91 · 2^70` and `2^70` attempts, and `2^128` by `2^77` attempts, where the bound has no use. -/
def FactorRange : Prop := ∀ (f N : ℕ) (carry : Bool),
  let S : Setting := ⟨design, f, carry⟩
  ((N : ℝ) ≤ 0.91 * 2 ^ 70 → S.theta ^ N ≤ 2) ∧ (2 ^ 70 ≤ N → 2 ≤ S.theta ^ N) ∧ (2 ^ 77 ≤ N → 2 ^ 128 ≤ S.theta ^ N)
end ExactSeeds.Further
