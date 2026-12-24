import LowerBounds.Reductions.Statement.Guess
/-! # Many tokens at once

With `n` tokens open at once, a reduction must also guess the token, when it makes the tokens: it learns the target at
the first offer. The adversary draws a target among the tokens. It makes
`Q` offers on the target and `P` offers on each other token. It requests a uniform offer of each other token in turn, stops
at the first answer that is not valid, and then treats the target as it would a single token.

`M` again stands in for the adversary with no search. From the state after the last token it first tries `N` *branches*, in
each of which another token is the target. A branch that reaches the request on `M`'s own target with more than `ν` valid
answers gives the key of that token. If branches seldom do so for several tokens, the reduction seldom answers all of them,
since each then gets a valid answer with chance at most `ν/P = 1/2`. -/
noncomputable section
namespace LowerBounds.Reductions.Guess
open Common Classical Finset
open scoped ENNReal
variable {m n : ℕ} {X α β : Type} {Y : X → Type}

/-- The key and `n` tokens. -/
structure Batch (m n : ℕ) where (key : Key) (tok : Fin n → Token m)
/-- Token `a` with the offers `o`. -/
def Batch.view {Q : ℕ} (g : Batch m n) (a : Fin n) (o : Fin Q → Offer m) : View m Q := ⟨g.key, a, g.tok a, o⟩
/-- Asks for the key and `n` tokens. -/
def batch (n : ℕ) : Adversary m Y (Batch m n) := do
  let key ← call .key
  let tok ← each n fun _ => call (R := Reply m Y) .token
  pure ⟨key, tok⟩
/-- The offers on the target, and those on each other token. -/
structure Offers (m n Q P : ℕ) where (target : Fin Q → Offer m) (other : Fin n → Fin P → Offer m)
/-- The tokens other than `t`, in order. -/
def others (t : Fin n) : List (Fin n) := (List.finRange n).filter (· ≠ t)
/-- Those of them that come before `a`. -/
def before (t a : Fin n) : List (Fin n) := (others t).takeWhile (· ≠ a)
/-- The first value other than `none` among at most `N` independent draws. -/
def retry (p : PMF (Option β)) : ℕ → PMF (Option β)
  | 0 => pure none
  | N + 1 => do (← p).elim (retry p N) fun b => pure (some b)

variable (Q P : ℕ) [NeZero n] [NeZero Q] [NeZero P] (bx bk : ℕ)
/-- Makes `Q` offers on the target `t` and `P` on each other token. The row of `t` in `other` is not used. -/
def offers (t : Fin n) : Adversary m Y (Offers m n Q P) := do
  let o ← each Q fun i => offer t i
  let o' ← each n fun a => if a = t then pure fun _ => ⟨0, 0⟩ else each P fun i => offer a i
  pure ⟨o, o'⟩
/-- Requests a uniform offer of each listed token in turn, and stops at the first answer that is not valid. The result says
whether all were valid. -/
def sweep {P : ℕ} [NeZero P] (bx : ℕ) (g : Batch m n) (o : Fin n → Fin P → Offer m) : List (Fin n) → Adversary m Y Prop
  | [] => pure True
  | a :: l => do
    let i ← sample (unif (Fin P))
    let x ← request a i
    if (g.view a (o a)).Valid bx i x then sweep bx g o l else pure False
/-- The offers for the target `t`, then the requests on the tokens of `l`. -/
def approach (g : Batch m n) (t : Fin n) (l : List (Fin n)) : Adversary m Y (Offers m n Q P × Prop) := do
  let o ← offers Q P t
  pure (o, ← sweep bx g o.other l)

/-- The adversary for `n` tokens. -/
def guesserMany (n : ℕ) [NeZero n] (rest : Key → Option Pair → Adversary m Y α) : Adversary m Y α := do
  let g ← batch n
  let t ← sample (unif (Fin n))
  let (o, ok) ← approach Q P bx g t (others t)
  if ok then do
    let j ← sample (unif (Fin Q))
    let x ← request t j
    rest g.key (if (g.view t o.target).Valid bx j x then search bk g.key (g.tok t) else none)
  else rest g.key none

namespace Host
variable (B : Host m Y) (solve : Finset (Offer m × Pair) → Unknowns m ℚ) (ν : ℕ)
/-- One branch for the token `a`, from the state `s₀` after the last token. It draws a target and plays the adversary up to
the request on `a`. If it gets there with more than `ν` valid answers, it gives the result of solving. -/
def branch (g : Batch m n) (s₀ : B.σ) (a : Fin n) : PMF (Option (Option Pair)) := do
  let t ← unif (Fin n)
  let ((o, ok), s) ← B.run (approach Q P bx g t (before t a)) s₀
  let v := g.view a (o.other a)
  pure (if t ≠ a ∧ ok ∧ ν < #(B.answered bx v s) then some (B.extract solve bx bk v s) else none)
/-- The program `M` for `n` tokens. It takes the key from a branch if one succeeds, and else solves on the target. -/
def standInMany (n N : ℕ) [NeZero n] (rest : Key → Option Pair → Adversary m Y α) : PMF (α × B.σ) := do
  let (g, s₀) ← B.law (batch n)
  let t ← unif (Fin n)
  let found ← retry (B.branch Q P bx bk solve ν g s₀ t) N
  let ((o, ok), s) ← B.run (approach Q P bx g t (others t)) s₀
  if ok then do
    let j ← unif (Fin Q)
    let v := g.view t o.target
    let J := B.answered bx v s
    B.run (rest g.key (if j ∈ J then found.getD (if ν < #J then B.extract solve bx bk v s else none) else none))
      (B.step (.request t j) s).2
  else B.run (rest g.key none) s

/-- The adversary's run with the target `t` up to the request on `t`: the view of `t`, whether the run gets there, and the
state of the host. -/
def atTarget (t : Fin n) : PMF ((View m Q × Prop) × B.σ) := B.law do
  let g ← batch n
  let (o, ok) ← approach Q P bx g t (others t)
  pure (g.view t o.target, ok)
/-- The same run up to the request on another token `a`. -/
def atOther (t a : Fin n) : PMF ((View m P × Prop) × B.σ) := B.law do
  let g ← batch n
  let (o, ok) ← approach Q P bx g t (before t a)
  pure (g.view a (o.other a), ok)

/-- In each run of the adversary and for each token, the offers are within `εst` of uniform answers, and *one nonce* fails at
the request with chance at most `εkf`. -/
structure Errors (n : ℕ) [NeZero n] (εst εkf : ℝ) : Prop where
  nearTarget : ∀ t : Fin n, statDist ((B.atTarget Q P bx t).map (·.1.1.offer)) (ideal m Q) ≤ εst
  nearOther : ∀ t a : Fin n, t ≠ a → statDist ((B.atOther Q P bx t a).map (·.1.1.offer)) (ideal m P) ≤ εst
  nonceTarget : ∀ t : Fin n, (chance (B.atTarget Q P bx t) fun r => r.1.2 ∧ ¬ B.OneNonce bx bk r.1.1 r.2).toReal ≤ εkf
  nonceOther : ∀ t a : Fin n, t ≠ a →
    (chance (B.atOther Q P bx t a) fun r => r.1.2 ∧ ¬ B.OneNonce bx bk r.1.1 r.2).toReal ≤ εkf

/-- The honest side for `n` tokens. Each request that the run reaches gets a valid answer but for a chance `ε`, the target is
real, and `rest` forges with the `k` of an opening. -/
structure HonestMany (n : ℕ) [NeZero n] (rest : Key → Option Pair → Adversary m Y α) (forged : α × B.σ → Prop)
    (ε : ℝ≥0∞) : Prop where
  target : ∀ (t : Fin n) j, chance (B.atTarget Q P bx t) (fun r => r.1.2 ∧ j ∉ B.answered bx r.1.1 r.2) ≤ ε
  other : ∀ (t a : Fin n) i, t ≠ a → chance (B.atOther Q P bx t a) (fun r => r.1.2 ∧ i ∉ B.answered bx r.1.1 r.2) ≤ ε
  signs : ∀ t : Fin n, ∀ r ∈ (B.atTarget Q P bx t).support, (∃ k R, Opens bk r.1.1.key r.1.1.tok R k) ∧ ∀ (j : Fin Q) R k,
    Opens bk r.1.1.key r.1.1.tok R k → ∀ out ∈ (B.run (rest r.1.1.key (some k)) (B.step (.request t j) r.2).2).support,
      forged out
end Host

/-- **The loss on many tokens.** Let `ν = 5 m + 10 ≤ Q ≤ 2^198` and `P = 2 ν`, and let `M` try `N ≥ n² Q ln(n Q)` branches.
Then the host's run with the adversary and the run of `M` differ by at most `(ν + 2)/(n Q)` and `N + 1` times the other terms.
`M` takes about `N (Q + n P)` steps of the host. At `n = 2^20`, `Q = 2^64` and `m = 12` this is `2^174` steps, and the errors must lie
below `2^-188`. A problem must stay that hard at this many steps, so at 192 bits the claim binds only up to `n Q` near `2^64`. At
`n = 2^24` and `Q = 2^80` the term `(N + 1) 2^-200` alone passes the first one. -/
def LossOnTokens : Prop :=
  ∀ (m n Q P bx bk N : ℕ) [NeZero n] [NeZero Q] [NeZero P] (X α : Type) (Y : X → Type) (B : Host m Y)
    (rest : Key → Option Pair → Adversary m Y α) (solve : Finset (Offer m × Pair) → Unknowns m ℚ) (εst εkf : ℝ),
    IsSolver solve → 1 ≤ m → 5 * m + 10 ≤ Q → Q ≤ 2 ^ 198 → P = 2 * (5 * m + 10) →
    (n : ℝ) ^ 2 * Q * Real.log (n * Q) ≤ N → B.Errors Q P bx bk n εst εkf →
    statDist (B.law (guesserMany Q P bx bk n rest)) (B.standInMany Q P bx bk solve (5 * m + 10) n N rest) ≤
      (5 * m + 10 + 2) / (n * Q) + (N + 1) * (εst + εkf + 1 / 2 ^ 200)

/-- **The adversary still forges** against the honest side, but for a chance `n ε`. -/
def GuesserManyForges : Prop :=
  ∀ (m n Q P bx bk : ℕ) [NeZero n] [NeZero Q] [NeZero P] (X α : Type) (Y : X → Type) (H : Host m Y)
    (rest : Key → Option Pair → Adversary m Y α) (forged : α × H.σ → Prop) (ε : ℝ≥0∞),
    H.HonestMany Q P bx bk n rest forged ε → chance (H.law (guesserMany Q P bx bk n rest)) (fun out => ¬ forged out) ≤ n * ε

/-- **The factors for many tokens**, as in `LossFactor`. If the advantages of `M` and `(N + 1) (εst + εkf + 2^-200)` lie below
`ν/(n Q)`, and `n ε + ε₀` is small, the factors sum to about `n Q/ν` or more. -/
def LossFactorMany : Prop :=
  ∀ (m n Q P bx bk N : ℕ) [NeZero n] [NeZero Q] [NeZero P] (X α ι : Type) [Fintype ι] (Y : X → Type) (H : Host m Y)
    (B : ι → Host m Y) (rest : Key → Option Pair → Adversary m Y α) (solve : Finset (Offer m × Pair) → Unknowns m ℚ)
    (forged : α × H.σ → Prop) (wins : ∀ i, α × (B i).σ → Prop) (base F : ι → ℝ) (εst εkf ε ε₀ : ℝ),
    IsSolver solve → 1 ≤ m → 5 * m + 10 ≤ Q → Q ≤ 2 ^ 198 → P = 2 * (5 * m + 10) →
    (n : ℝ) ^ 2 * Q * Real.log (n * Q) ≤ N → (∀ i, (B i).Errors Q P bx bk n εst εkf) → 0 ≤ ε → (∀ i, 0 ≤ F i) →
    H.HonestMany Q P bx bk n rest forged (.ofReal ε) →
    (chance (H.law (guesserMany Q P bx bk n rest)) forged).toReal ≤
      ∑ i, F i * |(chance ((B i).law (guesserMany Q P bx bk n rest)) (wins i)).toReal - base i| + ε₀ →
    1 - n * ε - ε₀ ≤
      ∑ i, F i * (|(chance ((B i).standInMany Q P bx bk solve (5 * m + 10) n N rest) (wins i)).toReal - base i| +
        ((5 * m + 10 + 2) / (n * Q) + (N + 1) * (εst + εkf + 1 / 2 ^ 200)))
end LowerBounds.Reductions.Guess
