import Common.Hardness
import Common.Regularity.Statement
import Common.LowBits.Statement
/-! # Secret tests with a uniform nonce: rejected attempts may show their high bits

One way for a threshold signer of ML-DSA to keep a rejected response hidden is to run the signer's tests in secret. This
file is about the ideal attempt that such a signer computes. The nonce `y` is uniform and stays hidden. The attempt opens
`w₁ = HighBits(A y)` and hashes it in the clear, decides the norm tests of FIPS 204 in secret, opens the hint bits and
counts them, and opens the response only if all pass (the test on `c t₀` never fails here). A rejected attempt still shows
`w₁`, the challenge, the hint bits and which coefficients failed, but not on which side.

The main claims are three. A passing attempt is a pass of the stock signer's loop, so signatures have exactly the stock
distribution. What an attempt shows before its signature, accepted or rejected (`w₁`, `c~`, and for each coefficient a
pass, a failure or the hint bit), is within `fine A / 2` of a draw that reads `t` in full, `t₀` included, and no key part
(`fine` is in `Common.Regularity`, with mean at most `2^-395` over a uniform matrix). So a forger that sees any number of attempts
gives a forger of the stock signer, for every function in place of the hash and of ExpandA. The reduction runs the
forger once, programs nothing and adds no lattice assumption. Its stock game shows all of `t`. `StandardKey` removes
`t₀` from it by `Common.LowBits`, and the other claims count calls and treat the term on the matrix.

Bienstock, de Castro, Polychroniadou, Shah and Takahashi (ePrint 2026/3044) prove that rejected ML-DSA
transcripts can be simulated statistically. Devevey, Fallahpour, Passelègue and
Stehlé (ePrint 2023/245, Theorem 1) prove such a simulation by the leftover hash lemma where the nonce has more entropy
than the whole commitment, which ML-DSA's has not.

What is left out: an engine that computes the attempt and shows no more (multiparty computation is modelled by the ideal
attempt alone); an attempt that a party may stop between `w₁` and the response, or whose first round is prepared ahead,
since the attempt here is atomic; key generation by the parties; running time
and quantum calls. The loss is a number for a uniform matrix (`UniformLoss`); at the standard's ExpandA it rests on
SHAKE128 behaving as a uniform matrix for this function. The stock signer here draws its key and nonces (`Common.Stock`).
The step to derived ones is `Fips204/Statement/Derived`, for a random `H`, or `DerivedFixed`, for a fixed one, and no claim here is stated for a random `H`.
`N` counts attempts: each message given to the box is one attempt. -/
noncomputable section
namespace LowerBounds.Exact
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-! ## One attempt -/

/-- What the tests find. Each coefficient of `z` passes or fails. Each coefficient of the low part fails (`none`), or
passes and shows its hint. -/
abbrev Pattern := Vec 5 Bool × Vec 6 (Option Bool)
/-- The pattern of the response `z` and of `r = w - c s₂`, where `ct0 = c t₀` sets the hints. -/
def pattern (z : Vec 5 Fq) (r ct0 : Vec 6 Fq) : Pattern :=
  (fun i => decide ((z i).valMinAbs.natAbs < 524288 - 196),
   fun k => if |lowBits r k| < 261888 - 196 then some (makeHint (-ct0) (r + ct0) k) else none)
/-- The hint that a pattern shows. -/
def hintsOf (p : Pattern) : Vec 6 Bool := fun k => decide (p.2 k = some true)
/-- All tests pass, with at most 55 hints. -/
def Passes (p : Pattern) : Prop := (∀ i, p.1 i = true) ∧ (∀ k, p.2 k ≠ none) ∧ weight (hintsOf p) ≤ 55
/-- What an attempt shows before its verdict on the response: `w₁`, `c~` and the pattern. -/
abbrev View := Vec 6 (ZMod 16) × Bytes × Pattern
/-- All that an attempt shows: its view, and its signature if it passes. -/
abbrev Shown := View × Option Sig

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- One ideal attempt under the key `s`, for the message representative `μ`. It adds no noise. -/
def attempt (A : Mat) (s : Pair) (mu : Bytes) : Prog Q R Shown := do
  let y := modq (← sample (boxInt 5 (-524287) 1048575))
  let w := A.app y
  let (ct, c) ← challengeOf hash mu (highBits w)
  let z := y + scale c (modq s.1)
  let p := pattern z (w - scale c (modq s.2)) (scale c (modq (low (image A s))))
  pure ((highBits w, ct, p), if Passes p then some ⟨ct, z, hintsOf p⟩ else none)
/-- The simulation of a view. It draws `z` as the nonce is drawn and a uniform `u` in place of `w - c s₂`, and reads
`t`, `μ` and the hash alone. -/
def simulate (t : Vec 6 Fq) (mu : Bytes) : Prog Q R View := do
  let z := modq (← sample (boxInt 5 (-524287) 1048575))
  let u ← sample (unif (Vec 6 Fq))
  let (ct, c) ← challengeOf hash mu (highBits u)
  pure (highBits u, ct, pattern z u (scale c (modq (low t))))
end Attempt

/-- A fixed function in place of the hash, as in `World.plain`. -/
def fixedHash (H : Bytes → Out) : Bytes → Prog Empty (fun _ => Unit) Out := fun x => pure (H x)
/-- Fixed functions in place of the hash and of ExpandA. This is `World.plain H expandA`, written out so that its calls are
visibly none. -/
abbrev plainWorld (H : Bytes → Out) (expandA : Rho → Mat) : World :=
  ⟨Empty, fun _ => Unit, .closed, fixedHash H, (fun rho => (rho, expandA rho)) <$> sample (unif Rho)⟩
/-- The distribution of a program that makes no calls. -/
def law {α : Type} (p : Prog Empty (fun _ => Unit) α) : PMF α := Env.closed.law p

/-! ## The game -/

section Game
variable (W : World)
/-- Stock ML-DSA-65 with at most `L` passes of the signer's loop. If `full` holds, its public key shows all of `t`. -/
abbrev stock (full : Bool) (L : ℕ) := W.mldsa full Stock.key L 55
/-- A forger calls the oracles, or gives a message to a fresh attempt and sees all that it shows. -/
abbrev Forger (full : Bool) := (stock W full 0).PK → Prog (W.Q ⊕ Bytes) (Two W.R fun _ => Shown) (Bytes × Sig)
/-- The forger gives at most `N` messages. -/
def Gives {full : Bool} (B : Forger W full) (N : ℕ) : Prop := ∀ pk, (B pk).Calls Sum.isRight N
/-- The game's answers, with a log of each message and what its attempt signed. -/
def boxed (sk : (Rho × Mat) × Pair) : (x : W.Q ⊕ Bytes) → List (Bytes × Option Sig) →
    W.Prog (Two W.R (fun _ => Shown) x × List (Bytes × Option Sig))
  | .inl y, log => (·, log) <$> call y
  | .inr m, log => do
    let r ← attempt W.hash sk.1.2 sk.2 (← digest W.hash (.of sk.1 (image sk.1.2 sk.2)) m)
    pure (r, (m, r.2) :: log)
/-- The forger wins with a signature that the stock verifier accepts. In the ordinary game its message was given to no
attempt. In the strong game no attempt gave that message and signature, so a signature on a message whose attempts all
failed wins too. -/
def game (full strong : Bool) (B : Forger W full) : W.Prog Prop := do
  let k ← (stock W full 0).keygen
  let ((m, s), log) ← (B k.1).serve (boxed W k.2) []
  pure ((← (stock W full 0).verify k.1 m s) ∧ if strong then (m, some s) ∉ log else m ∉ log.map Prod.fst)
end Game

/-! ## The reduction -/

section Draws
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- Whether `n` simulated views all fail. -/
def allFail (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) : Prog Q R Bool :=
  Option.isNone <$> firstSome ((fun v : View => if Passes v.2.2 then some () else none) <$> simulate hash t mu) n
/-- One round of a draw of `i` in `[0, L]` with chance in proportion to `(1 - a)^i`, where `a` is the chance that a
simulated view passes. It tells whether `i` is 0, or gives `none`. On heads, `i` counts the views that fail before the
first that passes. On tails, a uniform `i` stands if `i` views all fail. A round ends with chance at least one half. -/
def round (L : ℕ) (t : Vec 6 Fq) (mu : Bytes) : Prog Q R (Option Bool) := do
  if ← sample (unif Bool) then
    if ← allFail hash t mu 1 then (fun b => if b then none else some false) <$> allFail hash t mu L
    else pure (some true)
  else
    let i ← sample (unif (Fin (L + 1)))
    (fun b => if b then some (decide (i = 0)) else none) <$> allFail hash t mu i
/-- The first simulated view that fails, among 128. -/
def failing (t : Vec 6 Fq) (mu : Bytes) : Prog Q R View :=
  (·.getD (0, [], fun _ => false, fun _ => none)) <$>
    firstSome ((fun v : View => if Passes v.2.2 then none else some v) <$> simulate hash t mu) 128
/-- What an attempt that gave the signature `s` shows, read from the signature and `t`. -/
def shownOf (A : Mat) (t : Vec 6 Fq) (s : Sig) : Prog Q R Shown := do
  let c := sampleInBall (← hash s.ct)
  pure ((highBits (A.app s.z - scale c t), s.ct, fun _ => true, fun k => some (s.h k)), some s)
end Draws

section Reduction
variable (W : World)
/-- A program that calls the world's oracles and the stock signer. -/
abbrev Asker := Prog (W.Q ⊕ Bytes) (Two W.R fun _ => Option Sig)
/-- A program on the world's oracles, run inside an asker. -/
def up {α : Type} (p : W.Prog α) : Asker W α := p.via fun y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
/-- The reduction's answer to a message. It asks the stock signer only if the draw ends with `i = 0` within 300 rounds,
so that it shows a signature about as often as one attempt would, whatever the signer's bound on its loop. Else, or if
the signer gives up, it shows a failing simulated view. -/
def tuned (L : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) : Asker W Shown := do
  let mu ← up W (digest W.hash (.of a t) m)
  let zero ← up W (firstSome (round W.hash L t mu) 300)
  let answer : Option Sig ←
    if zero = some true then call (R := Two W.R fun _ => Option Sig) (Sum.inr m) else pure none
  up W (answer.elim ((·, none) <$> failing W.hash t mu) (shownOf W.hash a.2 t))
/-- The reduction's answers to the forger. -/
def inStock (L : ℕ) (pk : (Rho × Mat) × Vec 6 Fq) :
    (x : W.Q ⊕ Bytes) → Unit → Asker W (Two W.R (fun _ => Shown) x × Unit)
  | .inl y, _ => (·, ()) <$> call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
  | .inr m, _ => (·, ()) <$> tuned W L pk.1 pk.2 m
/-- The reduction: a forger of the stock signer that is given all of `t`. It runs the forger once and answers each of its
messages by one run of `tuned`. -/
def toStock {full : Bool} (L : ℕ) (B : Forger W full) : (stock W true (L + 1)).Forger (Bytes × Sig) := fun pk =>
  Prod.fst <$> (B (pk.1, shown full pk.2)).serve (inStock W L pk) ()
end Reduction

/-! ## The claims -/

/-- A passing attempt is a pass of FIPS 204's signing loop with a uniform nonce: the attempt's signature or refusal is
the stock attempt's, program for program. So signatures have exactly the stock distribution. -/
def StockAttempt : Prop := ∀ {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out) (A : Mat) (s : Pair) (mu : Bytes),
  Prod.snd <$> attempt hash A s mu = Stock.attempt hash 55 A s mu
/-- For a key of the stock distribution's size, the view of one attempt, accepted or rejected, is within `fine A / 2` of
its simulation from `t` in full, for every function in place of the hash. -/
def OneAttempt : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  statDist (law (Prod.fst <$> attempt (fixedHash H) A s mu)) (law (simulate (fixedHash H) (image A s) mu)) ≤ fine A / 2
/-- A forger that gives `N` messages to attempts gives a forger of the stock signer, in the ordinary and in the strong
game, for every function in place of the hash and of ExpandA. The loss is the mean over the seed of
`min(1, N fine(A)/2)`, and `N/2^299`. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (N L : ℕ)
    (B : Forger (plainWorld H expandA) full), Gives _ B N →
  let W : World := plainWorld H expandA
  let loss : ℝ := (𝔼 rho, min 1 (N * fine (expandA rho) / 2)) + N / 2 ^ 299
  W.Pr (game W full false B) ≤ W.euf65 true (L + 1) (toStock W L B) + loss ∧
  W.Pr (game W full true B) ≤ W.suf65 true (L + 1) (toStock W L B) + loss
/-- The reduction asks the stock signer at most once for each message that the forger gives. -/
def Asks : Prop := ∀ (W : World) (full : Bool) (L N : ℕ) (B : Forger W full), Gives W B N →
  ∀ pk, (toStock W L B pk).Calls Sum.isRight N
/-- Each value of `w₁ = HighBits(A y)` has a chance within a factor `1 ± fine A` of its cells' share. -/
def CellMass : Prop := ∀ (A : Mat) (a : Vec 6 (ZMod 16)),
  let share : ℝ := ∏ k, (#{w : Fq | highBits (fun _ => w) k = a k} / q : ℝ)
  |(((boxInt 5 (-524287) 1048575).map fun b => highBits (A.app (modq b))) a).toReal - share| ≤ share * fine A
/-- Where one hash value costs one call, the reduction makes at most `600 L + 858` oracle calls for each message, beside
the forger's own. -/
def Hashes : Prop := ∀ (W : World) (full : Bool) (L N n : ℕ) (B : Forger W full), (∀ x, (W.hash x).Calls (fun _ => true) 1) →
  Gives W B N → (∀ pk, (B pk).Calls (!·.isRight) n) → ∀ pk, (toStock W L B pk).Calls (!·.isRight) ((600 * L + 858) * N + n)
/-- With the standard's public key: the forger against the attempts, which sees `t₁` alone or all of `t`, gives a forger
of the stock signer whose key shows `t₁` alone, by `Common.LowBits`, which asks `M` more signatures on random messages with the prefix
`pre` and solves for `t₀`. The terms of that step are its own: the chance of an atypical key or matrix, the cone term
(under `2^-256` at `M = 2^38`, above 1 for `M` under about `2^37.5`) and the guess of a probed message. The first is a statistic
of the fixed functions, and its size is a premise. Over a random hash and ExpandA its mean is at most `2^-203` for
`814 ≤ L + 1 ≤ 2^64` (`Common.LowBits.Mean`), which is a heuristic for SHAKE. At `L = 0` its mean over ExpandA is 1 under every
hash (`Gyre.Online.Witness.one_pass`), so the claim says nothing there. -/
def StandardKey : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (full : Bool) (N L M : ℕ)
    (B : Forger (plainWorld H expandA) full) (pre : Bytes) (S : LowBits.Solver), Gives _ B N →
  let W : World := plainWorld H expandA
  let loss : ℝ := (𝔼 rho, min 1 (N * fine (expandA rho) / 2)) + N / 2 ^ 299 +
    (LowBits.atypical W pre Stock.key (L + 1) + LowBits.cone M + M / 2 ^ 512)
  W.Pr (game W full false B) ≤ W.euf65 false (L + 1) (LowBits.reduce W pre S M (toStock W L B)) + loss ∧
  W.Pr (game W full true B) ≤ W.suf65 false (L + 1) (LowBits.reduce W pre S M (toStock W L B)) + loss
/-- The loss is small: over a uniform matrix, `fine` has mean at most `2^-395`. -/
def MeanSmall : Prop := 𝔼 A, fine A ≤ 1 / 2 ^ 395
/-- For a uniform matrix, the loss term of `N` messages has mean at most `N / 2^396`. -/
def UniformLoss : Prop := ∀ N : ℕ, 𝔼 A, min 1 ((N : ℝ) * fine A / 2) ≤ N / 2 ^ 396
/-- For a uniformly random ExpandA, the loss term of `Unforgeable` has mean at most `N / 2^396`. -/
def RandomExpand : Prop := ∀ N : ℕ, (𝔼 e : Rho → Mat, 𝔼 rho, min 1 ((N : ℝ) * fine (e rho) / 2)) ≤ N / 2 ^ 396
/-- For a uniformly random ExpandA, even the worst seed's matrix has `fine` under `2^-139` on average. -/
def EverySeed : Prop := 𝔼 e : Rho → Mat, ⨆ rho, fine (e rho) ≤ 1 / 2 ^ 139
end LowerBounds.Exact
