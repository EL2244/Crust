import DealtWrap.Statement.Game
import Graupel.Gyre.Online.Statement
/-! # The dealt wrap: the game with a stored value

A dealer that knows the nonce can wrap the response modulo the prime `M = 1047997` in place of `q`, and can store the value
`V = 16 (m' - A m) + u`, which holds masks alone. The parties then open `w₁` and `ψ = ξ + c s₁`, compute the low part from `ψ`, `t`
and `V`, test in public, and open the mask `m` if the test passes. This file states the game to which the protocol reduces, and
the reduction from this game to forgery against the stock signer. Read `Statement/Game` first, then the masks and their widening in
`Gyre.Online.Statement`, and for the coin `Graupel.Gyre.Online.asks`, `Gyre.Online.failures` and `LowerBounds.Exact.simulate`.

**The game.** Each query draws a new attempt of a kind that the adversary names. The view is `(w₁, ψ, V)` in kind V, and
`(w₁, ψ, ψ')` with the low part `ψ' = x - 16 c s₂` in kind L. Sign shows the view at the challenge of a message, and `m` if the test
passes. Spoil shows `w₁`, with `V` in kind V, and then, once, the rest of the view at a challenge that the adversary names. Here it may
name any integer polynomial, which includes all outputs of SampleInBall. The game gives these rules for free, and a protocol must
enforce them. `Witness/Statement` shows what fails without the first four, but for the mask of a failing attempt.
* A nonce meets one challenge. Two give the key.
* An attempt shows `V` or `ψ'`, and never both. Together they show where `ψ` wrapped.
* The mask `m` opens on a pass of the true values alone, and never on a spoiled attempt.
* The dealer stands outside the game. It is honest and its draws stay secret for good, since `ξ` beside one response gives the key.
* Each attempt is drawn at its query, so `w₁` and `V` show only after the message or the choice of Spoil.
* `ρ` is uniform. A choice among `n` seeds multiplies the bound by `n` (no claim).
* A message that went to Sign is barred, also if the attempt failed. In the strong game the signature of each passing Sign counts as
  given. Each is one that a stock signer gives, at another frequency. Fit keeps a stock signature with
  chance about 0.47 over its masks (computed), so signatures near the ends of the ranges occur less often.

**The bound** holds for every function in place of the hash and of ExpandA, and for each bound `L ≥ 3` on the stock signer's
loop (FIPS 204 asks for `L ≥ 814`, which is the instance to quote). The loss for each query is one term of ML-DSA-65's own
decision MLWE problem, the term `min(1, 1.02 fine(A))` for the matrix and `2^-299` for capped loops, with `L/2^25600` more in the
strong game. `N` counts rejected and spoiled attempts too. A signature takes about 5.4 attempts, and the reduction asks the stock
signer 2.1 times for it (computed, no claim). The sum of MLWE terms costs 64 bits at `N = 2^64`. The term for the matrix has a mean under `2^-394` over a
uniform matrix (`Small`). For a fixed ExpandA its size, and each MLWE term, are premises on that function. Advantages carry a sign
(`Common.Hardness`). The stock game shows all of `t`, and its signer draws its key and fresh uniform nonces.

**Cost.** Each reduction runs the forger once and programs nothing. This holds of this game alone: the step from the protocol
(`Protocol/Statement`) programs a second hash as a random oracle with classical calls, for static corruption, and adds terms for guesses,
collisions and a second short key. Theorem 2 of proofs/dealt-wrap.md adds one for the generator of seeds, which are ideal there. No claim counts steps. The coin
that decides whether to ask the signer takes about `L` simulated
stock passes and at most `208 L (L - 1)`, and a failing view at most 128 uniform draws, each with two values of the hash. A
distinguisher also signs with its own key. The world has no oracle, so a forger stands for any algorithm that meets this game by
classical calls.

**Not covered** in this file (see `Protocol`). The protocol: parties, shares, seeds, loading of the key, digests, the message authentication codes that
guard the mask, one-time use and the optional filter of ideas/test-opened/dealt-wrap.md. Values `w₁` or `V` that open ahead of the choice between Sign and Spoil. The rate
of acceptance, but for a weak bound (`Witness.Often`). The steps to the standard's public key (`Common.LowBits`) and to derived keys and
nonces are not composed here. -/
noncomputable section
namespace DealtWrap
open Classical Finset Common Common.Regularity
open Gyre.Online (masks maskSample widening)
open Graupel.Gyre.Online (asks)
open scoped BigOperators ENNReal

/-! ## One attempt -/

/-- The modulus of the response, the largest prime up to `2^20 - 576`. -/
abbrev M : ℕ := 1047997
/-- `16 (A (a - y₀) + v₀)`, for `a` read in `[0, M)`, `y₀ = 524000` and `v₀ = 261880`. -/
def raised (A : Mat) (a : Vec 5 (ZMod M)) : Vec 6 Fq := fun k => 16 * (A.app (fun i => ((a i).val : Fq) - 524000) k + 261880)
/-- What an attempt holds before its challenge: `ξ`, `x`, `V` and `w₁`. -/
structure Drawn where (xi : Vec 5 (ZMod M)) (x V : Vec 6 Fq) (w1 : Vec 6 (ZMod 16))
/-- These values from `ξ`, the digits `u` and `b = A m - m'`. With `y = ξ - y₀ - m`, the vector `x` is `16 (A y + m' + v₀) + u`. -/
def Drawn.of (A : Mat) (b : Vec 6 Fq) (xi : Vec 5 (ZMod M)) (u : Vec 6 (ZMod 16)) : Drawn :=
  let V : Vec 6 Fq := fun k => ((u k).val : Fq) - 16 * b k
  let x := raised A xi + V
  ⟨xi, x, V, fun k => u k - ((x k).val : ZMod 16)⟩
/-- The draw of `ξ` and `u`, with `b` in place of `A m - m'`. -/
def draw (A : Mat) (b : Vec 6 Fq) : PMF Drawn := do
  pure (.of A b (← unif (Vec 5 (ZMod M))) (← unif (Vec 6 (ZMod 16))))
/-- The kind of an attempt: it shows the stored value `V`, or the low part `ψ'`. -/
inductive Kind | V | L
/-- A view: `w₁`, `ψ`, and `V` or `ψ'`. -/
abbrev View := Vec 6 (ZMod 16) × Vec 5 (ZMod M) × Vec 6 Fq
/-- The view at the challenge `c` under the key `s`. -/
def Drawn.view (d : Drawn) (k : Kind) (s : Pair) (c : Fin 256 → ℤ) : View :=
  (d.w1, fun i => d.xi i + ((scale c s.1 i : ℤ) : ZMod M), match k with | .V => d.V | .L => d.x - 16 • scale c (modq s.2))
/-- The value that the test reads as `V`. In kind L it is `V° = ψ' - 16 (A (ψ - y₀) - c t + v₀)`. -/
def stored (k : Kind) (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (v : View) : Vec 6 Fq :=
  match k with | .V => v.2.2 | .L => v.2.2 - (raised A v.2.1 - 16 • scale c t)
/-- The public test on `w₁`, `c`, `ψ` and `top = ⌊V/16⌋`. (a) Each `ψ` keeps `β` away from both ends of `[0, M)`. (b) Each `v`, which is
`LowBits(A z - c t) + m'` or one less in a passing attempt, lies in a window that is narrowed by the width of `m'`. (c) At most 55 coefficients can take a hint. -/
def Test (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) (psi : Vec 5 (ZMod M)) (top : Vec 6 ℕ) : Prop :=
  let low' : Vec 6 Fq := fun k => (raised A psi - 16 • scale c t) k + 16 * (top k : Fq)
  let v (k : Fin (6 * 256)) : ℤ := (((low' k).val + (w1 k).val) / 16 : ℕ) - 261880
  let e := scale c (low t)
  (∀ i, 196 ≤ (psi i).val ∧ (psi i).val < M - 196) ∧ (∀ k, -261683 ≤ v k ∧ v k ≤ 261681) ∧
  #{k | 261888 < v k + 10 + e k ∨ v k - 8 + e k ≤ -261888} ≤ 55
/-- A view passes. -/
def Passes (k : Kind) (A : Mat) (t : Vec 6 Fq) (c : Fin 256 → ℤ) (v : View) : Prop :=
  Test A t c v.1 v.2.1 fun j => (stored k A t c v j).val / 16
/-- All that Sign shows: the view, and the mask `m` if the test passes. -/
abbrev Shown := View × Option (Vec 5 ℤ)
/-- The signature of a passing attempt, with `z = ψ - y₀ - m`. Anyone computes it from what Sign shows. -/
def signature (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (v : View) (m : Vec 5 ℤ) : Sig :=
  let z : Vec 5 Fq := fun i => ((v.2.1 i).val : Fq) - 524000 - m i
  ⟨ct, z, fun k => highBits (A.app z - scale c (scaleUp (high t))) k ≠ v.1 k⟩
/-- What Spoil shows at once: `w₁`, with `V` in kind V. -/
def early (k : Kind) (v : View) : Vec 6 (ZMod 16) × Option (Vec 6 Fq) := (v.1, match k with | .V => some v.2.2 | .L => none)
/-- What Spoil shows at the named challenge: `ψ`, with `ψ'` in kind L. -/
def late (k : Kind) (v : View) : Vec 5 (ZMod M) × Option (Vec 6 Fq) := (v.2.1, match k with | .V => none | .L => some v.2.2)
/-- The types of this game. -/
abbrev form : Form := ⟨Kind, Fin 256 → ℤ, Shown, Vec 6 (ZMod 16) × Option (Vec 6 Fq), Vec 5 (ZMod M) × Option (Vec 6 Fq)⟩

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The view at the challenge of `μ`, with `b` in place of `A m - m'`, beside `c~` and `c`. -/
def view (A : Mat) (s : Pair) (b : Vec 6 Fq) (k : Kind) (mu : Bytes) : Prog Q R (View × Bytes × (Fin 256 → ℤ)) := do
  let d ← sample (draw A b)
  let (ct, c) ← challengeOf hash mu d.w1
  pure (d.view k s c, ct, c)
/-- Sign on `μ`: what it shows, and its signature if the test passes. -/
def sign (A : Mat) (s : Pair) (k : Kind) (mu : Bytes) : Prog Q R (Shown × Option Sig) := do
  let m ← sample masks
  let (v, ct, c) ← view hash A s (maskSample A m) k mu
  pure (if Passes k A (image A s) c v then ((v, some m.1), some (signature A (image A s) ct c v m.1)) else ((v, none), none))
/-- Spoil, with `b` in place of `A m - m'`. The early part does not read the challenge, so 0 stands in for it. -/
def spoil (A : Mat) (s : Pair) (b : Vec 6 Fq) (k : Kind) : Prog Q R (form.Early × (form.Named → form.Late)) := do
  let d ← sample (draw A b)
  pure (early k (d.view k s 0), fun c => late k (d.view k s c))
/-- The true answers under the key `s`. -/
def real (A : Mat) (s : Pair) : form.Answers Q R where
  sign _ k _ mu := sign hash A s k mu
  spoil _ k := do spoil A s (maskSample A (← sample masks)) k
end Attempt

/-- The game, under a key with the distribution of FIPS 204. -/
def game (W : World) (strong : Bool) (B : form.Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  form.play W strong B a s (real W.hash a.2 s)

/-! ## The reductions -/

section Reductions
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- One passing attempt stands for `ν = (2^20/M)^1280`, about 2.028, passes of the stock loop that sign and fit. -/
def nu : ℝ := (2 ^ 20 / M) ^ 1280
/-- The first uniform view that fails the test, among `n`. The zero view, which always fails, stands in if all pass. -/
def failing (A : Mat) (t : Vec 6 Fq) (k : Kind) (mu : Bytes) (n : ℕ) : Prog Q R View :=
  (·.getD 0) <$> firstSome (do
    let v ← sample (unif View)
    let (_, c) ← challengeOf hash mu v.1
    pure (if Passes k A t c v then none else some v)) n
/-- Fit: draws masks and digits beside a stock signature, rebuilds the view, and keeps it if `ψ` lies in `[0, M)` as an integer
and the test passes. It reads no key. -/
def fit (A : Mat) (t : Vec 6 Fq) (k : Kind) (σ : Sig) : Prog Q R (Option Shown) := do
  let c := sampleInBall (← hash σ.ct)
  let m ← sample masks; let u ← sample (unif (Vec 6 (ZMod 16)))
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => centred σ.z i + m.1 i + 524000
  let v : View := (highBits r, fun i => (psi i : ZMod M), match k with
    | .V => fun j => ((u j).val : Fq) - 16 * maskSample A m j
    | .L => fun j => 16 * (lowBits r j + m.2 j + 261880) + ((u j).val : Fq) - ((highBits r j).val : Fq))
  pure (if (∀ i, 0 ≤ psi i ∧ psi i < M) ∧ Passes k A t c v then some (v, some m.1) else none)
/-- The answers with no key. Sign asks `signer` at most once, by a coin that reads simulated stock passes alone, shows the answer
if it fits, and else shows a failing view. The answer goes into the log, shown or not. Spoil shows a uniform view. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (signer : Bytes → Prog Q R (Option Sig)) : form.Answers Q R where
  sign _ k msg mu := do
    let σ ← if ← asks nu hash L t mu then signer msg else pure none
    let shown ← σ.elim (pure none) (fit hash A t k)
    pure (← shown.elim ((·, none) <$> failing hash A t k mu 128) pure, σ)
  spoil _ k := do
    let v ← sample (unif View)
    pure (early k v, fun _ => late k v)
/-- The answers on a value `b` in place of `A m - m'`, which need no mask. Sign shows a failing view in place of a passing one. -/
def probe (A : Mat) (s : Pair) (b : Vec 6 Fq) : form.Answers Q R where
  sign _ k _ mu := do
    let (v, _, c) ← view hash A s b k mu
    pure ((← if Passes k A (image A s) c v then failing hash A (image A s) k mu 127 else pure v, none), none)
  spoil _ k := spoil A s b k
variable (W : World)
/-- The forger of the stock signer. It knows no key. -/
def toStock (L : ℕ) (B : form.Forger W) : (W.mldsa true Stock.key L 55).Forger (Bytes × Sig) :=
  form.toStock W L B fun hash pk signer => simulated hash L pk.1.2 pk.2 signer
/-- The distinguisher for query `τ`. It makes its own key and signs for itself. Earlier queries are simulated, later ones are
true, and query `τ` reads the sample, widened to the masks' distribution. -/
def toMlwe (strong : Bool) (L : ℕ) (B : form.Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key; let e ← sample widening
  let at' (j : ℕ) : form.Answers W.Q W.R :=
    if j < τ then simulated W.hash L a.2 (image a.2 s) (Stock.sign W.hash 55 L a s)
    else if j = τ then probe W.hash a.2 s (b + image a.2 e) else real W.hash a.2 s
  form.play W strong B a s ⟨fun j => (at' j).sign j, fun j => (at' j).spoil j⟩
end Reductions

/-! ## The claims -/

/-- **Theorem 1.** A forger with at most `N` queries of both sorts gives a forger of the stock signer with `L ≥ 3` passes, in the
ordinary and in the strong game, for every function in place of the hash and of ExpandA. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : form.Forger (.plain H expandA)),
  form.Starts _ B N → 3 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := N * (𝔼 rho, min 1 (1.02 * fine (expandA rho))) + N / 2 ^ 299
  W.Pr (game W false B) ≤ W.euf65 true L (toStock W L B) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W false L B τ) + loss ∧
  W.Pr (game W true B) ≤ W.suf65 true L (toStock W L B) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W true L B τ) + loss
    + N * L / 2 ^ 25600
/-- The reduction asks for at most as many signatures as the forger makes queries of the sort Sign. -/
def Asks : Prop := ∀ (W : World) (L n : ℕ) (B : form.Forger W),
  (∀ pk, (B pk).Calls (Sum.elim (fun _ => false) Form.Ask.signs) n) → ∀ pk, (toStock W L B pk).Calls Sum.isRight n
/-- **Lemma 1, first part.** If test (a) holds on a true draw, then `V° = V`. So both kinds pass on the same draws
(`Witness.BothKinds`). -/
def SameStored : Prop := ∀ (A : Mat) (s : Pair) (o : Out) (b : Vec 6 Fq) xi u, size s.1 ≤ 4 →
  let d := Drawn.of A b xi u; let c := sampleInBall o
  (∀ i, 196 ≤ ((d.view .L s c).2.1 i).val ∧ ((d.view .L s c).2.1 i).val < M - 196) →
    stored .L A (image A s) c (d.view .L s c) = d.V
/-- **Lemma 1, second part.** A passing Sign shows what a stock pass that signs and fits shows, and is `ν` times as likely. -/
def OneLaw : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (k : Kind) (mu : Bytes) (x : Shown) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := LowerBounds.Exact.fixedHash H
  Env.closed.Pr ((· = (x, some σ)) <$> sign hash A s k mu) = nu * Env.closed.Pr (do
    let answer ← Stock.attempt hash 55 A s mu
    pure (answer = some σ ∧ (← fit hash A (image A s) k σ) = some x))
/-- Every passing Sign gives a signature that the stock verifier accepts, with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (k : Kind) (m : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := LowerBounds.Exact.fixedHash H
  let pk := PK.of a (image a.2 s)
  Env.closed.Pr (do
    let r ← sign hash a.2 s k (← digest hash pk m)
    r.2.elim (pure True) (accepts hash 55 pk m)) = 1
/-- **Lemma 2.** On a uniform `b` the view is uniform in both kinds, for every key and every rule that fixes `c` from the parts that
show before it. -/
def UniformView : Prop := ∀ (A : Mat) (s : Pair) (k : Kind) (rule : form.Early → Fin 256 → ℤ),
  ((unif (Vec 6 Fq)).bind (draw A)).map (fun d => d.view k s (rule (early k (d.view k s 0)))) = unif View
/-- The factor `ν`, the constant part of the coin at `L = 3`, and the mean of the term for the matrix. -/
def Small : Prop := (2.027 < nu ∧ nu < 2.028) ∧ nu / ∑ i ∈ range 3, (1 - Gyre.Online.normRate) ^ i < 0.83 ∧
  𝔼 A, min 1 (1.02 * fine A) ≤ 1 / 2 ^ 394
end DealtWrap
