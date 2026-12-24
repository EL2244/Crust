import Common.Hardness
import Common.Ladder.Statement.Convolve
import Common.Regularity.Statement
import LowerBounds.Exact.Statement
/-! # Gyre's online game: what one attempt shows, and its reduction to the stock signer

An attempt of Gyre holds a wide nonce `ξ`, uniform modulo `q`, and two short masks `m` and `m'`. The nonce of the signature is
`y - m` with `y = ⌊ξ/8⌋ - 523776`. On a message the parties open the high bits `w₁`, then
`ψ = ξ + 8 c s₁` and `ψ' = 16 (A (y - m) + m' - c s₂ + 261880) + u`, test these in public, and open `m` if the test passes.

This file takes the preparation as ideal: an attempt is drawn when its message comes, and the adversary sees all of its
openings at once. The adversary also chooses `D`, the one opened value that the rounding reads (`x` less a uniform mask).
`Gyre.Circuit` shows that the circuit on shared values gives this draw, and `Gyre.Engine` treats the parties.

The claim holds for every function in place of the hash and of ExpandA. A forger gives a forger of the stock signer with
`t` given in full (`full = true`), which asks for at most one signature for each attempt. The loss for `N` attempts is one term of
ML-DSA-65's own MLWE instance for each (rung 2), `N` times a statistical term, `N/2^299` for capped loops, and
`N L/2^25600` in the strong game. The statistical term has mean under `2^-394` over a uniform matrix. For a fixed ExpandA its
smallness is an assumption on ExpandA. Each reduction runs the forger once and programs nothing. It spends about `L`
simulated passes, with two calls of the hash each, on an attempt. `Common.LowBits` removes `t₀` from the stock game, at twice
the signer's own chance to give up, with more signatures and terms for the matrix, the linear program and a guess of a probed message, so the standard's `L ≥ 814` is the instance to quote.

A forger is a classical program with any distribution of draws and no bound on its work, chosen after both functions. So it
covers the behaviour of any algorithm, quantum ones among them, that meets the parties by classical calls. The cost of the
reductions against such an algorithm is in section 5 of proofs/gyre.md. The strong game counts the signature of every accepted attempt
as given, also where a protocol would not open its mask. -/
noncomputable section
namespace Gyre.Online
open Classical Finset Common Common.Regularity
open scoped BigOperators ENNReal

/-! ## One attempt -/

/-- The masks `(m, m')`, uniform on the 576 values of `[-288, 287]` and on the 18 values of `[-9, 8]`. -/
def masks : PMF Pair := do pure (← boxInt 5 (-288) 575, ← boxInt 6 (-9) 17)
/-- `A m - m'`, the one value through which a rejected attempt reads the masks. -/
def maskSample (A : Mat) (m : Pair) : Vec 6 Fq := image A (m.1, -m.2)
/-- The offset in `(-256, 0]` that the opened value `D` fixes. -/
def offset (d : Fq) : ℤ := d.val + 2 ^ 8 * ((q - d.val) / 2 ^ 8 : ℕ) - q
/-- The representative of `x` in `[o, o + q)`, for the offset `o` of `D`. -/
def lift (d x : Fq) : ℤ := offset d + (x - offset d).val
/-- `x = 16 (A y - b + 261880) + u`, for `y = ⌊ξ/8⌋ - 523776` and `b = A m - m'`. -/
def scaled (A : Mat) (xi : Vec 5 Fq) (b : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 Fq := fun k =>
  16 * (A.app (fun i => (((xi i).val / 8 : ℕ) : Fq) - 523776) k - b k + 261880) + ((u k).val : Fq)
/-- The high bits that the rounding gives. Since `16 · 2γ₂ = q - 1`, they are a residue modulo 16. In a rejected attempt they
may differ from HighBits near the end of a cell. -/
def rounded (d x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 (ZMod 16) := fun k => u k - lift (d k) (x k)
/-- The openings before the test: `w₁`, `ψ` and `ψ'`. -/
abbrev View := Vec 6 (ZMod 16) × Vec 5 Fq × Vec 6 Fq
/-- All that an attempt shows: its view, and the mask `m` if the test passes. -/
abbrev Shown := View × Option (Vec 5 ℤ)
/-- The public test. Each `ψ` keeps `8β` away from both ends. Each `v`, which is `LowBits(A z - c t) + m'` in an accepted
attempt, lies in a window that is narrowed by the width of `m'`. At most 55 coefficients take a hint for some `m'`. -/
def Passes (t : Vec 6 Fq) (c : Fin 256 → ℤ) (view : View) : Prop :=
  let v (k : Fin (6 * 256)) : ℤ := (((view.2.2 k).val + (view.1 k).val) / 16 : ℕ) - 261880
  let e := scale c (low t)
  (∀ i, 8 * 196 ≤ (view.2.1 i).val ∧ (view.2.1 i).val < q - 8 * 196) ∧ (∀ k, -261683 ≤ v k ∧ v k ≤ 261682) ∧
  #{k | 261888 < v k + 9 + e k ∨ v k - 8 + e k ≤ -261888} ≤ 55
/-- The signature of an accepted attempt, which anyone computes from its openings. -/
def signature (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (view : View) (m : Vec 5 ℤ) : Sig :=
  let z : Vec 5 Fq := fun i => (((view.2.1 i).val / 8 : ℕ) : Fq) - 523776 - m i
  ⟨ct, z, fun k => highBits (A.app z - scale c (scaleUp (high t))) k ≠ view.1 k⟩

section Attempt
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The view under the key `s`, with `b` in place of `A m - m'`, beside `c~` and `c`. -/
def view (A : Mat) (s : Pair) (b d : Vec 6 Fq) (mu : Bytes) : Prog Q R (View × Bytes × (Fin 256 → ℤ)) := do
  let xi ← sample (unif (Vec 5 Fq)); let u ← sample (unif (Vec 6 (ZMod 16)))
  let x := scaled A xi b u
  let w1 := rounded d x u
  let (ct, c) ← challengeOf hash mu w1
  pure ((w1, xi + 8 • scale c (modq s.1), x - 16 • scale c (modq s.2)), ct, c)
/-- One attempt on `μ`: what it shows, and its signature if it is accepted. -/
def attempt (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) : Prog Q R (Shown × Option Sig) := do
  let m ← sample masks
  let (v, ct, c) ← view hash A s (maskSample A m) d mu
  pure (if Passes (image A s) c v then ((v, some m.1), some (signature A (image A s) ct c v m.1)) else ((v, none), none))
end Attempt

/-! ## The game -/

section Game
variable (W : World)
/-- The seed, the matrix and all of `t`. -/
abbrev Key := (Rho × Mat) × Vec 6 Fq
/-- A call names `D` and a formatted message. -/
abbrev Ask := Vec 6 Fq × Bytes
/-- A forger calls the oracles, or starts a fresh attempt and sees all that it shows. -/
abbrev Forger := Key → Prog (W.Q ⊕ Ask) (Two W.R fun _ => Shown) (Bytes × Sig)
/-- The forger starts at most `N` attempts. -/
def Starts (B : Forger W) (N : ℕ) : Prop := ∀ pk, (B pk).Calls Sum.isRight N
/-- Each message with the signature that was made for it, newest first. -/
abbrev Log := List (Bytes × Option Sig)
/-- Runs a forger under the key `s`. `answer j D M μ` answers the attempt that follows `j` earlier ones. The forger wins with
a signature that the stock verifier accepts. In the ordinary game its message went to no attempt. In the strong game no
attempt gave that message and signature. -/
def play (strong : Bool) (B : Forger W) (a : Rho × Mat) (s : Pair)
    (answer : ℕ → Vec 6 Fq → Bytes → Bytes → W.Prog (Shown × Option Sig)) : W.Prog Prop := do
  let pk := PK.of a (image a.2 s)
  let ((m, σ), log) ← (B (a, image a.2 s)).serve (σ := Log) (fun
    | .inl y, log => (·, log) <$> call y
    | .inr (d, m), log => do
      let r ← answer log.length d m (← digest W.hash pk m)
      pure (r.1, (m, r.2) :: log)) []
  pure ((← accepts W.hash 55 pk m σ) ∧ if strong then (m, some σ) ∉ log else m ∉ log.map Prod.fst)
/-- The online game, under a key with the distribution of FIPS 204. -/
def game (strong : Bool) (B : Forger W) : W.Prog Prop := do
  let a ← W.matrix; let s ← sample Stock.key
  play W strong B a s fun _ d _ mu => attempt W.hash a.2 s d mu
end Game

/-! ## The reductions -/

section Reductions
variable {Q : Type} {R : Q → Type} (hash : Bytes → Prog Q R Out)
/-- The first uniform view that fails the test, among `n`. The zero view, which always fails, stands in if all pass. -/
def failing (t : Vec 6 Fq) (mu : Bytes) (n : ℕ) : Prog Q R View :=
  (·.getD 0) <$> firstSome (do
    let v ← sample (unif View)
    let (_, c) ← challengeOf hash mu v.1
    pure (if Passes t c v then none else some v)) n
/-- Draws masks beside a stock signature, rebuilds the openings, and keeps them if they pass the test. -/
def fit (A : Mat) (t : Vec 6 Fq) (σ : Sig) : Prog Q R (Option Shown) := do
  let c := sampleInBall (← hash σ.ct)
  let m ← sample masks; let l ← sample (boxInt 5 0 7); let u ← sample (unif (Vec 6 (ZMod 16)))
  let r := A.app σ.z - scale c t
  let psi : Vec 5 ℤ := fun i => 8 * (centred σ.z i + m.1 i + 523776) + l i
  let v : View := (highBits r, modq psi,
    fun k => 16 * (lowBits r k + m.2 k + 261880) + ((u k).val : Fq) - ((highBits r k).val : Fq))
  pure (if (∀ i, 0 ≤ psi i ∧ psi i < q) ∧ Passes t c v then some (v, some m.1) else none)
/-- One accepted attempt stands for `κ = (2^23/q)^1280 < 3.5` passes of the stock loop that sign and fit. -/
def kappa : ℝ := (2 ^ 23 / q) ^ 1280
/-- The chance that a simulated stock pass meets both tests on norms, about `0.1954`. -/
def normRate : ℝ := (1048183 / 2 ^ 20) ^ 1280 * (16 * 523383 / q) ^ 1536
/-- `n` simulated stock passes. It gives `none` if one of them would sign, and else tells whether each failed a test on norms. -/
def failures (t : Vec 6 Fq) (mu : Bytes) : ℕ → Prog Q R (Option Prop)
  | 0 => pure (some True)
  | n + 1 => do
    let p := (← LowerBounds.Exact.simulate hash t mu).2.2
    if LowerBounds.Exact.Passes p then pure none
    else Option.map (· ∧ ¬ ((∀ i, p.1 i = true) ∧ ∀ k, p.2 k ≠ none)) <$> failures t mu n
/-- Whether to ask the signer, with a chance that makes the simulation accept about as often as a real attempt. Let `a` be the chance that a simulated pass signs, and `S(x) = 1 + x + ⋯ + x^(L-1)`. A round
draws `i < L` and stands with chance `(1 - a)^i`, so the first round that stands is true with chance
`S(1 - normRate)/S(1 - a)`. With the last coin the result is true with chance `κ/S(1 - a)`. A signer with `L` passes answers
`S(1 - p)` times as often as one pass, which signs with a chance `p` near `a`, so the two factors cancel. -/
def asks (L : ℕ) (t : Vec 6 Fq) (mu : Bytes) : Prog Q R Prop := do
  let first ← firstSome (do failures hash t mu (← sample (unif (Fin (L - 1 + 1))))) (208 * L)
  pure (first = some True ∧ (← sample (Ladder.coin (.ofReal (kappa / ∑ i ∈ range L, (1 - normRate) ^ i)))))
/-- An attempt with no key. It asks `signer` at most once, shows the answer if it fits, and else shows a failing view. The
second part is the signer's answer, shown or not. -/
def simulated (L : ℕ) (A : Mat) (t : Vec 6 Fq) (signer : Prog Q R (Option Sig)) (mu : Bytes) :
    Prog Q R (Shown × Option Sig) := do
  let σ ← if ← asks hash L t mu then signer else pure none
  let shown ← σ.elim (pure none) (fit hash A t)
  pure (← shown.elim ((·, none) <$> failing hash t mu 128) pure, σ)
variable (W : World)
/-- The forger of the stock signer. It knows no key, and answers each attempt by `simulated`. -/
def toStock (L : ℕ) (B : Forger W) : (W.mldsa true Stock.key L 55).Forger (Bytes × Sig) := fun pk =>
  let hash (x : Bytes) := LowerBounds.Exact.up W (W.hash x)
  (B pk).via fun
    | .inl y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    | .inr (_, m) => do
      Prod.fst <$> simulated hash L pk.1.2 pk.2 (call (R := Two W.R fun _ => Option Sig) (Sum.inr m))
        (← digest hash (.of pk.1 pk.2) m)
/-- What widens a sample of ML-DSA-65's MLWE to `A m - m'`: `m = s₁ + 9 u - 284` and `-m' = s₂ + 9 u' - 4`. -/
def widening : PMF Pair := do
  let u ← boxInt 5 0 63; let u' ← boxInt 6 0 1
  pure (fun i => 9 * u i - 284, fun k => 9 * u' k - 4)
/-- The distinguisher for attempt `τ`. It makes its own key and signs for itself. Earlier attempts are simulated and later
ones are real. Attempt `τ` reads the widened sample, shows its view if it fails, and else shows a failing view. -/
def toMlwe (strong : Bool) (L : ℕ) (B : Forger W) (τ : ℕ) : W.Distinguisher (Vec 6 Fq) := fun a b => do
  let s ← sample Stock.key; let e ← sample widening
  let t := image a.2 s
  play W strong B a s fun j d m mu =>
    if j < τ then simulated W.hash L a.2 t (Stock.sign W.hash 55 L a s m) mu
    else if j = τ then do
      let (v, _, c) ← view W.hash a.2 s (b + image a.2 e) d mu
      pure ((← if Passes t c v then failing W.hash t mu 127 else pure v, none), none)
    else attempt W.hash a.2 s d mu
end Reductions

/-! ## The claims -/

/-- A forger that starts `N` attempts gives a forger of the stock signer with `L ≥ 6` passes, in the ordinary and in the
strong game, for every function in place of the hash and of ExpandA. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
  W.Pr (game W false B) ≤ W.euf65 true L (toStock W L B) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W false L B τ) + loss ∧
  W.Pr (game W true B) ≤ W.suf65 true L (toStock W L B) + ∑ τ ∈ range N, W.mlwe65 (toMlwe W true L B τ) + loss
    + N * L / 2 ^ 25600
/-- The reduction asks for at most one signature for each attempt. -/
def Asks : Prop := ∀ (W : World) (L N : ℕ) (B : Forger W), Starts W B N → ∀ pk, (toStock W L B pk).Calls Sum.isRight N
/-- Every accepted attempt gives a signature that the stock verifier accepts, with its limit of 55 hints. -/
def Signs : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (d : Vec 6 Fq) (m : Bytes), size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := LowerBounds.Exact.fixedHash H
  let pk := PK.of a (image a.2 s)
  Env.closed.Pr (do
    let r ← attempt hash a.2 s d (← digest hash pk m)
    r.2.elim (pure True) (accepts hash 55 pk m)) = 1
/-- An accepted attempt shows what a stock pass that signs and fits shows, and is `κ` times as likely. So every signature of
Gyre is one that a stock signer gives. The frequencies differ: only signatures that fit occur, and `z` has a narrower range. -/
def OneLaw : Prop := ∀ (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (x : Shown) (σ : Sig),
  size s.1 ≤ 4 → size s.2 ≤ 4 →
  let hash := LowerBounds.Exact.fixedHash H
  Env.closed.Pr ((· = (x, some σ)) <$> attempt hash A s d mu) = kappa * Env.closed.Pr (do
    let answer ← Stock.attempt hash 55 A s mu
    pure (answer = some σ ∧ (← fit hash A (image A s) σ) = some x))
/-- The statistical term is small: over a uniform matrix its mean is at most `2^-394`. -/
def Small : Prop := 𝔼 A, min 1 (7 / 4 * fine A) ≤ 1 / 2 ^ 394
end Gyre.Online
