import Graupel.Statement.Sampler
import Graupel.Statement.Lock
import Common.Hops.Statement.Layers
/-! # Graupel: smudging the parties' shares costs little in Renyi divergence

To release a value that the table encrypts, each signer decrypts its share, adds noise of its own and rounds. The noise
is a weighted sum of draws from a table of the discrete Gaussian (`Graupel.Statement.Sampler`). The proof replaces the
signers' noisy shares of each value by one draw of a discrete Gaussian at a centre that the request names.

This file states what that replacement costs over a whole run of the game. A box answers requests for sums at five kinds
of step; the real box draws each party's noise with the table sampler and shows the coins of the rounding beside the sum,
and the ideal box draws the coins and then one ideal value. For any program that makes requests, with shifts under the
steps' caps, at most 2^60 requests at each step and no resharing, and any test with values in [0, 1], the mean of the
test in the real run is at most `(1.048 · mean in the ideal run)^(1 - 1/a)` for each order `a` up to 4,096. This is what
a Renyi divergence of at most `ln 1.048 < 0.047` between the two runs gives for any event. `Graupel.smudge_eq` shows
that a party's noisy share in the protocol is the value that the sampler below draws.

Six points lie outside the claim, and the reader or another step supplies them.
- The ideal draw sits at the `centre` that the request names, which may be any real number, and the plain sum of the
  parties' centres always fits. The shares vanish only where that centre is the true value, which the parties' inputs
  give only modulo m (`Evaluator.scaled_near`). An ideal draw at the unreduced sum still carries the number of times
  the shares wrap. `Graupel.Adaptive` states a simulator that needs each centre modulo m alone.
- In the protocol each party sends its own share. The adversary sees only their sum because the parties' pads
  (`Graupel.pad`) add up to zero; this file takes the sum as given.
- The box refuses a request over its cap, on both sides. Each cap is a bound that the proof computes from error bounds
  (see `SmudgeStep.cap`), and this file does not show that the protocol's requests meet the caps.
- The protocol draws the noise of the nonce in preprocessing (`commitW`), for up to 2^64 blocks, while the box answers
  at most 2^60 requests at a step. The count fits if each such draw is taken as made when its attempt is opened, which this file
  does not show.
- The real answer reads only the integer `C` of each input, which may lie up to 2 from `2^k c`. In the units of the
  value this slack is up to `2 η / 2^k` on a sum of `η` parties (2^-35 on the nonce, 2^-47 on v and z), far more than
  the caps allow for the centres. The bound covers it, since it holds for every input within the slack; the caps bound
  the centres alone, not the distance between the two runs.
- The ideal draw is the exact discrete Gaussian at the summed width (`gauss`), while `Graupel.Statement.Rejection` starts
  from `blurred`, a continuous Gaussian shift followed by a discrete draw. The step between them is in neither file. The
  proof of unforgeability takes it with a pointwise ratio of at most `(1 + 2^-240) / (1 - 2^-240)` for each response, at
  noise that meets `WideEnough`.

The coins of the rounding are shown because, given them, a rounded share is the party's integer plus its noise, moved by
a known amount, so the sum of the shares is a sum of noise draws. Showing them only gives the adversary more. The kind
`blind` and the step `reshare` serve a resharing, which signing does not run: this claim allows no resharing, so the box
refuses every such request. -/
noncomputable section
namespace Graupel
open Classical Finset Function Common Real
open scoped ENNReal

/-! ## The table sampler -/
/-- One draw from the table of the discrete Gaussian of width `s` with `K` entries, from `n` uniform bytes. At
`s = 13.2`, `K = 155` and `n = 16` it is `tableScan` of uniform bytes. -/
def tableDraw (s : ℝ) (K n : ℕ) : PMF ℤ := (fun v : Fin n → Fin 256 =>
  let x := ∑ i, (v i).val * 256 ^ i.val
  let size : ℤ := #{k ∈ Icc 1 K | x / 2 < tableEntry s K n k}
  if x % 2 = 1 then -size else size) <$> unif _
/-- The sum of independent draws from `p` times the weights `ws`, in order. -/
def weightedSum (p : PMF ℤ) (ws : List ℕ) : PMF ℤ :=
  ws.foldl (fun acc (k : ℕ) => do let v ← acc; let x ← p; pure (v + k * x)) (pure 0)
/-- The deviation of such a sum: `s` times the Euclidean norm of the weights. -/
def chainDeviation (s : ℝ) (ws : List ℕ) : ℝ := s * √(ws.map fun k : ℕ => (k : ℝ) ^ 2).sum
/-- The five kinds of noise: the two parts of the shares of the nonce (facing `s₁` and `s₂`), a place of the lock, the
value `v` and the response `z`, and the floods of a resharing, which signing does not run. -/
inductive NoiseDraw | wide | narrow | place | two | blind
/-- The weights of each kind of noise: the first weights of the chain, and a last one. -/
def NoiseDraw.weights : NoiseDraw → List ℕ
  | .wide => chainWeights 19 (587 * 2 ^ 43)
  | .narrow => chainWeights 19 (765 * 2 ^ 42)
  | .place => chainWeights 19 (650 * 2 ^ 43)
  | .two => chainWeights 19 (611 * 2 ^ 43)
  | .blind => chainWeights 26 (542 * 2 ^ 61)
/-- The number of bits below the point at which a party rounds. -/
def NoiseDraw.bits : NoiseDraw → ℕ | .wide => 43 | .narrow => 45 | .place => 54 | .two => 55 | .blind => 0
/-- The noise: draws of 16 bytes from the table of width 13.2 with 155 entries, times the weights. -/
def NoiseDraw.noise (d : NoiseDraw) : PMF ℤ := weightedSum (tableDraw 13.2 155 16) d.weights
/-- The deviation of the noise after the rounding. -/
def NoiseDraw.deviation (d : NoiseDraw) : ℝ := chainDeviation 13.2 d.weights / 2 ^ d.bits
/-- The coin `e = 2^k y - C - d` of a rounding and the rounded value `y`. -/
def roundPair (k : ℕ) (C d : ℤ) : ℤ × ℤ := (2 ^ k * roundGrid k C d - C - d, roundGrid k C d)
/-- The rounding of `C` plus noise from `L`, with its coin. -/
def roundedDraw (L : PMF ℤ) (k : ℕ) (C : ℤ) : PMF (ℤ × ℤ) := L.map (roundPair k C)
/-- A uniform coin on the integers of `(-2^k/2, 2^k/2]`, with `2^k/2` rounded down at `k = 0`. -/
def roundCoin (k : ℕ) : PMF ℤ := (unif (Fin (2 ^ k))).map fun i => 2 ^ k / 2 - i.val
/-- A sampler of noise. At each kind `d` it reads an input in `W d` that aims at a real centre, and gives a coin in `E`
and a value. `coin d` and `off d` give the coin's ideal distribution and the offset that it adds to the centre. -/
structure NoiseSampler where
  E : Type
  W : NoiseDraw → Type
  dev : NoiseDraw → ℝ
  centre : (d : NoiseDraw) → W d → ℝ
  distribution : (d : NoiseDraw) → W d → PMF (E × ℤ)
  coin : NoiseDraw → PMF E
  off : NoiseDraw → E → ℝ
/-- The parties' sampler. An input is a real centre `c` with an integer `C` within 2 of `2^k c`, where `k` is the kind's
bits. The party adds the noise to `C` and rounds to the grid `2^k`. -/
def tableSampler : NoiseSampler where
  E := ℤ
  W d := {w : ℝ × ℤ // |w.2 - 2 ^ d.bits * w.1| ≤ 2}
  dev := NoiseDraw.deviation
  centre _ w := w.1.1
  distribution d w := roundedDraw d.noise d.bits w.1.2
  coin d := roundCoin d.bits
  off d e := e / 2 ^ d.bits

/-! ## Sums of noisy shares -/
/-- A coin from `U`, and then a value from `K` at that coin. -/
def coined {β E : Type} (U : PMF E) (K : E → PMF β) : PMF (E × β) := U.bind fun e => (K e).map fun y => (e, y)
/-- What the adversary sees of `η` parties' draws: each coin, and the sum of the values. -/
def shownSum {E : Type} {η : ℕ} (L : Fin η → PMF (E × ℤ)) : PMF ((Fin η → E) × ℤ) :=
  (each η L).map fun v => (fun j => (v j).1, ∑ j, (v j).2)
/-- The draw at a place of the lock, before the reduction modulo `2^11`: the discrete Gaussian of deviation `rest` at
`2^11 V`. -/
def wireDraw (rest V : ℝ) : PMF ℤ := gauss rest (2 ^ 11 * V)
/-- The deviation left for the last draw at a place, when `η` draws of deviation `s` give up a part of deviation
`2^11 · 1.5 / 769` to the lock's error. -/
def restDeviation (s : ℝ) (η : ℕ) : ℝ := √(s ^ 2 * η - (2 ^ 11 * 1.5 / 769) ^ 2)
/-- The ideal draw at a place: a real error `(f + k)/769` of the lock, with `f` on the grid `1/N`, and then the last
draw. -/
def wrappedDraw (N : ℕ) [NeZero N] (rest V : ℝ) : PMF ℤ :=
  (realError N).bind fun w => wireDraw rest (V + (gridPoint w.1 + w.2) / 769)
/-- The five steps that release a sum: the shares of the nonce, the value `v`, the places of the lock, the response `z`,
and the floods of a resharing. -/
inductive SmudgeStep | nonce | value | lock | response | reshare
/-- The most sums in one request. A resharing asks for 40. -/
def SmudgeStep.size (T : ℕ) : SmudgeStep → ℕ
  | nonce => 2816 | value => 1 | lock => lockPlaces T | response => 1280 | reshare => 400
/-- The most parties in one sum. -/
def SmudgeStep.parties (T : ℕ) : SmudgeStep → ℕ | reshare => 128 | _ => T
/-- The kind of noise of sum `i` of a step. -/
def SmudgeStep.draw : SmudgeStep → ℕ → NoiseDraw
  | nonce, i => if i < 1280 then .wide else .narrow
  | lock, _ => .place
  | reshare, _ => .blind
  | _, _ => .two
/-- The most requests at a step: `2^60` attempts, and `H` resharings. -/
def SmudgeStep.count (H : ℕ) : SmudgeStep → ℕ | reshare => H | _ => 2 ^ 60
/-- The cap on the squared norm of a request's shifts, for at most `T` signers. The proof computes each from error bounds,
and no statement here shows that the protocol meets them:
- nonce: the evaluator's error of at most 2^-121.5 on `x / q` (`Evaluator.Right`), times `q`, is 2^-98.5, about 5 bits
  under the cap 2^-93.3;
- value: the evaluator's error of at most 2^-101.49 on `v / P ^ 4` (`Evaluator.Right`), plus 2^-122.55, times `2^8 P^4`,
  is at most 2^-55.14;
- lock: each place's error is at most 2^-43.63 for secrets of squared norm at most 729, matrix entries at most 384 in size and
  ternary coefficients of the secrets, as the proof shows;
- response: the challenge's 49 nonzero coefficients times the bound 42,200 on the errors of the table's rows, with
  the rounding, times `2^8 q / Q`, give at most 2^-114.8;
- reshare: at most 2^30.91 a share, for a resharing, which the claim does not run. -/
def SmudgeStep.cap (T : ℕ) : SmudgeStep → ℝ
  | nonce => (2 ^ (-93.3 : ℝ)) ^ 2
  | value => (2 ^ (-55.14 : ℝ)) ^ 2
  | lock => lockPlaces T * (2 ^ (-43.63 : ℝ)) ^ 2
  | response => (2 ^ (-114.8 : ℝ)) ^ 2
  | reshare => 40 * (2 ^ (30.91 : ℝ)) ^ 2
/-- A request for `n` sums over `η` parties: each party's input to its sampler, and the centre of each ideal draw. -/
structure SumRequest (S : NoiseSampler) where
  step : SmudgeStep
  n : ℕ
  η : ℕ
  input : (i : Fin n) → Fin η → S.W (step.draw i)
  centre : Fin n → ℝ
variable {S : NoiseSampler} {Q σ : Type} {R : Q → Type}
/-- The answer to a request: for each sum, the parties' coins and the sum. -/
abbrev SumRequest.Value (x : SumRequest S) : Type := Fin x.n → (Fin x.η → S.E) × ℤ
/-- The shift of sum `i`: how far the parties' centres add up from the ideal centre. -/
def SumRequest.shift (x : SumRequest S) (i : Fin x.n) : ℝ := ∑ j, S.centre _ (x.input i j) - x.centre i
/-- The request fits the step's size, its number of parties and its cap on the squared shifts. -/
def SumRequest.Fits (cap : SmudgeStep → ℝ) (T : ℕ) (x : SumRequest S) : Prop :=
  x.n ≤ x.step.size T ∧ 1 ≤ x.η ∧ x.η ≤ x.step.parties T ∧ ∑ i, x.shift i ^ 2 ≤ cap x.step
/-- The real answer: each party draws with its sampler, and the coins and the sum are shown. -/
def SumRequest.real (x : SumRequest S) : PMF x.Value := each x.n fun i => shownSum fun j => S.distribution _ (x.input i j)
/-- The one ideal draw for a sum of `η` parties: the wrapped draw at a place of the lock, and elsewhere the discrete
Gaussian of the summed deviation at the centre `X`. -/
def idealSum (N : ℕ) [NeZero N] (d : NoiseDraw) (s : ℝ) (η : ℕ) (X : ℝ) : PMF ℤ :=
  if d = .place then wrappedDraw N (restDeviation s η) (X / 2 ^ 11) else gauss (s * √η) X
/-- The ideal answer: the parties' coins from their ideal distribution, and then one ideal draw at the centre moved by
the coins' offsets. -/
def SumRequest.ideal (N : ℕ) [NeZero N] (x : SumRequest S) : PMF x.Value := each x.n fun i =>
  let d := x.step.draw i
  coined (each x.η fun _ => S.coin d) fun e => idealSum N d (S.dev d) x.η (x.centre i + ∑ j, S.off d (e j))
/-- The answers of the box: those of the other calls, or an answer to a request, or none if it is refused. -/
abbrev SmudgeReply (S : NoiseSampler) (R : Q → Type) : Q ⊕ SumRequest S → Type := Two R fun x => Option x.Value
/-- The box with the caps `cap`. It answers a request from `answer` if the request fits and its step has not reached its
count, and it hands other calls to the host `g`, whose state is the same on both sides. -/
def smudgeBox (cap : SmudgeStep → ℝ) (T H : ℕ) (g : (x : Q) → σ → PMF (R x × σ))
    (answer : (x : SumRequest S) → PMF x.Value) :
    (x : Q ⊕ SumRequest S) → σ × (SmudgeStep → ℕ) → PMF (SmudgeReply S R x × σ × (SmudgeStep → ℕ))
  | .inl x, s => (g x s.1).map fun r => (r.1, r.2, s.2)
  | .inr x, s => if x.Fits cap T ∧ s.2 x.step < x.step.count H then
      (answer x).map fun v => (some v, s.1, update s.2 x.step (s.2 x.step + 1)) else .pure (none, s)

/-! ## The claim -/
/-- Smudging: for at most 128 signers and no resharing, the real box is close to the ideal one over a whole run. For
each program `p` and test `fin` with values in [0, 1], each order `a` in `(1, 4096]` and each grid `N ≥ 2^10` of the
lock's real error, the mean of `fin` in the real run is at most `(1.048 · mean in the ideal run)^(1 - 1/a)`. -/
def Smudging : Prop := ∀ (T N : ℕ) [NeZero N] (Q σ α : Type) (R : Q → Type) (g : (x : Q) → σ → PMF (R x × σ))
  (p : Prog (Q ⊕ SumRequest tableSampler) (SmudgeReply tableSampler R) α) (fin : α → σ × (SmudgeStep → ℕ) → ℝ≥0∞)
  (s : σ) (a : ℝ), T ≤ 128 → 2 ^ 10 ≤ N → (∀ b t, fin b t ≤ 1) → 1 < a → a ≤ 4096 →
  Hop.val (smudgeBox (SmudgeStep.cap T) T 0 g SumRequest.real) fin p (s, 0) ≤
    (ENNReal.ofReal 1.048 * Hop.val (smudgeBox (SmudgeStep.cap T) T 0 g (SumRequest.ideal N)) fin p (s, 0)) ^ (1 - 1 / a)
end Graupel
