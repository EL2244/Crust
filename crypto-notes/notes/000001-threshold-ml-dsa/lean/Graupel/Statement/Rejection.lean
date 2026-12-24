import Graupel.Statement.RejectionAbstract
import Graupel.Statement.RejectionSimulator
import Common.Hops.Game
/-! # Graupel: the rejection test hides the key

An attempt opens the value `v = E + r + L θ` and the accept bit `b`, and on accept a noisy response centred at
`κ x + c s`. This file states that these openings can be simulated without the signing key `s`. The test, the nonce, the
noise `E` and the mask `r` are the real ones of `Graupel.Statement.Plain`, on blocks whose residues are uniform.

The simulation has two steps. First, `v` is drawn from the public distribution `valueDistribution`, the bit accepts
at the public rate `acceptRate v` times a factor that reads the rounding error `ρ` of `Γ` (the test subtracts
`⟨e(c), Γ⟩`), and the response is centred at `κ x`. Over at most `M` attempts on at most `B` blocks, this step
takes a probability `p` of the simulation to at most `F p ^ (449/450) + min B M · blockTerm`, where `blockTerm` is about `2 ^ -196.7` and
`F = (blockFactor ^ min B M · attemptFactor ^ M) ^ (1/450)`: the form that a Renyi divergence of order 450 gives. At
`2 ^ 60` attempts, `F ≤ 2 ^ 0.115` and the added term is at most `2 ^ -136.7` (`FullCount`). Second, `ρ` is replaced
by a Gaussian vector that does not depend on the key, at a factor of `2 ^ 0.0001` (`ForgetsCentre`). `KeyFree` joins
the two steps: with `Γ` drawn once and hidden, the real attempts are bounded through a simulator that reads neither `s`
nor `Γ` and asks a game that holds a Gaussian vector alone. The rate lies between 0.455 and 0.5675, so a test that never
accepts does not meet the claim.

`valueDistribution` and `acceptRate` are defined in `Graupel.Statement.RejectionSimulator`. A simulator that draws
from them takes them as advice: a table over the `P ^ 4`, about `2 ^ 38.3`, values, or the 1,770 coefficients of
`valueDistribution`. This file does not state what computing them costs. `valueDistribution` lies within a factor
`1 ± 2⁻³⁵` of uniform (`ValueNearUniform`).

The adversary is classical, it knows the key, and it names each challenge after all that it has seen. The game shows no
commitment `w`, which the protocol opens at every attempt before the challenge, rejected attempts too (`commitW`).
The proof of unforgeability deals with `w` in an earlier step, with no hardness term: it draws each attempt's outcome
before `w`, at a factor of `(1 + 2 ^ -240) / (1 - 2 ^ -240)` an attempt and an added `2 ^ -200` for the matrices `A`
whose cosets the parties' noise does not smooth. That is why the adversary here may name a challenge with no `w` in
view. Ideal here: the residues are uniform and the Gaussians are exact, and the proof of unforgeability pays for these.
No control shows, at a nonzero key, that the bound catches a response that keeps `c s` (`Graupel.Witness.Lemmas`). -/
noncomputable section
namespace Graupel.Rejection
open Classical Finset Function Common MeasureTheory
open scoped ENNReal

/-! ## The noisy response -/
/-- `c s` as a real vector. -/
def challengeTimes (c : Challenge) (s : Pair) : RealPair := (fun k => (scale c s.1 k : ℤ), fun k => (scale c s.2 k : ℤ))
/-- The part of the parties' noise that smooths the nonce. Its widths are those of the scaled nonce, rounded up to integers, over `√120`. -/
def smoothing : ℝ × ℝ := (86355 / √120, 14393 / √120)
/-- The widths of the honest parties' summed noise, on the two parts of the response, cover the smoothing part. -/
def WideEnough (dev : ℝ × ℝ) : Prop := 7884 ≤ dev.1 ∧ 1314 ≤ dev.2
/-- The mean of the distributions `K y` over the probability measure `ν`. -/
def mixture {Y β : Type} [MeasurableSpace Y] [Inhabited β] (ν : Measure Y) (K : Y → PMF β) : PMF β :=
  if h : ∑' b, ∫⁻ y, K y b ∂ν = 1 then ⟨fun b => ∫⁻ y, K y b ∂ν, h ▸ ENNReal.summable.hasSum⟩ else pure default
/-- An integer near `μ` with noise of width `dev` in two parts: a continuous Gaussian of width `g` moves the centre, and a
discrete Gaussian draws at the width that is left. -/
def blurred (g dev μ : ℝ) : PMF ℤ :=
  mixture (ProbabilityTheory.gaussianReal 0 1) fun t => gauss √(dev ^ 2 - g ^ 2) (μ + g * t)
/-- A response centred at `μ`, with noise of the widths `dev`. -/
def noisyResponse (dev : ℝ × ℝ) (μ : RealPair) : PMF Pair :=
  do pure (← each _ fun i => blurred smoothing.1 dev.1 (μ.1 i), ← each _ fun i => blurred smoothing.2 dev.2 (μ.2 i))

/-! ## One attempt, real and simulated -/
/-- An attempt shows `v`, and the response on accept. -/
abbrev Outcome := Fin P4 × Option Pair
/-- The outcome for the value `l`, the accept bit and the centre `μ` of the response. -/
def outcome (l : Fin P4) (acc : Bool) (dev : ℝ × ℝ) (μ : RealPair) : PMF Outcome :=
  if acc then (noisyResponse dev μ).map fun Z => (l, some Z) else pure (l, none)
/-- How an attempt is answered, for a block, a position in it, a challenge, the widths of the noise and an offset that
the adversary subtracts from the centre (the shares of corrupt parties). -/
abbrev Answer := PlainBlock → Fin 7 → Challenge → ℝ × ℝ → RealPair → PMF Outcome
/-- The real attempt: the rejection test decides, and the response is centred at `κ x + c s`. -/
def real (s : Pair) (Γ : Gamma) : Answer := fun b k c dev u =>
  let v := rejectionTest b k c s Γ
  outcome v.1 (v.2 (rangeOf v.1)) dev (scaledNonce (nonce b k) + challengeTimes c s - u)
/-- True with probability `p`, cut at 1. -/
def coin (p : ℝ) : PMF Bool := PMF.ofFintype (fun b => if b then min (.ofReal p) 1 else 1 - min (.ofReal p) 1) (by
  simp [add_tsub_cancel_of_le (min_le_right (ENNReal.ofReal p) 1)])
/-- `1 / L`, where `L` is the scale of the log-ratio `θ` in `v`, about `2 ^ 35.9`. -/
def slope : ℝ := 1488938569 / 93954437972059348050
variable (P₀ : PMF (Fin P4)) (g : Fin P4 → ℝ)
/-- The simulated `v` and accept bit: `v` from `P₀`, and a bit of rate `g(v) exp(-⟨e(c), ρ⟩ / L)`. -/
def flag (ρ : Fin 128 → ℝ) (c : Challenge) : PMF (Fin P4 × Bool) := P₀.bind fun l =>
  (coin (g l * Real.exp (-slope * ∑ k, autocorrelation c k * ρ k))).map (l, ·)
/-- The simulated attempt, whose response is centred at `κ x`. It reads `ρ` and not the key. -/
def simulated (ρ : Fin 128 → ℝ) : Answer := fun b k c dev u =>
  (flag P₀ g ρ c).bind fun v => outcome v.1 v.2 dev (scaledNonce (nonce b k) - u)

/-! ## The two games -/
/-- A block whose residues are uniform, as in the ideal side of the generator's problem. -/
def idealBlock : PMF PlainBlock := (unif Residues).map fun φ j t π => stepMaps π (φ j t π)
/-- A request for the attempt at position `k` of block `no`, with a challenge, the widths of the noise and an offset. -/
structure Request where (no : ℕ) (k : Fin 7) (c : Challenge) (dev : ℝ × ℝ) (u : RealPair)
/-- The adversary asks for one to eight new blocks, which stay hidden, or for an attempt. -/
abbrev Call := Fin 8 ⊕ Request
abbrev Call.Reply : Call → Type := Two (fun _ => Unit) fun _ => Option Outcome
/-- How the game on attempts answers a call. Its state is the blocks and the positions used. A call for new blocks draws
them while the cap on blocks allows. A call for an attempt is answered once for each position, on a good challenge and
with wide enough noise, while the cap on attempts allows. -/
def attemptsHost (blockCap attemptCap : ℕ) (answer : Answer) : (x : Call) → List PlainBlock × List (ℕ × Fin 7) →
    Prog Empty Nothing (Call.Reply x × List PlainBlock × List (ℕ × Fin 7))
  | .inl nb, s => if s.1.length + nb < blockCap then
      (fun b => ((), s.1 ++ List.ofFn b, s.2)) <$> sample (each (nb + 1) fun _ => idealBlock) else pure ((), s)
  | .inr x, s => match s.1[x.no]? with
    | some b => if (x.no, x.k) ∉ s.2 ∧ s.2.length < attemptCap ∧ GoodChallenge x.c ∧ WideEnough x.dev then
        (fun v => (some v, s.1, (x.no, x.k) :: s.2)) <$> sample (answer b x.k x.c x.dev x.u)
      else pure (none, s)
    | none => pure (none, s)
/-- The game on attempts, with caps on blocks and attempts. The adversary wins if it returns true. -/
def attempts (blockCap attemptCap : ℕ) (answer : Answer) : Game Unit Call.Reply Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (pure ((), ([] : List PlainBlock), ([] : List (ℕ × Fin 7))))
    (attemptsHost blockCap attemptCap answer) fun b _ => pure b
/-- The game on flags. A vector `ρ` is drawn once and stays hidden, and at most `N` calls on good challenges get a
simulated `v` and accept bit. -/
def flags (error : PMF (Fin 128 → ℝ)) (N : ℕ) : Game Unit (fun _ : Challenge => Option (Fin P4 × Bool)) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) ((fun ρ => ((), ρ, 0)) <$> sample error)
    (fun c s => if s.2 < N ∧ GoodChallenge c then (fun v => (some v, s.1, s.2 + 1)) <$> sample (flag P₀ g s.1 c)
      else pure (none, s)) fun b _ => pure b
/-- A Gaussian vector of width 2 on the grid `2 ^ -bits`. -/
def gridGaussian (bits : ℕ) : PMF (Fin 128 → ℝ) :=
  each 128 fun _ => (gauss (2 * 2 ^ bits)).map fun z => (z : ℝ) / 2 ^ bits

/-! ## The simulator with no key -/
/-- The game on attempts in which the answer reads a secret that is drawn once, at the start, and stays hidden. -/
def hiddenAttempts {S : Type} (blockCap attemptCap : ℕ) (secret : PMF S) (answer : S → Answer) :
    Game Unit Call.Reply Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim)
    ((fun γ => ((), γ, ([] : List PlainBlock), ([] : List (ℕ × Fin 7)))) <$> sample secret)
    (fun x s => (fun r => (r.1, s.1, r.2)) <$> attemptsHost blockCap attemptCap (answer s.1) x s.2) fun b _ => pure b
/-- How the simulator answers a call. It draws new blocks itself, with the caps and checks of the game on attempts. For
an attempt it asks the game on flags for `v` and the accept bit, and on accept it centres the response at `κ x`, less the
offset. -/
def serveFlags (blockCap attemptCap : ℕ) : (x : Call) → List PlainBlock × List (ℕ × Fin 7) →
    Prog Challenge (fun _ : Challenge => Option (Fin P4 × Bool)) (Call.Reply x × List PlainBlock × List (ℕ × Fin 7))
  | .inl nb, s => if s.1.length + nb < blockCap then
      (fun b => ((), s.1 ++ List.ofFn b, s.2)) <$> sample (each (nb + 1) fun _ => idealBlock) else pure ((), s)
  | .inr x, s => match s.1[x.no]? with
    | some b => if (x.no, x.k) ∉ s.2 ∧ s.2.length < attemptCap ∧ GoodChallenge x.c ∧ WideEnough x.dev then .ask x.c fun v =>
        (fun o => (some o, s.1, (x.no, x.k) :: s.2)) <$>
          sample (outcome (v.getD (0, false)).1 (v.getD (0, false)).2 x.dev (scaledNonce (nonce b x.k) - x.u))
      else pure (none, s)
    | none => pure (none, s)
/-- The simulator runs the adversary once against the game on flags, and answers its calls by `serveFlags`. It reads
neither the key nor `Γ`, and it asks the game on flags once for each attempt. -/
def simulator (blockCap attemptCap : ℕ) (B : Unit → Prog Call Call.Reply Bool) :
    Unit → Prog Challenge (fun _ : Challenge => Option (Fin P4 × Bool)) Bool :=
  fun _ => Prod.fst <$> (B ()).serve (serveFlags blockCap attemptCap) ([], [])

/-! ## The claim -/
/-- Real attempts against simulated ones, for each key that passes the test and each `Γ` that the dealer's rounding can give. Each block pays the factor
`blockFactor` and adds `blockTerm`, and each attempt pays the factor `attemptFactor`. The number of blocks is taken as the
smaller of the two caps. -/
def Simulates : Prop := ∀ blockCap attemptCap, ∀ s ∈ testedKey.support, ∀ Γ ∈ (roundedGamma (gammaCentre s)).support, ∀ B,
  (attempts blockCap attemptCap (real s Γ)).chance B ≤
    (blockFactor ^ min blockCap attemptCap * attemptFactor ^ attemptCap) ^ (1 / 450 : ℝ) *
      (attempts blockCap attemptCap (simulated P₀ g fun k => Γ k - gammaCentre s k)).chance B ^ (449 / 450 : ℝ) +
    (min blockCap attemptCap : ℕ) * blockTerm
/-- Up to `2 ^ 60` attempts, the factor of `Simulates` is at most `2 ^ 0.115` and its added term at most `2 ^ -136.7`. -/
def FullCount : Prop := ∀ blockCap attemptCap : ℕ, attemptCap ≤ 2 ^ 60 →
  (blockFactor ^ min blockCap attemptCap * attemptFactor ^ attemptCap) ^ (1 / 450 : ℝ) ≤ 2 ^ (0.115 : ℝ) ∧
    (min blockCap attemptCap : ℕ) * blockTerm ≤ 2 ^ (-136.7 : ℝ)
/-- The rounding error of `Γ` at any centre `a` against a Gaussian vector. -/
def ForgetsCentre : Prop := ∀ N bits, N ≤ 2 ^ 60 → 11 ≤ bits → ∀ a B,
  (flags P₀ g ((roundedGamma a).map fun Γ k => Γ k - a k) N).chance B ≤
    2 ^ (0.0001 : ℝ) * (flags P₀ g (gridGaussian bits) N).chance B
/-- The joined claim. Real attempts, with `Γ` drawn once and hidden, against the simulator run on the game on flags, in
which a Gaussian vector stands in for the rounding error of `Γ`. The right side reads neither the key nor `Γ`. -/
def KeyFree : Prop := ∀ blockCap attemptCap bits, attemptCap ≤ 2 ^ 60 → 11 ≤ bits → ∀ s ∈ testedKey.support, ∀ B,
  (hiddenAttempts blockCap attemptCap (roundedGamma (gammaCentre s)) (real s)).chance B ≤
    (blockFactor ^ min blockCap attemptCap * attemptFactor ^ attemptCap) ^ (1 / 450 : ℝ) *
      (2 ^ (0.0001 : ℝ) * (flags P₀ g (gridGaussian bits) attemptCap).chance (simulator blockCap attemptCap B)) ^
        (449 / 450 : ℝ) +
    (min blockCap attemptCap : ℕ) * blockTerm
/-- The claim, for the simulator's distribution `valueDistribution` and rates `acceptRate`, which are the same for all
keys: the rates lie in `[0.455, 0.5675]`, the distribution lies within `1 ± 2⁻³⁵` of uniform, and the two steps and the
joined claim hold. -/
def Claim : Prop := (∀ v, 0.455 ≤ acceptRate v ∧ acceptRate v ≤ 0.5675) ∧ ValueNearUniform ∧ FullCount ∧
  Simulates valueDistribution acceptRate ∧ ForgetsCentre valueDistribution acceptRate ∧
    KeyFree valueDistribution acceptRate
end Graupel.Rejection
