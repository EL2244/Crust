import Common.Ladder.Statement.OneOracle
/-! # Controls for Hint-MLWE, MLWE with a rounded secret, SelfTargetMSIS with one oracle and key-only forgery: statements

Each problem is tested both ways: a program that does not read its instance gains nothing, and a weak instance falls. -/
noncomputable section
namespace Common.Ladder.Problems
open Classical
open scoped ENNReal

/-- Hint-MLWE: the hints alone tell nothing, and without them the problem is MLWE. -/
def BlindHints : Prop := ∀ (W : World) (N : ℕ) (χ ν : PMF Pair),
  (∀ D : Rho × Mat → (Fin N → Hint) → W.Prog Prop, W.hintMlwe N χ ν (fun a y => D a y.2) = 0) ∧
  ∀ D : W.Distinguisher (Vec 6 Fq), W.hintMlwe N χ ν (fun a y => D a y.1) = W.mlwe χ D
/-- One hint whose noise `r` is known solves the problem under each secret: its image, less that of `r`, is `c t`. -/
def HintsShow : Prop := ∀ (W : World) (N : ℕ) (i : Fin N) (χ : PMF Pair) (r : Pair), 1 - 1 / q - 1 / 2 ^ 400 ≤
  W.hintMlwe N χ (pure r) fun a y => pure (image a.2 ((y.2 i).2 - r) = scale (sampleInBall (y.2 i).1) y.1)
/-- The answers of the hash in the hints are uniform and independent, and each hint has noise of its own. -/
def HintDraws : Prop := ∀ (N : ℕ) (ν : PMF Pair), (∀ s, (hintsOf N ν s).map (fun h i => (h i).1) = unif (Fin N → Out)) ∧
  (hintsOf N ν 0).map (fun h i => (h i).2) = each N fun _ => ν
/-- MLWE with a rounded secret: the fraction alone tells nothing, no fraction passes 1/2, it is not 0 at a positive width, and
at width 0 the secret is 0 and shows. -/
def Rounded : Prop := (∀ (a1 a2 : ℝ) (D : Mat → Vec 5 ℝ × Vec 6 ℝ → Vec 6 Fq → ℝ≥0∞),
    mlweR a1 a2 (fun A f _ => D A f 0) = 0 ∧
    ((∀ A f b, (∀ i, |f.1 i| ≤ 1 / 2) → (∀ i, |f.2 i| ≤ 1 / 2) → D A f b = 0) → mlweR a1 a2 D = 0) ∧
    (a1 ≠ 0 → (∀ A f b, f.1 ≠ 0 → D A f b = 0) → mlweR a1 a2 D = 0) ∧
    (a2 ≠ 0 → (∀ A f b, f.2 ≠ 0 → D A f b = 0) → mlweR a1 a2 D = 0)) ∧
  1 / 2 ≤ mlweR 0 0 fun _ _ b => if b = 0 then 1 else 0

/-- A solution of the problem with one oracle: `μ`, `u`, `z` and `c`. -/
abbrev Solution := Bytes × Vec 6 Fq × Vec 5 Fq × (Fin 256 → ℤ)
/-- One of `u`, `z` and `c` passes the bound. -/
def Long (ζ : ℕ) (y : Solution) : Prop := ζ < size (centred y.2.1) ∨ ζ < size (centred y.2.2.1) ∨ ζ < size y.2.2.2
/-- A solver that fixes `μ`, the oracle's input `w` and `z` with no look at `t`, asks for the challenge and takes the `u` that fits. -/
def fitOne (B : Mat → One (Bytes × Vec 6 Fq × Vec 5 Fq)) (A : Mat) (t : Vec 6 Fq) : One Solution := do
  let y ← B A; let c ← call (y.1, y.2.1)
  pure (y.1, y.2.1 - (A.app y.2.2 + scale c t), y.2.2, c)
/-- A solver that does so on the instances that meet `E`, and gives the challenge 0 on the others. -/
def onlyIf (E : Mat × Vec 6 Fq → Prop) (A : Mat) (t : Vec 6 Fq) : One Solution :=
  if E (A, t) then fitOne (fun _ => pure ([], 0, 0)) A t else pure ([], 0, 0, 0)
/-- SelfTargetMSIS with one oracle: such a solver wins the published instance with at most 0.18, and wins for sure at the bound
`(q - 1)/2`, where a solver for the instances in `E` wins with the share of `E`, so `A` and `t` are uniform. A long `u`, `z` or
`c` never counts. -/
def FitsOne : Prop := (∀ B, stmsisPublished (fitOne B) ≤ 0.18) ∧ (∀ B, stmsisOne uniformBall 4190208 (fitOne B) = 1) ∧
  (∀ E, stmsisOne uniformBall 4190208 (onlyIf E) = ((unif (Mat × Vec 6 Fq)).toOuterMeasure {x | E x}).toReal) ∧
  ∀ y : Mat → Vec 6 Fq → Solution,
    (∀ κ ζ, (∀ A t, Long ζ (y A t)) → stmsisOne κ ζ (fun A t => pure (y A t)) = 0) ∧
    ((∀ A t, Long 724481 (y A t)) → stmsisPublished (fun A t => pure (y A t)) = 0)

/-- A scheme whose key is a bit, which is public and which the verifier asks for. -/
def openBit : SigScheme Empty fun _ => Unit :=
  ⟨Bool, Bool, Bool, (fun k => (k, k)) <$> sample (unif Bool), fun _ _ => pure none, fun k _ s => pure (s = k)⟩
/-- Key-only forgery: the forger gets the key that the verifier reads. -/
def KeyIsRead : Prop := openBit.nma .closed (fun k => pure ([], k)) = 1 ∧
  openBit.nma .closed (fun _ => pure ([], false)) = 1 / 2 ∧ openBit.nma .closed (fun k => pure ([], !k)) = 0
/-- With `t₀` hidden, a forger sees no more than `t₁`, and no forger tells the keys `t = 0` and `t = 1`. With `t₀` shown it sees `t`. -/
def LowIsHidden : Prop := (∀ t, shown true t = t) ∧ (∀ t t', high t = high t' ↔ shown false t = shown false t') ∧
  ∀ (W : World) (ω : ℕ), (∀ B, W.nma false (pure (0, 1)) ω B = W.nma false (pure 0) ω B) ∧
    ∀ χ L, W.env.Pr ((fun k => k.1.2 = image k.2.1.2 k.2.2) <$> (W.mldsa true χ L ω).keygen) = 1
end Common.Ladder.Problems
