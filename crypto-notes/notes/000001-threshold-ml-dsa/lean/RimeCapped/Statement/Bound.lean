import RimeCapped.Statement.Lemmas
/-! # Theorem 1, and the steps that lead to it -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Real Common Row
open scoped ENNReal
variable {ρ : Row} (κ : Choice) (D : Draws ρ)

/-! ## The terms -/
/-- Q_h: the adversary's q calls of the hashes, and those of the party in n other moves and of the verifier. -/
def hashes (ρ : Row) (q n : ℕ) : ℕ := q + (ρ.T + 3 * ρ.K + 7) * (n + 1)
/-- ε_once and ε₁: equal fresh bytes, collisions, guesses of tokens and seeds, and late preimages. The number n counts all moves, where proofs/rime-capped.md counts
Commits. ε₁ stands outside the division by p_pass, which is stronger. -/
def onceTerm (Qh n : ℕ) : ℝ := n ^ 2 / 2 ^ 385 + 3 * Qh ^ 2 / 2 ^ 513
def guessTerm (ρ : Row) (Qh n : ℕ) : ℝ := n * Qh / 2 ^ 382 + 2 * ρ.T * ρ.Qa * Qh / 2 ^ 512
/-- Λ_s and Λ₀. -/
def drawLoss (ρ : Row) : ℝ := κ.piece + ρ.Qa * (κ.nonce + κ.finer)
def endLoss (ρ : Row) : ℝ := 2 ^ 25 * ρ.Qa * (κ.e1 - 1) + 2816 / 2 ^ 110
/-- The price of a flag that was never shown. -/
def flip (ρ : Row) : Win → ℝ | .approval => 1 | .released => ρ.M / (ρ.M - 1)
/-- ε_core, for the terms key of MLWE and target of SelfTargetMSIS, and n calls of H. -/
def coreTerm (ρ : Row) (w : Win) (n : ℕ) (key target : ℝ) : ℝ := (ρ.Z + 1) / 2 ^ 130 + overTerm ρ + oldTerm ρ κ n + exp (loss ρ κ / κ.a) *
  (exp (endLoss κ ρ) * (key + stopTerm ρ + (κ.δ + stopTerm ρ + flip ρ w * (target + stopTerm ρ)))) ^ (1 - 1 / κ.a0)
/-- The bound on the core: ε_A, and ε_core after the step to exact draws. -/
def coreBound (ρ : Row) (w : Win) (n : ℕ) (key target : ℝ) : ℝ :=
  κ.δ + 1 / 2 ^ 250 + exp (drawLoss κ ρ) * coreTerm κ ρ w n key target ^ (1 - 1 / 2 ^ 14 : ℝ)
/-- The adversary makes at most q calls of the hashes and at most n other moves. -/
def Counted (𝒜 : Adversary D) (q n : ℕ) : Prop := ∀ i, Law.Calls Move.isOracle (𝒜 i) q ∧ Law.Calls (!·.isOracle) (𝒜 i) n

/-! ## The steps, on the games of Table 1 of proofs/rime-capped.md -/
/-- **Games 1, 3 and 5.** -/
def FrontStep : Prop := ∀ ρ : Row, 1 ≤ ρ.ns → ρ.ns ≤ ρ.K → 0 ≤ ρ.η * ρ.V1 → 0 ≤ ρ.η * ρ.VB → 0 ≤ ρ.P →
  ∀ (D : Draws ρ) i w (𝒜 : Adversary D) q n, Counted D 𝒜 q n → let Qh := hashes ρ q n
    chance D i w 𝒜 ≤ onceTerm Qh n + guessTerm ρ Qh n + Core.chance D D.laws w (front D i 𝒜) / D.passRate
/-- The mean chance on the early box with a copy of the piece, where img gives the law of the image. -/
def copied (w : Win) (B : Core.Caller ρ) (img : Mat → Pair → PMF (Vec 6 Fq)) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean ρ.piece fun x => mean D.samples fun s => mean (img a.2 x) fun t =>
    .ofReal (onCopy a.2 (real x) (fraction x) (Sim.wins w a t (B (a, s))) fun _ => none)
/-- **Game 12,** on grid pieces. The distinguisher is measurable and at most 1, as mlweR asks. -/
def Embedding : Prop := ∀ ρ κ, Fit ρ κ → ¬ ρ.stock → ∀ (D : Draws ρ) w (B : Core.Caller ρ), let e := exp (2816 / 2 ^ 111)
  (copied D w B fun A x => pure (image A (whole x))).toReal ≤ e * (keyTerm D w B + e * (copied D w B fun _ _ => unif _).toReal) ∧
    (∀ A b, Measurable (toRounded D w B A · b)) ∧ ∀ A f b, toRounded D w B A f b ≤ 1
/-- **The end.** On good matrices, Game 9 with a uniform image is bounded by SelfTargetMSIS. -/
def EndStep : Prop := ∀ ρ κ, Fit ρ κ → ∀ (D : Draws ρ) w (B : Core.Caller ρ),
  (Pr do
    let a ← sample (unif (Rho × Mat)); let x ← sample ρ.piece; let s ← sample D.samples
    pure (Good ρ κ a.2 ∧ (← ideal w a x (← sample (unif _)) (B (a, s))))) ≤
  flip ρ w * (boxFactor ρ κ * (World.rom.stmsis65 (toTarget D B) + stopTerm ρ))
/-- **Games 4 and 6 to 12, and the end.** -/
def CoreStep : Prop := ∀ ρ κ, Fit ρ κ → ∀ D : Draws ρ, D.Near κ → ∀ w (B : Core.Caller ρ) n, (∀ i, Law.Calls Core.Call.isHash (B i) n) →
  Core.chance D D.laws w B ≤ coreBound κ ρ w n (keyTerm D w B) (World.rom.stmsis65 (toTarget D B))

/-! ## The theorem -/
/-- The right side of Theorem 1 from the ideal key on. -/
def bound (w : Win) (q n : ℕ) (key target : ℝ) : ℝ := let Qh := hashes ρ q n
  onceTerm Qh n + guessTerm ρ Qh n + coreBound κ ρ w Qh key target / D.passRate
/-- **Theorem 1,** for an ideal key and a classical adversary. Embedding shows that toRounded is measurable and at most 1. -/
def Unforgeable : Prop := ∀ ρ κ, Fit ρ κ → ∀ D : Draws ρ, D.Near κ → ∀ i w (𝒜 : Adversary D) q n, Counted D 𝒜 q n →
  chance D i w 𝒜 ≤ bound κ D w q n (keyTerm D w (front D i 𝒜)) (World.rom.stmsis65 (toTarget D (front D i 𝒜)))
/-- The reductions' calls of H. The front adds two for each move. The solver of SelfTargetMSIS adds one for each attempt and three at the end, and the
distinguisher for stock pieces one for each attempt and seven at the end. Work is not counted. -/
def Hosts : Prop := ∀ (ρ : Row) (D : Draws ρ), (∀ c, ρ.passes c → Peak ρ.P c) →
  (∀ i (𝒜 : Adversary D) q n, Counted D 𝒜 q n → ∀ x, Law.Calls Core.Call.isHash (front D i 𝒜 x) (q + 2 * n)) ∧
  ∀ w (B : Core.Caller ρ) n, (∀ x, Law.Calls Core.Call.isHash (B x) n) → ∀ a t,
    Law.Calls (fun _ => true) (toTarget D B a t) (n + ρ.Qa + 3) ∧ Law.Calls (fun _ => true) (toStock D w B a t) (n + ρ.Qa + 7)
/-- The program inside toRounded, on any source, adds one call for each attempt and seven at the end. -/
def HostsInside : Prop := ∀ ρ : Row, (∀ c, ρ.passes c → Peak ρ.P c) → ∀ w (B : Core.Player ρ) n, Law.Calls Core.Call.isHash B n →
  ∀ (S : Source ρ) a t, Law.Calls (fun _ => true) (Box.run true S a.2 (Sim.wins w a t B)) (n + ρ.Qa + 7)
end RimeCapped
