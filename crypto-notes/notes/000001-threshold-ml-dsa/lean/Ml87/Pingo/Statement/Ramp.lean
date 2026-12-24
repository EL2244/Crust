import Ml87.Pingo.Statement.Stock
import Ml87.Pingo.Statement.Lift
import Ml87.Pingo.Statement.Base.Embeds
/-! # Parts (b) and (c): keys on a ramp

A ramp key has the widths listed in `rampRows`. `Lifted` is the lift of `Statement/Lift` for each game as in K7 of `proofs/pingo.md`, and `Ramp.Embeds` is K7 in
this shape. For one dealer who draws exactly, the key-only term of `Core` is then at
most `e^Λ K_β^(1/β) (MLWE + 2⁻³⁸⁰ + SelfTargetMSIS)^(1 - 1/β)` with ML-DSA-87's own MLWE (`OnLift`), and at most `1 + 2⁻¹⁴` times MLWE with continuous errors plus SelfTargetMSIS (`OnRamp`). The first problem of
(c) is an assumption of its own at these widths. SelfTargetMSIS is the form with two calls of the hash, as in `Statement/Stock`. `Statement/LiftSize` sizes `K_β` for the three lifted keys.

**The rate.** The rule for `κ` is free and `R` has no bound here (`Ml87/Pingo/Rate` bounds it for the program Shape on all 17 rows). In (b) the term `2⁻³⁸⁰`
alone makes the right side pass 1 from `R` near `2³⁰⁴`, `2³⁶⁸` and
`2³⁷⁹` on the keys of 61, 10 and 1 bit,
and at each `R` on the eight rows of the rebalanced and the narrow key (computed). So (b) has content on nine rows.

**Not priced.** Time and precision. Each reduction runs the forger once, draws a deal and a Gaussian exactly, and reads real numbers: the samples in (c), and exact quotients of infinite sums in (b). At 17 of 25 a deal has
2,042,975 pieces, and one call of `handed.rests` takes about `2³⁵` steps, in each round of the loop (computed).

**Factors.** `K_β` is taken at the widths of the key. The factor `e^Λ` is read at `2⁻³⁰⁰`, which bounds `Λ_L` on each row. -/
noncomputable section
namespace Ml87.Pingo
open Classical Finset Real _root_.Pingo
open Common Coin Ramp
open _root_.JointTest (accepting solving real)

/-- Rows of Table 2 of `proofs/pingo-keys.md`, by `N` and `T'`: the size of the groups, the variances of a piece and of a noise in units of `ρ²`, and the weights. -/
def units : List ((ℕ × ℕ) × ℕ × ℚ × ℚ × List ℕ) := [((10, 4), 4, 6.607, 41.25, [41652, 10773, 12274, 9964]), ((13, 7), 3, 0.1676, 17.49, [36569, 13656, 9643]),
  ((13, 9), 3, 0.06398, 1.36, [102366, 48275, 33213]), ((19, 13), 3, 0.006919, 4.678, [33002, 14348, 9865]), ((25, 17), 3, 0.0005744, 11.18, [14840, 5904, 4183])]
/-- The ramp of a row at the widths `ϱ`, with the variances rounded up to whole squared steps. -/
def rampAt (ρ : Row) (ϱ : ℚ × ℚ) : Ramp :=
  let x := (units.lookup (ρ.N, ρ.active)).getD (0, 0, 0, []); let steps (v : ℚ) := (⌈v * ϱ.1 ^ 2 * 2 ^ 20⌉₊, ⌈v * ϱ.2 ^ 2 * 2 ^ 20⌉₊)
  ⟨x.1, steps x.2.1, steps x.2.2.1, x.2.2.2⟩
/-- The seventeen rows on a ramp, each with its widths: the keys of 61, 10 and 1 bit, the rebalanced key and the narrow key. -/
def rampRows : List ((Row × ℕ) × ℚ × ℚ) := (rows.drop 11).zip
  (.replicate 3 (2.7, 2.03) ++ .replicate 3 (3, 2.55) ++ .replicate 3 (3.6, 3.1) ++ .replicate 4 (3.5, 0.9) ++ .replicate 4 (1, 0.663))
/-- The widths of the errors in (c). -/
def errors (ϱ : ℚ × ℚ) : ℝ × ℝ := (√(ϱ.1 ^ 2 - 2⁻¹ ^ 18), √(ϱ.2 ^ 2 - 2⁻¹ ^ 18))
/-- The deviations of the hidden sum, in units of the key. -/
def deviations (K : Ramp) (ρ : Row) : ℝ × ℝ := (√(K.onRow ρ spread).1 / 2 ^ 10, √(K.onRow ρ spread).2 / 2 ^ 10)

/-- **The rows meet the premises on the numbers.** The hidden sum is at least as wide as the key and under 0.1% wider, and `Λ_L = 3840 · 3 n_p ϑ(v₀/2)` is under `2⁻³⁰⁰`. -/
def RampRows : Prop := rampRows.length = 17 ∧ ∀ x ∈ rampRows, let ρ := x.1.1; let K := rampAt ρ x.2; let a := deviations K ρ
  let Λ := K.onRow ρ fun n _ c v w => 3840 * (3 * n * Gauss.delta √((1 / v + c / w)⁻¹ / 2))
  ρ.key = .ramp ∧ Shaped ρ ∧ K.beta.length = K.s ∧ K.Roomy ρ (errors x.2) ∧ (x.2.1 ≤ a.1 ∧ a.1 < 1.001 * x.2.1) ∧ (x.2.2 ≤ a.2 ∧ a.2 < 1.001 * x.2.2) ∧
  Λ.1 < 2⁻¹ ^ 300 ∧ Λ.2 < 2⁻¹ ^ 300

/-- The game that the lift reads: the open values of a deal, and a Gaussian around `m(y)` in place of the hidden sum. -/
def posterior {ρ : Row} {K : Ramp} (U : Finset (Fin ρ.N)) {W : World} (G : Reader K ρ W.Q W.R) : Lift.Game W where
  Known := K.Draw ρ
  State := G.X × K.Draw ρ
  known := (K.draw ρ).map (·.opened U)
  hidden o := (fun j => gauss (2 ^ 10 * (deviations K ρ).1) ((o.centre U).1 j), fun j => gauss (2 ^ 10 * (deviations K ρ).2) ((o.centre U).2 j))
  first a o := do let x ← G.before a.2; pure ((x, o), G.shift x o)
  last σ φ t := G.after σ.1 σ.2 φ t
/-- **The lift on a ramp**, for each game as in K7, all oracles beside a uniform matrix, and each set `U` of `f` parties. -/
def Lifted : Prop := ∀ (ρ : Row) (K : Ramp) (U : Finset (Fin ρ.N)) (W : World) (G : Reader K ρ W.Q W.R) (ϱ : ℝ × ℝ) (β : ℝ), Shaped ρ → K.Keeps ρ → #U = ρ.f →
  W.matrix = sample (unif _) → let a := deviations K ρ; 0 < ϱ.1 → 0 < ϱ.2 → ϱ.1 ≤ a.1 → ϱ.2 ≤ a.2 → a.1 ≤ 4 → a.2 ≤ 4 → 1 < β →
  W.Pr (G.play U) ≤ exp (2⁻¹ ^ 300) * (Lift.K ϱ β).toReal ^ (1 / β) * (W.mlwe87 ((posterior U G).reduction a (·.centre U)) + 1 / 2 ^ 380 +
    Ladder.onUniform W ((posterior U G).solver a (·.centre U))) ^ (1 - 1 / β)

/-- What the proof hands out when the parties in `C ⊆ U` are corrupt: the pieces that a party of `U` holds, all estimates and the fraction. -/
def handed [Nonempty Scores.KeptWords] {ρ : Row} (b : ℕ) (K : Ramp) (shape : Shape) (U C : Finset (Fin ρ.N)) : Handed (design ρ b Pair) where
  Open := K.Draw ρ × Pair
  seen := K.seen U
  part o := o.1.store shape
  rests o A := ∑ i ∈ A.1 \ C, (o.1.part shape i A.1).pair + (1024 : ℝ)⁻¹ • real (o.2 - o.1.total)
/-- The open values and the fraction in the game `posterior`, which the solver of SelfTargetMSIS draws for itself. -/
def shownAt {ρ : Row} (K : Ramp) (U : Finset (Fin ρ.N)) : PMF (K.Draw ρ × Pair) := do
  let o := (← K.draw ρ).opened U
  pure (o, frac ((← Ladder.gaussAt (2 ^ 10 * (deviations K ρ).1) (2 ^ 10 * (deviations K ρ).2) (o.centre U)) + o.total))

/-- **Part (c).** All sets of `T'` parties can be active, `U` is a set of `f` parties around the corrupt ones, and these get their stores from the handed values. -/
def OnRamp : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (ϱ : ℚ × ℚ) (shape : Shape) (C U : Finset (Fin ρ.N)),
  ((ρ, b), ϱ) ∈ rampRows → C ⊆ U → #U = ρ.f → let K := rampAt ρ ϱ; let deal := K.deal ρ shape; let o := handed b K shape U C
  (∀ d ∈ deal.support, ∀ i ∈ C, o.part (o.seen d.1) i = d.1.2 i) ∧ Ends C o (fun _ => True) deal fun B =>
    (1 + 2⁻¹ ^ 14) * (advantage U (errors ϱ) (accepting B) + World.rom.stmsis87 (solving (deal.map fun d => K.seen U d.1) B))

/-- **Part (b)**, in the setting of part (c), for each order `β` above 1. -/
def OnLift : Prop := ∀ [Nonempty Scores.KeptWords] (ρ : Row) (b : ℕ) (ϱ : ℚ × ℚ) (shape : Shape) (C U : Finset (Fin ρ.N)) (β : ℝ),
  ((ρ, b), ϱ) ∈ rampRows → C ⊆ U → #U = ρ.f → 1 < β → let K := rampAt ρ ϱ
  Lift.K (ϱ.1, ϱ.2) β ≠ ⊤ ∧ Ends C (handed b K shape U C) (fun _ => True) (K.deal ρ shape) fun B =>
    exp (2⁻¹ ^ 300) * (Lift.K (ϱ.1, ϱ.2) β).toReal ^ (1 / β) *
      (World.rom.mlwe87 ((posterior (W := .rom) U (dealer (accepting B))).reduction (deviations K ρ) (·.centre U)) + 1 / 2 ^ 380 +
        World.rom.stmsis87 (solving (shownAt K U) B)) ^ (1 - 1 / β)

end Ml87.Pingo
