import Cost.Proof.Leak.Defs
import Cost.Proof.Nilas.Sampler
/-! # The leak machine: the parts of the proof -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Val Cost.Mldsa Cost.Ladder
open Cost.Short (pairOf)
open Cost.Nilas (lib)
open Data (code)
open Matrix
open scoped MatrixOrder

/-! ## The draws are near their laws -/
def DrawNear : Prop := ∀ (a d : ℕ) (x : ℤ), 0 < d → 4 * d ≤ a → a ≤ 2 ^ 14 * d →
  statDist (gauss √(a / d) (x / 2 ^ 512)) (drawAt a d (window a d) (base a d (window a d)) x) ≤ 1 / 2 ^ 545
def RestNear : Prop := ∀ (a d : ℕ) (x : ℤ), 0 < d → 36 * d ≤ a → a ≤ 625 * d →
  statDist (Common.Ladder.rest √(a / d) (x / 2 ^ 512)) (restAt' a d (window a d) (base a d (window a d)) x) ≤ 1 / 2 ^ 530
def LadderNear : Prop := ∀ a d J : ℕ, 0 < d → J ≤ 254 → 49 * (foot a d J).2 ≤ (foot a d J).1 → (foot a d J).1 ≤ 2 ^ 18 * (foot a d J).2 →
  statDist (gauss √(a / d)) (ladder a d J) ≤ 1 / 2 ^ 545
def CellNear : Prop := ∀ σ : ℝ, 1 ≤ σ → statDist (Flurry.cell 512 σ) (gauss (2 ^ 512 * σ)) ≤ 1 / 2 ^ 509
/-- The values that the draws can give. -/
def Supports : Prop := (∀ (a d T : ℕ) l x, l.length = 2 * T + 1 → ∀ z ∈ (drawAt a d T l x).support, |z - x / 2 ^ 512| ≤ (T : ℤ) + 1) ∧
  ∀ a d J, ∀ z ∈ (ladder a d J).support, |z| ≤ 4 ^ J * (window (foot a d J).1 (foot a d J).2 + 240 : ℕ)

/-! ## The walk keeps to the grid -/
def Within (k : ℕ) (x : Pair) : Prop := (∀ i, |x.1 i| ≤ 2 ^ k) ∧ ∀ i, |x.2 i| ≤ 2 ^ k
/-- The exact point of a hint. -/
def pointOf (M : Machine) (x : Ask) (w : Walk) (g : Pair) : Copy := let C := times₂ x.c; let e := gridPoint 512 g
  x.point w.b (w.V, onCopy (CFC.sqrt (diagonal (M.noise x) - C * w.b⁻¹ * Cᵀ)) (WithLp.toLp 2 (Sum.elim e.1 e.2)))
def WalkNear : Prop := ∀ large, let M := machine large; let Γ := grid large; ∃ Inv : ℕ → Mem → Walk → Prop,
  (∀ j g, Within 13 j → Within 522 g → Inv 0 (begun large j g) ⟨M.first, Γ.keep [j, g] [] M.first (M.copy j (gridPoint 512 g)), [j, g], []⟩) ∧
  ∀ n s w x g, n < 2 ^ 64 → Inv n s w → Small x → M.Takes x w.b → (M.less x w.b - (1 / 2 ^ 26 : ℝ) • (1 : Precision)).PosSemidef → Within 518 g →
    (∀ i, |((Sum.elim (centres x s g).1 (centres x s g).2 i : ℤ) : ℝ) / 2 ^ 512 - pointOf M x w g i| ≤ 1 / 2 ^ 510) ∧
    Inv (n + 1) (after x s g) ⟨M.less x w.b, Γ.keep (g :: w.drawn) (x :: w.asked) (M.less x w.b)
      (w.V - onCopy ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) (pointOf M x w g)), g :: w.drawn, x :: w.asked⟩

/-! ## Code -/
abbrev part {n : ℕ} : Rep (Part n) := both (table (sized 855)) (table (sized 770))
abbrev mem : Rep Mem := both part part
/-- A code that plays the draw on any port. -/
abbrev Draws {α : Type} (v : Val) (p : PMF α) (r : Rep α) (c : Code) (n : ℕ) : Prop :=
  ∀ (Q : Type) (R : Q → Type) (J : Port Q R), Ex lib 0 J v (sample p) r c n
def CellsCode : Prop := ∀ x ∈ [(1, 1, 1, 1), (625, 1, 36, 1), (625, 1, 225, 4)], Made (2 ^ 14) fun c => ∀ v,
  Draws v (cellsBy x.1 x.2.1 x.2.2.1 x.2.2.2) (pairOf 530) c (2 ^ 42)
def GaussCode : Prop := Made (2 ^ 13) fun c => ∀ m₁ m₂, 10 ≤ m₁ → m₁ ≤ 2 ^ 30 → 10 ≤ m₂ → m₂ ≤ 2 ^ 30 →
  Draws (pair (num m₁) (num m₂)) (gaussPair m₁ m₂) (pairOf 30) c (2 ^ 39)
/-- On (the four numbers, the centres). `T` bounds both windows. -/
def AroundCode : Prop := Made (2 ^ 13) fun c => ∀ a₁ d₁ a₂ d₂ T b u w, a₁ < 2 ^ 24 → a₂ < 2 ^ 24 → 0 < d₁ → 4 * d₁ ≤ a₁ → 0 < d₂ → 4 * d₂ ≤ a₂ →
  window a₁ d₁ ≤ T → window a₂ d₂ ≤ T → T ≤ 2 ^ 12 → 530 ≤ b → b ≤ 650 → pairOf b u w →
    Draws (pair (code (a₁, d₁, a₂, d₂)) w) (aroundBy a₁ d₁ a₂ d₂ u) (pairOf (b - 510)) c (T * 2 ^ 33 + 2 ^ 39)
def RestCode : Prop := ∀ large, let a := (left large).1; let d := (left large).2; Made (2 ^ 13) fun c => ∀ g w, pairOf 530 g w →
  Draws w (indep₂ (fun i => restAt' 625 1 (window 625 1) (base 625 1 (window 625 1)) (-frac (g.1 i)))
    fun i => restAt' a d (window a d) (base a d (window a d)) (-frac (g.2 i))) (pairOf 20) c (2 ^ 44)
/-- On ((T, k, the challenge), the state, the cells). -/
def StepCode : Prop := Made (2 ^ 19) fun c => ∀ (x : Ask) s g u w z, Small x → ball x.c u → mem s w → pairOf 530 g z →
  Ev lib (pair (pair (num x.T) (pair (num x.k) u)) (pair w z)) (centres x s g, after x s g) (both (pairOf 650) mem) c (2 ^ 42)
/-- On (j, the cells): the fractions, and the first state. -/
def BegunCode : Prop := ∀ large, (Made 4500 fun c => ∀ (g : Pair) w, pairOf 530 g w →
    Ev lib w ((fun i => frac (g.1 i), fun i => frac (g.2 i)) : Pair) (pairOf 530) c (2 ^ 32)) ∧
  Made 420000 fun c => ∀ j g u w, pairOf 20 j u → pairOf 530 g w → Ev lib (pair u w) (begun large j g) mem c (2 ^ 41)
/-- The two steps of the machine. -/
def StartCode : Prop := ∀ large, Made 470000 fun c => ∀ v, Draws v (startBy large) (both (pairOf 28) mem) c (2 ^ 46 - 2 ^ 40)
def HintCode : Prop := Made 550000 fun c => ∀ (x : Ask) s u w, Small x → ball x.c u → mem s w →
  Draws (pair (pair (num x.T) (pair (num x.k) u)) w) (hintBy x s) (both (maybe (pairOf 140)) mem) c (2 ^ 44 - 2 ^ 30)
end Cost.Leak
