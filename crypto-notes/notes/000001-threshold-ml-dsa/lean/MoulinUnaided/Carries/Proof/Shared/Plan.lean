import MoulinUnaided.Carries.Proof.Model.Rules
import MoulinUnaided.Carries.Statement.EngineShared
import MoulinUnaided.Proof.Shared.Plan
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {α σ ι : Type} (ν : Naming G)

theorem answer_lateC (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) {x : Move F} {w : World G} (h : ¬ Peeks w x) :
    answerC ρ S μ x w = Moulin.Engine.answerC ρ (strOf S x) μ x w := by
  cases x <;> first | rfl | exact if_neg h
theorem answer_earlyC (ρ : Rules G) (S : Moulin.Engine.Task G → Crs G) (μ : Mode F) {e : Echo} {d : Digest G} {w : World G} (h : Early w e d) :
    answerC ρ S μ (.coin e d) w = pure (some (w.coin e d, 0), w) := if_pos h
variable (H : Bytes → Out) (ρ : Rules G) (𝒜 : Adv F ν α) (U : Upper F) (event : α → U.σ → Prop)
def runsC (s : Crs ν.N) (μ : Mode F) (𝒜 : Adv F ν α) (i : F.I) : Mid F (α × World G) :=
  (𝒜 i s).serve (answerC ρ (ν.str s) μ) ⟨[], [], [], []⟩
def chanceC : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play (runsC ν ρ s (realC ρ) 𝒜)
  pure (decide (event f w))
def simC (i : F.I) : Mid F α := do
  let s ← crs; let π ← trapdoors ν; let s := s.withTrapdoor π
  Prod.fst <$> runsC ν ρ s (hybridC ρ (ν.str s) (ν.keys π) ρ.nb) 𝒜 i
def toPlantC (n : ℕ) (A : Fin 6 → Fin 6 → O) (b : Fin 6 → O) : M Bool := do
  let s ← crs
  let ((f, _), w) ← U.play fun i => do
    let s := { s with Ae := fun e i => A i e }.withTrapdoor (← trapdoors ν) n
    let s := { s with W := fun c g => if c ∈ ν.N.C ∧ 32 * c.val + g.val = n then b else s.W c g }
    runsC ν ρ s (realC ρ) 𝒜 i
  pure (decide (event f w))
def solveC (i : ℕ) (back : Bool) (s : Crs ν.N) (own : Code G) : M Bool := do
  let ((f, v), w) ← U.play fun k => do
    let π ← trapdoors ν; let s := s.withTrapdoor π
    runsC ν ρ s (hybridC ρ (ν.str s) (ν.keys π) i own back) 𝒜 k
  pure (decide (event f w ∧ i ∈ v.passed))
def solverC (i : ℕ) (back : Bool) (pre : ι → M (Crs ν.N × Code G)) (x : ι) : M Bool :=
  pre x >>= fun y => solveC ν ρ 𝒜 U event i back y.1 y.2
def plantTermC : ℝ := ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlantC ν ρ 𝒜 U event n) + 128 * #ν.cover / 2 ^ 294
def hideC : ℝ := ∑ i ∈ range ρ.nb, ∑ back, (lwe H 1 Q 1 3 (fun A b => solverC ν ρ 𝒜 U event i back (forCkC ν) (A, b)) +
  ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => solverC ν ρ 𝒜 U event i back (forRkC ν n) (A, b)) +
  lwe H 1 Q 1 1 (fun A b => solverC ν ρ 𝒜 U event i back (forUkC ν) (A, b)) +
  lwe H 1 Q 1 177 (fun A b => solverC ν ρ 𝒜 U event i back (forSkC ν) (A, b))) + ρ.nb * 2 ^ (-135 : ℝ)
def boundC (x : ℝ) : ℝ := plantTermC ν H ρ 𝒜 U event + soundnessError ρ.nb + factor ρ.nb * (hideC ν H ρ 𝒜 U event + x)
def boxedAtC : ℝ := PrM H do
  let (i, w) ← U.init
  let (f, w) ← (simC ν ρ 𝒜 i).serve (shut U) w
  pure (decide (event f w))

def plantedC (μ : Crs ν.N → Trapdoor ν.N → Mode F) : ℝ := PrM H do
  let s ← crs
  let ((f, _), w) ← U.play fun k => do let π ← trapdoors ν; let s := s.withTrapdoor π; runsC ν ρ s (μ s π) 𝒜 k
  pure (decide (event f w))
def gameAtC (i : ℕ) (own : Option (Code G)) (back : Bool) : ℝ :=
  plantedC ν H ρ 𝒜 U event fun s π => hybridC ρ (ν.str s) (ν.keys π) i own back
def wonC (i : ℕ) (back : Bool) (own : Code G) : ℝ := PrM H do solveC ν ρ 𝒜 U event i back (← crs) own
def IsolatesC : Prop := Always fun G _ _ ν H ρ 𝒜 U event => ∀ i back (s : Crs ν.N), s.Rings →
  ∃ (σ : Type) (pre : PMF (Option (Scene G × Party G × σ))) (h : Network G σ) (g : Kept G → σ → ℝ≥0∞), (∀ a u, g a u ≤ 1) ∧
    (∀ y, some y ∈ pre.support → y.1.Ok y.2.1 ∧ ∃ π, y.1.s = ν.str (s.withTrapdoor π) y.1.t) ∧
    ∀ own, distM H (solveC ν ρ 𝒜 U event i back s own) true =
      mean pre (·.elim 0 fun y => worth true h (y.1.run y.2.1 own) y.2.2 g)
def PlantsC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => chanceC ν H ρ 𝒜 U event ≤
  ∑ n ∈ range (32 * ν.N.n), lwe H 16 Q0 6 6 (toPlantC ν ρ 𝒜 U event n) + plantedC ν H ρ 𝒜 U event fun _ _ => realC ρ
def StopsC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => plantedC ν H ρ 𝒜 U event (fun _ _ => realC ρ) ≤
  gameAtC ν H ρ 𝒜 U event 0 none false + soundnessError ρ.nb + 128 * #ν.cover / 2 ^ 295
def DrawsC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i, gameAtC ν H ρ 𝒜 U event i none false ≤
  Real.exp (2 ^ (-75.791 : ℝ)) * gameAtC ν H ρ 𝒜 U event i (some fun D => D.partyC) false
def SplitsC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i,
  gameAtC ν H ρ 𝒜 U event i (some fun D => D.partyC) false - wonC ν H ρ 𝒜 U event i false (fun D => D.partyC) ≤
    gameAtC ν H ρ 𝒜 U event (i + 1) none false - wonC ν H ρ 𝒜 U event i true (fun D => D.partyC) ∧
  wonC ν H ρ 𝒜 U event i true (fun D => D.partyC) ≤ gameAtC ν H ρ 𝒜 U event (i + 1) none false
def HopsC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i back, let w := wonC ν H ρ 𝒜 U event i back
  let by' {ι : Type} (pre : ι → M (Crs ν.N × Code _)) := solverC ν ρ 𝒜 U event i back pre
  |w (coveredRealC) - w (coveredFlatC)| ≤ lwe H 1 Q 1 3 (fun A b => by' (forCkC ν) (A, b)) ∧
  |w (stagedC 0) - w (stagedC 1)| ≤ ∑ n ∈ univ \ ν.N.C, lwe H 16 Q0 6 38 (fun A b => by' (forRkC ν n) (A, b)) ∧
  |w (stagedC 1) - w (stagedC 2)| ≤ lwe H 1 Q 1 1 (fun A b => by' (forUkC ν) (A, b)) ∧
  |w (stagedC 2) - w (stagedC 3)| ≤ lwe H 1 Q 1 177 (fun A b => by' (forSkC ν) (A, b))
def RedrawsC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event => ∀ i,
  wonC ν H ρ 𝒜 U event i false (stagedC 3) = wonC ν H ρ 𝒜 U event i true (stagedC 3)
def EndsC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event =>
  gameAtC ν H ρ 𝒜 U event ρ.nb none false = boxedAtC ν H ρ 𝒜 U event
def WholeC : Prop := Always fun _ _ _ ν H ρ 𝒜 U event =>
  chanceC ν H ρ 𝒜 U event ≤ boundC ν H ρ 𝒜 U event (boxedAtC ν H ρ 𝒜 U event)
end MoulinUnaided.Engine.Shared
