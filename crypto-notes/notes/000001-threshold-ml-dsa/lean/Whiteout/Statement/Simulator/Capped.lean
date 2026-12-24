import Whiteout.Proof.Base.Sharing
import Whiteout.Proof.General.Reductions
/-! # The simulator with a capped loop, and the two reductions -/

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof

/-- `n` steps as one kernel. -/
noncomputable def runK {X : Type} [MeasurableSpace X] (S : ℕ → Kernel X X) : ℕ → Kernel X X
  | 0 => Kernel.id
  | n + 1 => S n ∘ₖ runK S n

variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} {L : Led P}

lemma measurable_V0 : Measurable (L.V0) := by unfold Led.V0; fun_prop

/-- The first state and the scaled copy, from a key vector and a copy. -/
noncomputable def startK (P : Par τ) (L : Led P) : Kernel (τ.G × (τ.κ → ℝ)) (X4 τ × E τ.κ) :=
  (pmfK (startX P)).comap Prod.fst measurable_fst ×ₖ
    Kernel.deterministic (fun y : τ.G × (τ.κ → ℝ) => L.V0 y.2) (measurable_V0.comp measurable_snd)

end Whiteout.General
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Solve
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w)

/-- One query in the simulator with no cap. -/
noncomputable abbrev K : Kernel (X4 τ × Hid τ) (X4 τ × Hid τ) := (call 𝒜 L).sim (layout H)

/-- The state after an opening, from the coins and the summed honest commitment. -/
noncomputable def openY {P : Par τ} (L : Led P) (y : Y4 τ) (a : Aux τ) (om : τ.G) : Y4 τ :=
  match y.addr 𝒜 with
  | some (i, ct) => y.afterOpen P i ct (y.chal P L.fit ct a.1 a.2) a.2 om
  | none => y

end Whiteout.General.Solve
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]

/-- A loop that draws until a draw is accepted, at most a given number of times. -/
noncomputable def capLoop (T : Kernel H Y) (s : Set (H × Y)) (hs : MeasurableSet s) (F : H × Y → H)
    (hF : Measurable F) : ℕ → Kernel H H
  | 0 => Kernel.id
  | L + 1 => Kernel.piecewise hs (Kernel.deterministic F hF)
      ((capLoop T s hs F hF L).comap Prod.fst measurable_fst) ∘ₖ (Kernel.id ×ₖ T)

variable (T : Kernel H Y) [IsMarkovKernel T] (s : Set (H × Y)) (hs : MeasurableSet s) (F : H × Y → H)
  (hF : Measurable F)

instance capLoop_markov : ∀ L, IsMarkovKernel (capLoop T s hs F hF L)
  | 0 => by unfold capLoop; infer_instance
  | L + 1 => by
    have := capLoop_markov L
    unfold capLoop; infer_instance

end Whiteout.General.Cap
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ}

/-- A draw: its coins, the hint and the rounded response. -/
abbrev Try (τ : Ty) := Aux τ × (E τ.κ × τ.Z)

/-- One draw for an opening: a guessed candidate, 256 hash values, a hint split off the copy, and its rounding. -/
noncomputable def tryT (H : Hyp P L w) : Kernel (X4 τ × Hid τ) (Try τ) :=
  (((call 𝒜 L).sel (layout H)).trySim (layout H).P (layout H).hP).comap
    (fun p => ((p.1.1, fun _ => none), p.2.2)) (by fun_prop)

instance (H : Hyp P L w) : IsMarkovKernel (tryT 𝒜 H) := by unfold tryT; infer_instance

/-- The draw is accepted if steering picks the guessed candidate. -/
def accS (H : Hyp P L w) : Set ((X4 τ × Hid τ) × Try τ) :=
  {p | ((call 𝒜 L).sel (layout H)).wSim.w (((p.1.1.1, fun _ => none), p.1.2.2), p.2) ≠ 0}

lemma measurableSet_accS (H : Hyp P L w) : MeasurableSet (accS 𝒜 H) :=
  (((call 𝒜 L).sel (layout H)).wSim.meas.comp (f := fun p : (X4 τ × Hid τ) × Try τ =>
    (((p.1.1.1, fun _ => none), p.1.2.2), p.2)) (by fun_prop)) (measurableSet_singleton 0).compl

variable (L) in
/-- The record of the hint that a draw makes. -/
noncomputable def recT (y : Y4 τ) (a : Aux τ) : Rec τ :=
  (y.chal P L.fit (y.slot P 𝒜) a.1 a.2, y.b.view.1.1, y.slot P 𝒜)

variable (L) in
/-- The opening made from an accepted draw. The hint is stored and taken out of the copy. -/
noncomputable def openG (p : (X4 τ × Hid τ) × Try τ) : X4 τ × Hid τ :=
  ((Solve.openY 𝒜 L p.1.1.1 p.2.1 (P.Abar p.2.2.2 - P.cGO (recT 𝒜 L p.1.1.1 p.2.1)), p.1.1.2),
    (Function.update p.1.2.1 (p.1.1.1.slot P 𝒜) p.2.2,
      p.1.2.2 - aMap ((P.CzO (recT 𝒜 L p.1.1.1 p.2.1).1).map (Int.cast : ℤ → ℝ))
        (L.Γ (p.1.1.1.slot P 𝒜)) p.2.2.1))

lemma measurable_openG : Measurable (openG 𝒜 L) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact (measurable_of_countable fun p : Y4 τ × Aux τ × τ.Z × Tab τ =>
      ((Solve.openY 𝒜 L p.1 p.2.1 (P.Abar p.2.2.1 - P.cGO (recT 𝒜 L p.1 p.2.1)), p.2.2.2) : X4 τ)).comp
      (f := fun p : (X4 τ × Hid τ) × Try τ => (p.1.1.1, p.2.1, p.2.2.2, p.1.1.2)) (by fun_prop)
  · exact measurable_update_at (j := fun p : (X4 τ × Hid τ) × Try τ => p.1.1.1.slot P 𝒜)
      (by fun_prop) ((measurable_of_countable fun y : Y4 τ => y.slot P 𝒜).comp (by fun_prop))
      (by fun_prop)
  · refine Measurable.sub (by fun_prop) (measurable_aMap ?_ ?_ (by fun_prop))
    · intro i j
      exact (measurable_of_countable fun a : Y4 τ × Aux τ =>
        ((P.CzO (recT 𝒜 L a.1 a.2).1).map (Int.cast : ℤ → ℝ)) i j).comp
        (f := fun p : (X4 τ × Hid τ) × Try τ => (p.1.1.1, p.2.1)) (by fun_prop)
    · intro i j
      exact (measurable_of_countable fun y : Y4 τ => L.Γ (y.slot P 𝒜) i j).comp
        (f := fun p : (X4 τ × Hid τ) × Try τ => p.1.1.1) (by fun_prop)

/-- At most `Lc` draws. After as many rejections the state stays as it was. -/
noncomputable def capOpen (H : Hyp P L w) (Lc : ℕ) : Kernel (X4 τ × Hid τ) (X4 τ × Hid τ) :=
  capLoop (tryT 𝒜 H) (accS 𝒜 H) (measurableSet_accS 𝒜 H) (openG 𝒜 L) (measurable_openG 𝒜) Lc

lemma measurableSet_op1 : MeasurableSet {p : X4 τ × Hid τ | p.1.1.op P 𝒜 = 1} :=
  measurable_fst (measurable_fst (Set.to_countable {y : Y4 τ | y.op P 𝒜 = 1}).measurableSet)

/-- One query in the simulator. -/
noncomputable def Kc (H : Hyp P L w) (Lc : ℕ) : Kernel (X4 τ × Hid τ) (X4 τ × Hid τ) :=
  Kernel.piecewise (measurableSet_op1 (P := P) 𝒜) (capOpen 𝒜 H Lc) (Solve.K 𝒜 H)

instance (H : Hyp P L w) (Lc : ℕ) : IsMarkovKernel (Kc 𝒜 H Lc) := by unfold Kc capOpen; infer_instance

/-- `n` queries from a state and a copy, with no hint stored. -/
noncomputable def capK (H : Hyp P L w) (Lc n : ℕ) : Kernel (X4 τ × E τ.κ) (X4 τ) :=
  ((runK (fun _ => Kc 𝒜 H Lc) n).comap
    (fun p : X4 τ × E τ.κ => (p.1, (fun _ => (layout H).dflt, p.2))) (by fun_prop)).map Prod.fst

/-- The simulator, run on a key vector and one noisy copy of the secret. -/
noncomputable def capOut (H : Hyp P L w) (Lc n : ℕ) : Kernel (τ.G × (τ.κ → ℝ)) (X4 τ) :=
  capK 𝒜 H Lc n ∘ₖ startK P L

/-- The distinguisher for one matrix, as its probability of accepting. -/
noncomputable def B1c (H : Hyp P L w) (Lc n : ℕ) (x : (τ.κ → ℝ) × τ.G) : ℝ≥0∞ :=
  ((Rounded.mapK P.Abar L.sg w.a w.sm x).bind (capOut 𝒜 H Lc n)) (WinX P 𝒜)

/-- The solver for one matrix. -/
noncomputable def B2c (H : Hyp P L w) (sol : τ.G → τ.Sig → τ.Z) (Lc : ℕ) : Solver τ (Y4 τ × Hid τ) where
  init := (B2 𝒜 H sol).init
  prob := (B2 𝒜 H sol).prob
  ask := (B2 𝒜 H sol).ask
  hask := (B2 𝒜 H sol).hask
  upd g := Kernel.piecewise (s := {p : Y4 τ × Hid τ | p.1.op P 𝒜 = 0})
    (measurable_fst (Set.to_countable {y : Y4 τ | y.op P 𝒜 = 0}).measurableSet)
    (pmfK (fun y : Y4 τ => y.plain P 𝒜 g) ∥ₖ Kernel.id)
    (((Kc 𝒜 H Lc).comap (fun p : Y4 τ × Hid τ => ((p.1, fun _ => none), p.2)) (by fun_prop)).map
      fun q => (q.1.1, q.2))
  markov g := by
    have : IsMarkovKernel (((Kc 𝒜 H Lc).comap
        (fun p : Y4 τ × Hid τ => (((p.1, fun _ => none) : X4 τ), p.2)) (by fun_prop)).map
        fun q => (q.1.1, q.2)) := Kernel.IsMarkovKernel.map _ (by fun_prop)
    infer_instance
  out := (B2 𝒜 H sol).out
  hout := (B2 𝒜 H sol).hout

end Whiteout.General.Cap
end
