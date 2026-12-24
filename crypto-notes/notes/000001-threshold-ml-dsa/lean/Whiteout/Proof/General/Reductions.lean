import Whiteout.Proof.General.Games
import Whiteout.Statement.Simulator.Calls
import Whiteout.Hints.OneHint
import Whiteout.Hints.Simulation
/-! # The last game as a caller of the real machine, and the reductions with no cap -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof
variable {τ : Ty}
instance : MeasurableSingletonClass τ.Pt := ⟨fun _ => trivial⟩

variable (P : Par τ) (𝒜 : Adv τ) (L : Led P) (w : Wid τ)
variable {P L w}
variable (L) [Nonempty τ.Salt]
variable {L}

omit [Nonempty τ.Salt] in
lemma Hyp.wgt_pos (H : Hyp P L w) {ct : τ.Ct} (h : P.okCt ct) : 1 ≤ P.he ct ∧ 0 < L.wgt ct := by
  have h1 : 1 ≤ P.he ct := by
    have := P.allowed_ge _ _ h; have := P.f_le; unfold Par.he; omega
  refine ⟨h1, ?_⟩
  have := H.sound.dil_pos ct.kc
  have : (0 : ℝ) < P.he ct := by exact_mod_cast h1
  unfold Led.wgt; positivity

noncomputable def items (H : Hyp P L w) : RingItems (layout H) w.α P.Abar where
  sg r := w.sR P r.2.2
  hsg := measurable_of_countable _
  ct := P.cGO
  sg_pos r i := by
    unfold Wid.sR
    split_ifs with h
    · have h1 : (0 : ℝ) < P.he r.2.2 := by exact_mod_cast (H.wgt_pos h).1
      have := H.sb_pos r.2.2.kc i; positivity
    · linarith [H.α_ge]
  Γ_pos r := by
    change (L.Γ r.2.2).PosDef
    rw [Led.Γ, posDef_diagonal_iff]
    intro i
    split_ifs with h
    · have := H.sound.s0_pos i; have := (H.wgt_pos h).2; positivity
    · exact one_pos
  room r := by
    change ((diagonal fun i => w.sR P r.2.2 i ^ 2) - L.Γ r.2.2 -
      w.α ^ 2 • (1 : Matrix τ.κ τ.κ ℝ)).PosSemidef
    rw [Led.Γ, ← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one, Wid.sR]
    split_ifs with h
    · have := H.room _ h i
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
    · nlinarith [H.α_ge]
  K_eq _ _ := rfl
  π_eq _ _ := rfl

noncomputable def hintData (H : Hyp P L w) : HintData (call 𝒜 L) w.α where
  o _ := 0
  sg _ _ := 1
  ho := measurable_const
  hsg := measurable_const
  out := (pmfK (plainX P 𝒜)).comap Prod.fst measurable_fst
  markov := inferInstance
  sg_pos _ _ := one_pos
  Γ_pos _ := PosDef.one
  room _ := by
    convert (PosSemidef.zero : (0 : Matrix (Fin 0) (Fin 0) ℝ).PosSemidef) using 1
    exact Subsingleton.elim _ _
  K_eq x u := by
    have := isMarkovKernel_RR (ι := Fin 0) (α := w.α) (by linarith [H.α_ge])
    simp only [call, Kernel.comap_apply]
    rw [Measure.bind_const]; simp

noncomputable def real5 (H : Hyp P L w) (s : τ.Z) (n : ℕ) : Measure (X4 τ) :=
  viewReal (layout H) (fun _ => call 𝒜 L) (items H) (fun _ => hintData 𝒜 H) (intE s)
    (startX P (P.Abar s)).toMeasure n

/-- The simulator, run on a key vector and one noisy copy of the secret. It has no other input. -/
noncomputable def simOut (H : Hyp P L w) (n : ℕ) (th : τ.G × (τ.κ → ℝ)) : Measure (X4 τ) :=
  viewSim (layout H) (fun _ => call 𝒜 L) (startX P th.1).toMeasure (Measure.dirac (L.V0 th.2)) n

noncomputable def win6 (H : Hyp P L w) (n : ℕ) : ℝ≥0∞ :=
  (((Rounded.realLaw w.pi L.sg).map (Prod.map P.Abar id)).bind (simOut 𝒜 H n)) (WinX P 𝒜)

/-- The distinguisher for one matrix with no cap on the draws, as its probability of accepting. -/
noncomputable def B1 (H : Hyp P L w) (n : ℕ) (x : (τ.κ → ℝ) × τ.G) : ℝ≥0∞ :=
  ((Rounded.mapK P.Abar L.sg w.a w.sm x).bind (simOut 𝒜 H n)) (WinX P 𝒜)

noncomputable def Solver.run {Y : Type} [MeasurableSpace Y] (S : Solver τ Y) (t : τ.G) :
    ℕ → Measure (Y × Tab τ)
  | 0 => (S.init t).map fun y => (y, fun _ => none)
  | n + 1 => (S.run t n).bind fun p => (fill p.2 (S.ask p.1)).toMeasure.bind fun tab =>
      (S.upd (restrict (S.ask p.1) tab) p.1).map fun y => (y, tab)

def Rel (P : Par τ) (emb : τ.W1 → τ.G) (ζ : ℤ) (t : τ.G) (w1 : τ.W1) (c : τ.Ch) (x : τ.Z) : Prop :=
  P.Abar x - P.cG c t = emb w1 ∧ ∀ i, |x i| ≤ ζ

noncomputable def solveProb (P : Par τ) (emb : τ.W1 → τ.G) (ζ : ℤ) {Y : Type} [MeasurableSpace Y]
    (S : Solver τ Y) (n : ℕ) : ℝ≥0∞ :=
  ∑ t, unif τ.G t * S.run t n
    {p | ∃ ct, p.2 (S.out p.1).1 = some ct ∧ Rel P emb ζ t (S.out p.1).1.2 (P.SIB ct) (S.out p.1).2}

def Extract (P : Par τ) (emb : τ.W1 → τ.G) (ζ : ℤ) (sol : τ.G → τ.Sig → τ.Z) : Prop :=
  ∀ t sig, P.normOK t sig → Rel P emb ζ t (P.w1Of t sig) (P.SIB (P.ctOf sig)) (sol t sig)
def Smoothing (P : Par τ) (w : Wid τ) : Prop := SmoothAt P.Abar w.sL w.ε

noncomputable def R6 (w : Wid τ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
  (n * (2 * r0 w.α (Fintype.card τ.κ) + lam1 w.α w.ε (Fintype.card τ.κ))))
noncomputable def R7 (w : Wid τ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (r0 w.α (Fintype.card τ.κ)))

def Step45 (H : Hyp P L w) : Prop :=
  ∀ s n, real5 𝒜 H s n = ((run4 P 𝒜 L.fit s n).map Prod.fst).toMeasure

def StepReq (H : Hyp P L w) : Prop := ∀ s n p, p ∈ (run4 P 𝒜 L.fit s n).support →
  (call 𝒜 L).PlainReq (items H) w.sL L.W0 L.B0 9 L.β p.1
def Step46 (H : Hyp P L w) : Prop := Smoothing P w → ∀ n, win4 P 𝒜 L.fit n ≤ R6 w n * win6 𝒜 H n

def Step67 (H : Hyp P L w) : Prop :=
  ∀ n, win6 𝒜 H n ≤ R7 w * ∫⁻ x, B1 𝒜 H n x ∂(Rounded.inReal P.Abar w.a)

end Whiteout.General
