import Common.OracleGames.Proof.Chains
import Quantum.Proof.RangeGameHost
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # From the game's bound on trees to the rule SmallRange -/
noncomputable section
namespace Quantum.Range
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q α : Type} {R : Q → Type} {S : Regs}

theorem caps_ok {o : Q → Bool} {ok ok' : Prog Q R S.V → Prop} (h : ∀ f, ok f → ok' f) {t : Tree S Q R α} {q d n : ℕ}
    (ht : t.Caps o ok q d n) : t.Caps o ok' q d n := by
  induction t generalizing q d n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨fun x => h _ (ht.1 x), ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
/-- The indicator of the output true. -/
def yes {σ : Type} (y : Bool × σ) : ℝ≥0∞ := if y.1 = true then 1 else 0
theorem yes_le {σ : Type} (y : Bool × σ) : yes y ≤ 1 := by unfold yes; split <;> simp
variable {X P Y : Type} {Z : P → Type} [Fintype Y] [Nonempty Y] [∀ s, Fintype (Z s)] [∀ s, Nonempty (Z s)] (s : X → P)
/-- The laws of the cells in world true. -/
abbrev cellLaw : (c : X ⊕ P × Y) → PMF (SmallRange.Cell X Y Z c) := fun | .inl _ => unif Y | .inr c => unif (Z c.1)
/-- The answers in world false. -/
abbrev plainCall (c : Probe X) : Prog X (fun x => Y × Z (s x)) (Y × Z (s c.point)) := call c.point
/-- The answers in world true. -/
abbrev factoredCall (c : Probe X) : Prog (X ⊕ P × Y) (SmallRange.Cell X Y Z) (Y × Z (s c.point)) := SmallRange.factored s c.point
theorem chance_false (D : SmallRange.Player s Y Z) : SmallRange.chance s false D =
    (mean (lazyHost (fun _ => unif _) (plainCall s)) D (fun _ => none) yes).toReal := by
  have := mean_lazyHost (fun x => unif (Y × Z (s x))) (plainCall s) D (fun _ => none) fun a => if a = true then 1 else 0
  rw [tsum_bit, ← serve_through] at this
  exact congrArg ENNReal.toReal this.symm
theorem chance_true (D : SmallRange.Player s Y Z) : SmallRange.chance s true D =
    (mean (lazyHost cellLaw (factoredCall s)) D (fun _ => none) yes).toReal := by
  have := mean_lazyHost (cellLaw (X := X) (Y := Y) (Z := Z)) (factoredCall s) D (fun _ => none) fun a => if a = true then 1 else 0
  rw [tsum_bit, ← serve_through] at this
  exact congrArg ENNReal.toReal this.symm
/-- A bound at each point of a probability space holds for the means. -/
theorem mean_step {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {a b : Ω → ℝ≥0∞} {e : ℝ}
    (he : 0 ≤ e) (ha : ∀ g, a g ≤ 1) (hb : ∀ g, b g ≤ 1) (h : ∀ g, (a g).toReal ≤ (b g).toReal + e) :
    (∫⁻ g, a g ∂μ).toReal ≤ (∫⁻ g, b g ∂μ).toReal + e := by
  have fin : ∫⁻ g, b g ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono hb).trans (by simp))
  have key : ∫⁻ g, a g ∂μ ≤ ∫⁻ g, b g ∂μ + .ofReal e := by
    calc ∫⁻ g, a g ∂μ ≤ ∫⁻ g, (b g + .ofReal e) ∂μ := lintegral_mono fun g => by
          have a1 : a g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha g)
          have b1 : b g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hb g)
          rw [← ENNReal.ofReal_toReal a1, ← ENNReal.ofReal_toReal b1, ← ENNReal.ofReal_add ENNReal.toReal_nonneg he]
          exact ENNReal.ofReal_le_ofReal (h g)
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, ENNReal.ofReal_ne_top⟩) key).trans_eq ?_
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he]
theorem factorRule_of (hB : Bridge) (hC : BridgeCounts) (hG : Game) : SmallRangeRule := by
  intro Q R A o j q d h hA k n M hM X P Y Z _ _ _ _ s W hY fit
  obtain ⟨Ω, _, μ, _, T, hT, hm⟩ := hB Q (Probe X) Bool R _ A W o (· matches .ask _) (Law.Plain o · j) k q d h fit.1 hA
    fun f hf => ⟨j, hf⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have he : (0 : ℝ) ≤ Real.pi ^ 2 * (2 * j * k * q + (n + k * h)) ^ 3 / (3 * M) := by positivity
  have gap (g : Ω) : SmallRange.gap s ((T g).shadow A.start) ≤ Real.pi ^ 2 * (2 * j * k * q + (n + k * h)) ^ 3 / (3 * M) := by
    have c := hC.2 _ _ _ _ (T g) (fun _ => true) _ q d (n + k * h)
      (caps_ok (ok' := (Law.Plain (· matches .ask _) · (j * k))) (by
        rintro _ ⟨f, t, v, hf, rfl⟩; exact hC.1 _ _ _ _ _ W o _ j k f t v fit.1 hf) (hT g).1) ((hT g).2.2 _ n fit)
    refine (hG X P Y Z s _ (T g) _ (j * k) q d (n + k * h) A.start c hA.1).trans ?_
    push_cast
    rw [← mul_assoc (2 : ℝ)]
    gcongr
  have both (g : Ω) := abs_le.1 (gap g)
  simp only [chance_true, chance_false] at both
  rw [chance_true, chance_false, (hm _ _ _ _).2, (hm _ _ _ _).2]
  refine ⟨chains.1 _ _ _ (mean_step μ he ?_ ?_ fun g => ?_), chains.1 _ _ _ (mean_step μ he ?_ ?_ fun g => ?_)⟩
  any_goals exact fun g => mean_le_one _ _ _ _ yes_le
  · linarith [(both g).2]
  · linarith [(both g).1]
end Quantum.Range
