import Quantum.Proof.HideRulesBase
import Common.OracleGames.Proof.Law
import Common.OracleGames.Proof.AlikeLaw
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Chances of games as means under hosts, and their integrals

A game that serves a player by a host on lazily drawn tables has the mean of the player under one host of lawWith, whose
state holds the table. So an equation of means, such as Bridge gives, is an equation of the games' chances. -/
noncomputable section
namespace Quantum.Hiding
open Classical Common MeasureTheory
open scoped ENNReal
variable {Q Z α β σ Ω : Type} {R : Q → Type} {V : Z → Type} [MeasurableSpace Ω]

/-- The host of lawWith that serves h on lazily drawn tables, kept in its state. -/
def hostOf (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (st : σ × Tab V) :
    PMF (R x × (σ × Tab V)) := (lazyT ν (h x st.1) st.2).map fun r => (r.1.1, (r.1.2, r.2))

theorem lazyT_serve (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (D : Prog Q R α) (s : σ) (T : Tab V) :
    lazyT ν (D.serve h s) T = (lawWith (hostOf ν h) D (s, T)).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction D generalizing s T with
  | ret a => simp [Prog.serve, lazyT_ret, lawWith, PMF.pure_map]
  | draw p k ih => simp only [Prog.serve, lazyT_draw, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    show lazyT ν ((h x s) >>= fun r => (k r.1).serve h r.2) T = _
    rw [lazyT_bind]
    simp only [lawWith, hostOf, PMF.bind_map, PMF.map_bind, Function.comp_def, ih]

theorem lawWith_map (host : (x : Q) → σ → PMF (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) :
    lawWith host (f <$> p) s = (lawWith host p s).map fun r => (f r.1, r.2) := by
  induction p generalizing s with
  | ret a => simp [lawWith, PMF.pure_map]; rfl
  | draw p k ih => simp only [lawWith, PMF.map_bind, ← ih]; rfl
  | ask x k ih => simp only [lawWith, PMF.map_bind, ← ih]; rfl

theorem mean_map (host : (x : Q) → σ → PMF (R x × σ)) (f : α → β) (p : Prog Q R α) (s : σ) (φ : β × σ → ℝ≥0∞) :
    mean host (f <$> p) s φ = mean host p s fun r => φ (f r.1, r.2) := by
  unfold mean; rw [lawWith_map, tsum_map_mul]

/-- The chance of a game that serves D by h is a mean of D. -/
theorem lazy_serve_mean (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (D : Prog Q R α) (s : σ)
    (T : Tab V) (F : α × σ → Prog Z V Bool) :
    lazy ν ((D.serve h s) >>= F) T true = mean (hostOf ν h) D (s, T) fun r => lazy ν (F (r.1, r.2.1)) r.2.2 true := by
  rw [lazy_bind, PMF.bind_apply, lazyT_serve]
  unfold mean
  rw [tsum_map_mul]

/-- D has the mean of D' g over g, under every host. -/
def MeanEq (μΩ : Measure Ω) (D : Prog Q R α) (D' : Ω → Prog Q R α) : Prop :=
  ∀ (σ : Type) (host : (x : Q) → σ → PMF (R x × σ)) s φ,
    (Measurable fun g => mean host (D' g) s φ) ∧ mean host D s φ = ∫⁻ g, mean host (D' g) s φ ∂μΩ

theorem MeanEq.map {μΩ : Measure Ω} {D : Prog Q R α} {D' : Ω → Prog Q R α} (hD : MeanEq μΩ D D') (f : α → β) :
    MeanEq μΩ (f <$> D) fun g => f <$> D' g := by
  intro σ host s φ
  obtain ⟨h1, h2⟩ := hD σ host s fun r => φ (f r.1, r.2)
  refine ⟨?_, ?_⟩
  · simpa only [mean_map] using h1
  · rw [mean_map, h2]
    exact lintegral_congr fun g => (mean_map host f (D' g) s φ).symm

/-- A game that starts with start, serves D by h and ends with F has the integral of its chances on D' g. -/
theorem lazy_family {μΩ : Measure Ω} {D : Prog Q R α} {D' : Ω → Prog Q R α} (hD : MeanEq μΩ D D')
    (ν : (z : Z) → PMF (V z)) (start : Prog Z V β) (h : (x : Q) → σ → Prog Z V (R x × σ)) (i : β → σ)
    (F : β → α × σ → Prog Z V Bool) :
    lazy ν (start >>= fun u => D.serve h (i u) >>= F u) (fun _ => none) true =
      ∫⁻ g, lazy ν (start >>= fun u => (D' g).serve h (i u) >>= F u) (fun _ => none) true ∂μΩ := by
  have e2 (D₀ : Prog Q R α) : lazy ν (start >>= fun u => D₀.serve h (i u) >>= F u) (fun _ => none) true =
      ∑' r, lazyT ν start (fun _ => none) r * mean (hostOf ν h) D₀ (i r.1, r.2)
        (fun r' => lazy ν (F r.1 (r'.1, r'.2.1)) r'.2.2 true) := by
    rw [lazy_bind, PMF.bind_apply]
    exact tsum_congr fun r => by rw [lazy_serve_mean]
  rw [e2, lintegral_congr fun g => e2 (D' g), tsum_support]
  simp only [tsum_support (lazyT ν start fun _ => none)]
  have := (lazyT ν start fun _ => none).support_countable.to_subtype
  rw [lintegral_tsum fun r => (((hD _ _ _ _).1).const_mul _).aemeasurable]
  refine tsum_congr fun r => ?_
  rw [(hD _ _ _ _).2, lintegral_const_mul _ (hD _ _ _ _).1]

/-- Linear passes to integrals of chances. -/
theorem linear_integral {μΩ : Measure Ω} [IsProbabilityMeasure μΩ] (F F' : Ω → ℝ≥0∞) (hF : ∀ g, F g ≤ 1) (hF' : ∀ g, F' g ≤ 1)
    {x2 e : ℝ} (hx : 0 ≤ x2) (he : 0 ≤ e) (h : ∀ g, Linear (F g).toReal (F' g).toReal x2 e) :
    Linear (∫⁻ g, F g ∂μΩ).toReal (∫⁻ g, F' g ∂μΩ).toReal x2 e := fun lam hl => by
  have hl1 : (0 : ℝ) ≤ 1 + lam := by linarith
  have hl2 : (0 : ℝ) ≤ (1 + lam) * e + (1 + 1 / lam) * x2 := by positivity
  have ne (g : Ω) : F' g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hF' g)
  have pt (g : Ω) : F g ≤ ENNReal.ofReal (1 + lam) * F' g + ENNReal.ofReal ((1 + lam) * e + (1 + 1 / lam) * x2) := by
    have := h g lam hl
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hF g)), ← ENNReal.ofReal_toReal (ne g),
      ← ENNReal.ofReal_mul hl1, ← ENNReal.ofReal_add (by positivity) hl2]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have I' : ∫⁻ g, F' g ∂μΩ ≤ 1 := (lintegral_mono hF').trans (by simp)
  have I'ne : ∫⁻ g, F' g ∂μΩ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top I'
  set c := (1 + lam) * e + (1 + 1 / lam) * x2 with hc
  have key : ∫⁻ g, F g ∂μΩ ≤ ENNReal.ofReal (1 + lam) * ∫⁻ g, F' g ∂μΩ + ENNReal.ofReal c := by
    calc ∫⁻ g, F g ∂μΩ ≤ ∫⁻ g, (ENNReal.ofReal (1 + lam) * F' g + ENNReal.ofReal c) ∂μΩ := lintegral_mono pt
    _ = ENNReal.ofReal (1 + lam) * ∫⁻ g, F' g ∂μΩ + ENNReal.ofReal c := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
        measure_univ, mul_one]
  have fin : ENNReal.ofReal (1 + lam) * ∫⁻ g, F' g ∂μΩ + ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top I'ne, ENNReal.ofReal_ne_top⟩
  have := ENNReal.toReal_mono fin key
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top I'ne) ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hl1, ENNReal.toReal_ofReal hl2] at this
  linarith
end Quantum.Hiding
