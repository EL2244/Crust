import Common.Threshold.Proof.Average
import Common.Threshold.Statement.Votes
/-! # Bounds at each fixed function, carried to random oracles from any table -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Function Common MeasureTheory
open scoped ENNReal

variable {Z : Type} {V : Z → Type}

/-- A bound on one game by a sum of games and a constant, at each fixed function, holds under random oracles from each
table. -/
theorem lazy_le_sum [∀ z, Countable (V z)] {ι : Type} (ν : (z : Z) → PMF (V z)) (s : Finset ι) (p : Prog Z V Prop)
    (q : ι → Prog Z V Prop) (c : ℝ≥0∞) (T : (z : Z) → Option (V z))
    (h : ∀ g, fixed g p True ≤ ∑ i ∈ s, fixed g (q i) True + c) :
    lazy ν p T True ≤ ∑ i ∈ s, lazy ν (q i) T True + c := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have meas (q : Prog Z V Prop) : Measurable fun g => fixed (fill T g) q True :=
    (measurable_fixed q True).comp (measurable_fill T _ fun z _ => measurable_pi_apply z)
  simp only [lazy_eq_lintegral]
  rw [← lintegral_finsetSum s fun i _ => meas (q i)]
  refine (lintegral_mono fun g => h (fill T g)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
theorem lazy_le_const [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (c : ℝ≥0∞)
    (T : (z : Z) → Option (V z)) (h : ∀ g, fixed g p True ≤ c) : lazy ν p T True ≤ c := by
  simpa using lazy_le_sum ν (∅ : Finset Unit) p (fun _ => p) c T fun g => by simpa using h g
theorem lazy_le_lazy [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p q : Prog Z V Prop)
    (T : (z : Z) → Option (V z)) (h : ∀ g, fixed g p True ≤ fixed g q True) : lazy ν p T True ≤ lazy ν q T True := by
  simpa using lazy_le_sum ν ({()} : Finset Unit) p (fun _ => q) 0 T fun g => by simpa using h g

/-- A bound by a sum of games at each fixed function holds in both kinds of environment. -/
theorem fixedAndRandom_le_sum {ι : Type} (s : Finset ι) (p : Prog Z V Prop) (q : ι → Prog Z V Prop)
    (h : ∀ g, (Env.fixed g).Pr p ≤ ∑ i ∈ s, (Env.fixed g).Pr (q i)) :
    FixedAndRandom fun E : Env Z V => E.Pr p ≤ ∑ i ∈ s, E.Pr (q i) :=
  ⟨h, fun _ ν => random_le_sum ν s p q h⟩
/-- If `p` fails at most `n` times as often as `q` at each fixed function, the same holds in both kinds of environment. -/
theorem fixedAndRandom_fails (n : ℕ) (p q : Prog Z V Prop)
    (h : ∀ g, 1 - (Env.fixed g).Pr p ≤ n * (1 - (Env.fixed g).Pr q)) :
    FixedAndRandom fun E : Env Z V => 1 - E.Pr p ≤ n * (1 - E.Pr q) := by
  refine ⟨h, fun _ ν => ?_⟩
  have := random_le_sum ν (Finset.range n) (Not <$> p) (fun _ => Not <$> q) fun g => by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Env.pr_not, Env.pr_not]; exact h g
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Env.pr_not, Env.pr_not] at this
theorem FixedAndRandom.imp {P P' : Env Z V → Prop} (h : FixedAndRandom P) (i : ∀ E, P E → P' E) : FixedAndRandom P' :=
  ⟨fun g => i _ (h.1 g), fun c ν => i _ (h.2 c ν)⟩
theorem FixedAndRandom.and {P P' : Env Z V → Prop} (h : FixedAndRandom P) (h' : FixedAndRandom P') :
    FixedAndRandom fun E => P E ∧ P' E := ⟨fun g => ⟨h.1 g, h'.1 g⟩, fun c ν => ⟨h.2 c ν, h'.2 c ν⟩⟩
end Common.Threshold.Witness
