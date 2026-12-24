import Common.OracleGames.Statement.Probe
import Common.Prog
import Common.Oracle
/-! # Small facts on lazy and on means, for the bounds on Search, Collide and SmallRange -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem lazy_some {z : Z} {T : (z : Z) → Option (V z)} {v : V z} (h : T z = some v) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) T = lazy ν (k v) T := by simp [lazy, h]
theorem lazy_none {z : Z} {T : (z : Z) → Option (V z)} (h : T z = none) (k : V z → Prog Z V α) :
    lazy ν (.ask z k) T = (ν z).bind fun v => lazy ν (k v) (update T z (some v)) := by simp [lazy, h]
/-- The table T with the value v at z, as lazy writes it. -/
abbrev put (T : (z : Z) → Option (V z)) (z : Z) (v : V z) : (z : Z) → Option (V z) := update T z (some v)
theorem put_self (T : (z : Z) → Option (V z)) (z : Z) (v : V z) : put T z v z = some v := update_self ..
theorem put_ne {T : (z : Z) → Option (V z)} {z z' : Z} (h : z' ≠ z) (v : V z) : put T z v z' = T z' := update_of_ne h ..
theorem upd_self (T : (z : Z) → Option (V z)) (z : Z) (v : V z) : update T z (some v) z = some v := update_self ..
theorem upd_ne {T : (z : Z) → Option (V z)} {z z' : Z} (h : z' ≠ z) (v : V z) : update T z (some v) z' = T z' :=
  update_of_ne h ..
/-- A mean of values that A b + B bounds on the support. -/
theorem mean_le_add (p : PMF β) (F A : β → ℝ≥0∞) (B : ℝ≥0∞) (h : ∀ b ∈ p.support, F b ≤ A b + B) :
    ∑' b, p b * F b ≤ ∑' b, p b * A b + B := by
  calc ∑' b, p b * F b ≤ ∑' b, (p b * A b + p b * B) := ENNReal.tsum_le_tsum fun b => by
        by_cases hb : p b = 0
        · simp [hb]
        · rw [← mul_add]; exact mul_le_mul_right (h b hb) _
    _ = ∑' b, p b * A b + B := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem mean_le_of_support (p : PMF β) (F : β → ℝ≥0∞) (B : ℝ≥0∞) (h : ∀ b ∈ p.support, F b ≤ B) : ∑' b, p b * F b ≤ B := by
  simpa using mean_le_add p F (fun _ => 0) B (by simpa using h)
/-- The sum of t + i over i below n + 1 splits off its first term. -/
theorem steps_succ (t n : ℕ) (c : ℝ≥0∞) : ∑ i ∈ Finset.range (n + 1), ((t + i : ℕ) : ℝ≥0∞) * c =
    t * c + ∑ i ∈ Finset.range n, ((t + 1 + i : ℕ) : ℝ≥0∞) * c := by
  rw [Finset.sum_range_succ', add_comm]
  simp only [add_zero, add_assoc, add_comm 1]
theorem steps_le (t n : ℕ) (c : ℝ≥0∞) : ∑ i ∈ Finset.range n, ((t + i : ℕ) : ℝ≥0∞) * c ≤
    ∑ i ∈ Finset.range (n + 1), ((t + i : ℕ) : ℝ≥0∞) * c := by
  rw [Finset.sum_range_succ]; exact le_self_add
theorem steps_toReal (n : ℕ) (c : ℝ≥0∞) : (∑ i ∈ Finset.range n, ((0 + i : ℕ) : ℝ≥0∞) * c).toReal =
    n * (n - 1) / 2 * c.toReal := by
  have h : ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) = n * (n - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; push_cast at ih ⊢; rw [ih]; ring
  rw [← Finset.sum_mul, ENNReal.toReal_mul, ← h]
  simp only [zero_add]
  rw [← Nat.cast_sum, ENNReal.toReal_natCast]
theorem steps_ne_top (n : ℕ) {c : ℝ≥0∞} (hc : c ≠ ⊤) : ∑ i ∈ Finset.range n, ((0 + i : ℕ) : ℝ≥0∞) * c ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc
theorem mean_ite (p : PMF β) (P : β → Prop) [DecidablePred P] :
    ∑' b, p b * (if P b then 1 else 0) = p.toOuterMeasure {b | P b} := by
  rw [PMF.toOuterMeasure_apply]
  exact tsum_congr fun b => by by_cases h : P b <;> simp [h, Set.indicator]
/-- A value meets one of the tests P x, for x in s, with chance at most #s γ, if each test passes with chance γ. -/
theorem mean_union {X : Type} (p : PMF β) (s : Finset X) (P : X → β → Prop) (γ : ℝ≥0∞)
    [∀ b, Decidable (∃ x ∈ s, P x b)] (h : ∀ x ∈ s, p.toOuterMeasure {b | P x b} ≤ γ) :
    ∑' b, p b * (if ∃ x ∈ s, P x b then 1 else 0) ≤ s.card * γ := by
  have e : {b | ∃ x ∈ s, P x b} = ⋃ x ∈ s, {b | P x b} := by ext b; simp
  rw [mean_ite p fun b => ∃ x ∈ s, P x b, e]
  exact (MeasureTheory.measure_biUnion_finset_le s _).trans
    ((Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
end Common
