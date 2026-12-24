import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-!
Expectation lemmas for PMFs: swapping nested expectations, permuting uniform pairs, resampling a uniform coordinate,
and a 1/|α| bound on uniform events with at most one outcome.
-/
open ENNReal
namespace Sylvanite.Hidden
open Privacy

theorem ex_comm {α β} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (Ex p fun a => Ex q fun b => f a b) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _

/-- Two uniform samples may be passed through a permutation of pairs. -/
theorem ex_unif_pair {α β} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α × β ≃ α × β)
    (f : α → ℝ≥0∞) :
    (Ex (PMF.uniformOfFintype α) fun a => Ex (PMF.uniformOfFintype β) fun b => f (e (a, b)).1)
      = Ex (PMF.uniformOfFintype α) f := by
  have h : ∀ g : α × β → ℝ≥0∞,
      (Ex (PMF.uniformOfFintype α) fun a => Ex (PMF.uniformOfFintype β) fun b => g (a, b))
        = ∑' p : α × β, (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * g p) := fun g => by
    simp only [Ex, PMF.uniformOfFintype_apply, ← ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  rw [h fun p => f (e p).1,
    e.tsum_eq fun p => (Fintype.card α : ℝ≥0∞)⁻¹ * ((Fintype.card β : ℝ≥0∞)⁻¹ * f p.1),
    ← h fun p => f p.1]
  simp only [ex_const]

/-- An event with at most one outcome. -/
theorem pr_unif_unique {α} [Fintype α] [Nonempty α] {E : α → Prop}
    (h : ∀ a b, E a → E b → a = b) :
    Pr (PMF.uniformOfFintype α) E ≤ (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  by_cases he : ∃ a, E a
  · obtain ⟨a, ha⟩ := he
    rw [Pr_eq_tsum, tsum_eq_single a fun b hb => if_neg fun hb' => hb (h b a hb' ha)]
    simp [ha]
  · rw [pr_eq_zero fun a _ ha => he ⟨a, ha⟩]; exact zero_le

variable {J : Type} {M : J → Type}

variable [Fintype J] [DecidableEq J] [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]

set_option quotPrecheck false in
local notation "U" => PMF.uniformOfFintype (∀ j, M j)

theorem ex_update (j : J) (f : (∀ j, M j) → ℝ≥0∞) :
    Ex U f = Ex U fun ω => Ex (PMF.uniformOfFintype (M j)) fun v => f (Function.update ω j v) :=
  (ex_unif_pair (Function.Involutive.toPerm
    (fun p : (∀ j, M j) × M j => (Function.update p.1 j p.2, p.1 j)) fun p => by simp) f).symm

end Sylvanite.Hidden
