import Sylvanite.Spec.Lemmas.Math.Projection.Bound
import Sylvanite.Spec.Oracle
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-!
# The constants for which the projection lemma gives its bound, in the integer form the verifier checks, with lemmas on lifts and probabilities
-/

namespace Sylvanite.Math.Projection
open Real Finset

/-- `(k, lam, c, x)` are constants for which the projection lemma gives `2 ^ -lam`. -/
def Valid (k lam : ℕ) (c x : ℚ) : Prop :=
  0 < c ∧ ∃ t μ : ℝ, 0 < t ∧ Good t c μ ∧ exp (t * x) * μ ^ k ≤ ((2 : ℝ) ^ lam)⁻¹

/-- The centred lift is the shortest lift. -/
theorem normSq_le_of_lift {κ : Type*} [Fintype κ] {q : ℕ} [NeZero q] (z : κ → ℤ) :
    normSq (fun i => (z i : ZMod q)) ≤ ∑ i, z i ^ 2 := by
  refine sum_le_sum fun i _ => ?_
  have := ZMod.natAbs_min_of_le_div_two q (z i : ZMod q).valMinAbs (z i) (by simp)
    (ZMod.natAbs_valMinAbs_le _)
  rw [sq_le_sq, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact_mod_cast this

theorem prob_mono {α : Type*} [Fintype α] {p p' : α → Prop} (h : ∀ a, p a → p' a) :
    prob p ≤ prob p' := by
  classical
  unfold prob
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun a ha => by simpa using h a (by simpa using ha)

theorem Pr_uniform_eq_prob {α : Type*} [Fintype α] [Nonempty α] (p : α → Prop) :
    Pr (PMF.uniformOfFintype α) p = ENNReal.ofReal (prob p) := by
  classical
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, prob,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, Fintype.card_subtype]
  congr!

/-- `k` rows modulo `q` with threshold `T2` prove the squared norm bound `B2` with error `2 ^ -lam`. -/
def Sound (k lam q B2 T2 : ℕ) : Prop :=
  ∃ c x : ℚ, Valid k lam c x ∧ 0 < B2 ∧ c ^ 2 * B2 ≤ q ^ 2 ∧ T2 ≤ x * B2

end Sylvanite.Math.Projection
