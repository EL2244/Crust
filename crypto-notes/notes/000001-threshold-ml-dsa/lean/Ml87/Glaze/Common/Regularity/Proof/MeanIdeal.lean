import Ml87.Glaze.Common.Regularity.Proof.Plan
-- A copy of `Common.Regularity.Proof.MeanIdeal`, cut to what is used here, with no constant changed.
/-! # The elements of the ring that vanish at the roots outside J -/

noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring

namespace Slots

theorem mem_ideal {J : Finset (Fin 256)} {x : Fin 256 → Fq} : x ∈ ideal J ↔ ∀ i ∉ J, ev (rt i) x = 0 := by
  simp only [ideal, mem_filter, mem_univ, true_and]

attribute [local irreducible] ideal

theorem ev_zero (r : Fq) : ev r 0 = 0 := by simp only [ev, Pi.zero_apply, zero_mul, sum_const_zero]

/-- The product with X^r, in the ring. -/
def turn (r : Fin 256) (x : Fin 256 → Fq) : Fin 256 → Fq := fun k => if r ≤ k then x (k - r) else -x (k - r)

theorem ev_turn {p : Fq} (hp : p ^ 256 = -1) (r : Fin 256) (x : Fin 256 → Fq) :
    ev p (turn r x) = ev p x * p ^ (r : ℕ) := by
  rw [ev, ev, sum_mul, ← Equiv.sum_comp (Equiv.addRight r)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, turn, add_sub_cancel_right]
  exact shift_pow hp _ m r

theorem rt_ne_zero (i : Fin 256) : rt i ≠ 0 := fun h => by
  have := rt_pow i
  rw [h, zero_pow (by norm_num)] at this
  exact one_ne_zero (neg_eq_zero.1 this.symm)

/-- An element whose coefficients vanish from |T| on, and which vanishes at the roots in T, is zero. -/
theorem low_zero (T : Finset (Fin 256)) (c : Fin 256 → Fq) (hc : ∀ k : Fin 256, #T ≤ k → c k = 0)
    (hT : ∀ i ∈ T, ev (rt i) c = 0) : c = 0 := by
  let p : Polynomial Fq := ∑ k : Fin 256, Polynomial.monomial k (c k)
  have coeff : ∀ k : Fin 256, p.coeff k = c k := fun k => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, if_true]
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero T rt_injective.injOn ?_ fun i hi => ?_
    · rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      refine sum_eq_zero fun k _ => ?_
      split_ifs with h
      · exact hc k (h ▸ hm)
      · rfl
    · rw [← hT i hi]
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ev]
  funext k
  rw [← coeff, hp, Polynomial.coeff_zero, Pi.zero_apply]

end Slots
open Slots
attribute [local irreducible] ideal

theorem determined : Determined := by
  intro J b hb x hx h
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · exact (eq_zero_iff_ev x).2 fun i => mem_ideal.1 hx i (notMem_empty i)
  have hs : 0 < #J := card_pos.2 hJ
  let r : Fin 256 := ⟨256 - b - #J, by omega⟩
  have hr : (r : ℕ) = 256 - b - #J := rfl
  have h0 : turn r x = 0 := by
    refine low_zero Jᶜ _ (fun k hk => ?_) fun i hi => ?_
    · rw [card_compl, Fintype.card_fin] at hk
      have hk' := k.isLt
      have hle : r ≤ k := by rw [Fin.le_def]; omega
      have hv : ((k - r : Fin 256) : ℕ) = k - r := by rw [Fin.val_sub]; omega
      rw [turn, if_pos hle]
      exact h _ (by omega) (by omega)
    · rw [ev_turn (rt_pow i), mem_ideal.1 hx i (mem_compl.1 hi), zero_mul]
  refine (eq_zero_iff_ev x).2 fun i => ?_
  have := ev_turn (rt_pow i) r x
  rw [h0, ev_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_right (pow_ne_zero _ (rt_ne_zero i))

end Common.Regularity
