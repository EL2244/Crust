import Common.Regularity.Proof.Plan

/-! # The elements of the ring that vanish at the roots outside J

They number q^|J|, and any |J| consecutive coefficients determine one of them. For one root, coefficients 128 apart
differ by a square root of -1. -/

noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring

namespace Slots

theorem mem_ideal {J : Finset (Fin 256)} {x : Fin 256 → Fq} : x ∈ ideal J ↔ ∀ i ∉ J, ev (rt i) x = 0 := by
  simp only [ideal, mem_filter, mem_univ, true_and]

attribute [local irreducible] ideal

theorem ev_zero (r : Fq) : ev r 0 = 0 := by simp only [ev, Pi.zero_apply, zero_mul, sum_const_zero]

theorem ev_sub (r : Fq) (x y : Fin 256 → Fq) : ev r (x - y) = ev r x - ev r y := by
  simp only [ev, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem ev_smul (r a : Fq) (x : Fin 256 → Fq) : ev r (a • x) = a * ev r x := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem zero_mem (J : Finset (Fin 256)) : (0 : Fin 256 → Fq) ∈ ideal J := mem_ideal.2 fun _ _ => ev_zero _

theorem sub_mem {J : Finset (Fin 256)} {x y : Fin 256 → Fq} (hx : x ∈ ideal J) (hy : y ∈ ideal J) :
    x - y ∈ ideal J := mem_ideal.2 fun i hi => by rw [ev_sub, mem_ideal.1 hx i hi, mem_ideal.1 hy i hi, sub_zero]

/-- The vectors whose image under a bijection vanishes outside J. -/
theorem card_vanish {ι F X : Type} [Fintype ι] [Fintype F] [Zero F] (e : X ≃ (ι → F)) (J : Finset ι) (S : Finset X)
    (hS : ∀ x, x ∈ S ↔ ∀ i ∉ J, e x i = 0) : #S = Fintype.card F ^ #J := by
  have h : #S = #(Fintype.piFinset fun i => if i ∈ J then (univ : Finset F) else {0}) := by
    refine card_equiv e fun x => ?_
    rw [hS, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ J <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite card, card_univ, card_singleton, prod_ite_mem, univ_inter, prod_const]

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

/-- At one root, coefficients 128 apart differ by a square root of -1. -/
theorem pair_sq {i : Fin 256} {x : Fin 256 → Fq} (hx : x ∈ ideal {i}) (e e' : Fin 256) (h : (e' : ℕ) = e + 128) :
    x e ^ 2 + x e' ^ 2 = 0 := by
  have h0 : turn 128 x - rt i ^ 128 • x = 0 := by
    refine (eq_zero_iff_ev _).2 fun j => ?_
    rw [ev_sub, ev_turn (rt_pow j), ev_smul]
    by_cases hj : j = i
    · subst hj
      rw [show ((128 : Fin 256) : ℕ) = 128 from rfl, mul_comm, sub_self]
    · rw [mem_ideal.1 hx j (by simpa using hj), zero_mul, mul_zero, sub_zero]
  have h1 := congrFun h0 e'
  have he := e'.isLt
  have h2 : e' - 128 = e := Fin.ext (by rw [Fin.val_sub, show ((128 : Fin 256) : ℕ) = 128 from rfl]; omega)
  have h3 : (128 : Fin 256) ≤ e' := by rw [Fin.le_def, show ((128 : Fin 256) : ℕ) = 128 from rfl]; omega
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, turn, if_pos h3, h2, Pi.zero_apply, sub_eq_zero] at h1
  rw [h1, mul_pow, ← pow_mul, show 128 * 2 = 256 from rfl, rt_pow]
  ring

end Slots
open Slots
attribute [local irreducible] ideal

theorem idealCard : IdealCard := fun J => by
  rw [card_vanish evE J (ideal J) fun x => mem_ideal, ZMod.card]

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
