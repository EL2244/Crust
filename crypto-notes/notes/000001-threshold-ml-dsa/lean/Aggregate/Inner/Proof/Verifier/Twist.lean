import Aggregate.Inner.Proof.Verifier.Sum
import Aggregate.Inner.Statement.Link
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.XLink

open Aggregate.Iop.Front Aggregate.Iop.Inner.Sum

variable {E : Type} [Field E] [Fintype E] [CharP E 2]

theorem sq_inj {a b : E} (h : a ^ 2 = b ^ 2) : a = b := by
  have : (a + b) ^ 2 = 0 := by linear_combination h + (a * b + b ^ 2) * two0 (E := E)
  have h2 := pow_eq_zero_iff two_ne_zero |>.1 this
  linear_combination h2 - b * two0 (E := E)

theorem sqrt_sq (x : E) : sqrt x ^ 2 = x := by
  obtain ⟨n, -, hn⟩ := FiniteField.card E 2
  have h : Fintype.card E / 2 * 2 = Fintype.card E := by
    rw [hn]; exact Nat.div_mul_cancel (dvd_pow_self 2 n.ne_zero)
  rw [sqrt, ← pow_mul, h, FiniteField.pow_card]

noncomputable def sqH : E →+* E where
  toFun := sqrt
  map_one' := one_pow _
  map_mul' a b := mul_pow a b _
  map_zero' := sq_inj (by rw [sqrt_sq]; simp)
  map_add' a b := sq_inj (by
    rw [sqrt_sq, add_sq, sqrt_sq, sqrt_sq]; linear_combination -(sqrt a * sqrt b) * two0 (E := E))

noncomputable def rt (e : ℕ) : E →+* E := sqH ^ e

theorem rt_eq (e : ℕ) (x : E) : sqrt^[e] x = rt e x := by rw [rt, RingHom.coe_pow]; rfl

theorem rt_succ (e : ℕ) (x : E) : rt (e + 1) x = sqH (rt e x) := by
  rw [← rt_eq, ← rt_eq, Function.iterate_succ_apply']; rfl

theorem rt_add_pow (i : ℕ) (x : E) : ∀ k, rt (i + k) x ^ 2 ^ k = rt i x
  | 0 => by simp
  | k + 1 => by
    rw [← add_assoc, rt_succ, pow_succ', pow_mul, show sqH (rt (i + k) x) ^ 2 = _ from sqrt_sq _,
      rt_add_pow i x k]

theorem rt_pow (e : ℕ) (x : E) : rt e (x ^ 2 ^ e) = x := by
  have := rt_add_pow 0 x e
  rw [zero_add] at this
  rw [map_pow, this]; rfl

theorem rt_eqv (e n : ℕ) (p : ℕ → E) (z : ℕ) : rt e (eqv n p z) = eqv n (fun k => rt e (p k)) z := by
  unfold eqv
  rw [map_prod]
  exact prod_congr rfl fun k _ => by split_ifs <;> simp

theorem horner_eq (g : E) (fv : ℕ → E) : ∀ k ≤ 23, horner g fv k =
    ∑ e ∈ range (k + 1), (∏ i ∈ range e, rt i g) * rt e (fv (23 - k + e))
  | 0, _ => by simp [horner, rt]
  | k + 1, hk => by
    rw [horner, horner_eq g fv k (by omega), sum_range_succ' _ (k + 1), add_comm,
      show sqrt _ = sqH _ from rfl, map_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun e _ => ?_
      rw [map_mul, map_prod, prod_range_succ', ← rt_succ,
        show 23 - (k + 1) + (e + 1) = 23 - k + e by omega]
      simp only [← rt_succ]
      rw [show rt 0 g = g from rfl]; ring
    · rw [show 23 - (k + 1) + 0 = 22 - k by omega]; simp [rt]

noncomputable def tw (g h : E) (fv : ℕ → E) : E := ∑ o ∈ range 25, cs g h o * rt (ex o) (fv o)

theorem tw_eq (g h : E) (fv : ℕ → E) : tw g h fv = ∑ e ∈ range 24, (∏ i ∈ range e, rt i g) *
    (rt e (fv e) + if e = 5 then h * rt 5 (fv 24) else 0) := by
  rw [tw, sum_range_succ]
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_range]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun e he => ?_
    have := mem_range.1 he
    rw [cs, if_pos this, ex, if_neg (by omega)]; simp only [rt_eq]
  · simp [cs, ex, rt_eq, mul_assoc]

theorem horner_tw (g h : E) (fv : ℕ → E) :
    horner g (Function.update fv 5 (fv 5 + h ^ 32 * fv 24)) 23 = tw g h fv := by
  rw [horner_eq g _ 23 le_rfl, tw_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [Nat.sub_self, zero_add]
  by_cases he : e = 5
  · subst he
    rw [Function.update_self, map_add, map_mul, show h ^ 32 = h ^ 2 ^ 5 from rfl, rt_pow, if_pos rfl]
  · rw [Function.update_of_ne he, if_neg he, add_zero]

theorem tw_add (g h : E) (a b : ℕ → E) : tw g h (fun o => a o + b o) = tw g h a + tw g h b := by
  simp only [tw, map_add, mul_add, sum_add_distrib]

def nn (e : ℕ) : ℕ := ∑ i ∈ range e, 2 ^ (22 - i)

theorem nn_facts : (∀ e < 24, nn e ≤ 2 ^ 23 - 1) ∧ ∀ e < 24, ∀ e' < 24, nn e = nn e' → e = e' := by
  decide +kernel

theorem chance_g (a : ℕ → E) (ha : ∃ e < 24, a e ≠ 0) :
    chance {g : E | ∑ e ∈ range 24, (∏ i ∈ range e, rt i g) * a e = 0} ≤
      ((2 ^ 23 - 1 : ℕ) : ℚ) / Fintype.card E := by
  obtain ⟨e0, h0, ha⟩ := ha
  let p : E[X] := ∑ e ∈ range 24, C (a e) * X ^ nn e
  have hp : p ≠ 0 := fun z => ha (by
    have key (s : Finset ℕ) (z : ∑ e ∈ s, C (a e) * X ^ nn e = 0) : ∑ e ∈ s, (if nn e0 = nn e then a e else 0) = 0 := by
      have := congrArg (fun q => q.coeff (nn e0)) z
      simpa only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] using this
    have := key _ z
    rwa [sum_eq_single e0 (fun e he hne => if_neg fun q =>
      hne (nn_facts.2 _ h0 _ (mem_range.1 he) q).symm) (fun h => absurd (mem_range.2 h0) h),
      if_pos rfl] at this)
  have hd : p.natDegree ≤ 2 ^ 23 - 1 := natDegree_sum_le_of_forall_le _ _ fun e he =>
    (natDegree_C_mul_X_pow_le _ _).trans (nn_facts.1 e (mem_range.1 he))
  refine (OpFrame.chance_le_of_injOn (rt 22) (fun g hg => ?_)
    (fun _ _ _ _ e => RingHom.injective (rt (E := E) 22) e) rfl).trans
    (chance_roots p hp hd)
  simp only [Set.mem_ofPred_eq, p, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X] at hg ⊢
  rw [← hg]
  refine sum_congr rfl fun e he => ?_
  rw [mul_comm, nn, ← prod_pow_eq_pow_sum]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have h1 := mem_range.1 he
  have h2 := mem_range.1 hi
  rw [← rt_add_pow i g (22 - i), show i + (22 - i) = 22 by omega]

theorem chance_tw (δ : ℕ → E) (hδ : ∃ o < 25, δ o ≠ 0) :
    chance {d : E × E | tw d.1 d.2 δ = 0} ≤ 2 ^ 23 / (Fintype.card E : ℚ) := by
  let a : E → ℕ → E := fun h e => rt e (δ e) + if e = 5 then h * rt 5 (δ 24) else 0
  let U : Set E := {h | ∀ e < 24, a h e = 0}
  have hU : U.ncard ≤ 1 := by
    refine (Set.ncard_le_one (Set.toFinite _)).2 fun h hh h' hh' => ?_
    by_cases z : δ 24 = 0
    · obtain ⟨o, ho, hne⟩ := hδ
      have : o ≠ 24 := fun e => hne (e ▸ z)
      have := hh o (by omega)
      simp [a, z] at this
      exact absurd this hne
    · have e1 := hh 5 (by norm_num)
      have e2 := hh' 5 (by norm_num)
      simp only [a, if_true] at e1 e2
      exact mul_right_cancel₀ ((_root_.map_ne_zero (rt 5)).2 z) (add_left_cancel (e1.trans e2.symm))
  have q0 : (0 : ℚ) < Fintype.card E := Front.card_pos
  let V : E → Set E := fun h => {g | h ∉ U ∧ ∑ e ∈ range 24, (∏ i ∈ range e, rt i g) * a h e = 0}
  have h1 := chance_snd_le (A := E) (fun _ => U) (by positivity) fun _ => chance_of_ncard U hU
  have h2 := OpFrame.chance_fst_le V (y := ((2 ^ 23 - 1 : ℕ) : ℚ) / Fintype.card E) (by positivity)
    fun h => by
      by_cases hh : h ∈ U
      · rw [show V h = ∅ from Set.eq_empty_of_forall_notMem fun g hg => hg.1 hh, chance_empty]
        positivity
      · refine le_trans (chance_mono fun g hg => hg.2) (chance_g (a h) ?_)
        by_contra hn
        exact hh fun e he => by_contra fun q => hn ⟨e, he, q⟩
  refine le_trans (chance_mono (B := {d : E × E | d.2 ∈ U} ∪ {d : E × E | d.1 ∈ V d.2}) fun d hd => ?_)
    ((chance_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
  · by_cases hh : d.2 ∈ U
    · exact Or.inl hh
    · exact Or.inr ⟨hh, (tw_eq d.1 d.2 δ).symm.trans hd⟩
  · rw [← add_div]; norm_num

end Aggregate.Iop.Inner.XLink
