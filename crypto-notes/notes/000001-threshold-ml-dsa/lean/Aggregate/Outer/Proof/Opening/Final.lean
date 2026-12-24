import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Proof.Opening.Weights
import Aggregate.Outer.Proof.Opening.Word

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {nz n : ℕ} {κ : ℚ} {om0 : (ℕ → E) → E}
  {G : ℕ → E}

theorem round_final (hA : Affine om0) {i : ℕ} (hi : i + 1 ≤ n) {st : St E nz}
    (hE : InvE om0 n G (i + 1) st) (m : E × E) :
    Compressed.chance {r : E | ¬ InvE om0 n G i
      { st with claim := m.1 + r * (st.claim + m.2 + r * m.2), ro := r :: st.ro }} ≤
      2 / (Fintype.card E : ℚ) := by
  set g := gcur G (n - (i + 1)) (i + 1) st.ro with hg
  let a : ℕ → E := fun u => baseW om0 st.out (i + 1) st.ro u
  let b : ℕ → E := fun u => baseW om0 st.out (i + 1) st.ro (u + 2 ^ i)
  let g' : ℕ → E := fun u => g (u + 2 ^ i)
  let S0 := ∑ u ∈ range (2 ^ i), a u * g u
  let S1 := ∑ u ∈ range (2 ^ i), (a u * (g u + g' u) + (a u + b u) * g u)
  let S2 := ∑ u ∈ range (2 ^ i), (a u + b u) * (g u + g' u)
  let Dp : E[X] := C (S2 + m.2) * X ^ 2 + C (S1 + st.claim + m.2) * X + C (S0 + m.1)
  have hval : ∀ r : E, tableValue om0 st.out i (r :: st.ro) (gcur G (n - i) i (r :: st.ro)) +
      (m.1 + r * (st.claim + m.2 + r * m.2)) = Dp.eval r := by
    intro r
    have hsum : tableValue om0 st.out i (r :: st.ro) (gcur G (n - i) i (r :: st.ro)) =
        S0 + r * S1 + r ^ 2 * S2 := by
      unfold tableValue
      rw [sum_congr rfl fun u hu => by
        rw [baseW_fold hA st.out (mem_range.1 hu) st.ro r, gcur_fold hi G st.ro r u]]
      simp only [S0, S1, S2, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [a, b, g']
      ring
    rw [hsum]
    simp only [Dp, eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  have hold : tableValue om0 st.out (i + 1) st.ro g = S1 + S2 := by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have hsplit : tableValue om0 st.out (i + 1) st.ro g =
        ∑ u ∈ range (2 ^ i), (a u * g u + b u * g' u) := by
      unfold tableValue
      rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      simp only [a, b, g', add_comm (2 ^ i) u]
    rw [hsplit]
    simp only [S1, S2, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    linear_combination (-(a u * g u + a u * g' u + b u * g u)) * h2
  have hne : Dp ≠ 0 := by
    intro h0
    apply hE
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    show tableValue om0 st.out (i + 1) st.ro g = st.claim
    rw [hold]
    have hD0 : Dp.eval 0 = S0 + m.1 := by simp [Dp]
    have hD1 : Dp.eval 1 = S2 + m.2 + (S1 + st.claim + m.2) + (S0 + m.1) := by simp [Dp]
    rw [h0, eval_zero] at hD0 hD1
    linear_combination hD0 - hD1 - (st.claim + m.2) * h2
  have hdeg : Dp.natDegree ≤ 2 := natDegree_quadratic_le
  refine le_trans (chance_mono fun r hr => ?_) (chance_two_roots Dp hne hdeg)
  simp only [Set.mem_ofPred_eq, InvE, not_not] at hr ⊢
  rw [← hval r, hr, CharTwo.add_self_eq_zero]

theorem final_doomed (hA : Affine om0)
    (hκ : 2 / (Fintype.card E : ℚ) * pass (powG 2) ≤ κ) :
    ∀ (i : ℕ) (st : St E nz), i ≤ n → InvE om0 n G i st →
      Doomed (ENNReal.ofReal κ) (fun _ => True) (final om0 n G i st) := by
  intro i
  induction i with
  | zero =>
    intro st _ hE
    simp only [final]
    rw [doomed_check]
    intro hcheck
    exfalso
    apply hE
    rw [tableValue_last]
    rw [← hcheck]
    unfold wfun gcur
    simp
  | succ i ih =>
    intro st hi hE
    simp only [final]
    rw [doomed_send]
    intro m
    exact doomed_ground_of powG_small.2.1 _ (round_final hA hi hE m) hκ
      fun r hr => ih _ (by omega) (not_not.1 hr)

end Aggregate.Iop
