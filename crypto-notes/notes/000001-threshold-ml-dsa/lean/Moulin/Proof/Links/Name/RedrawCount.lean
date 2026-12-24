import Common.Dist
import Common.Regularity.Proof.Ring
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.First.Law.Redraw
open Common
noncomputable section
namespace Moulin.Base.Names
open Classical Finset Moulin.Base.Law
open scoped ENNReal
variable {A B D : Type} [Fintype A] [Fintype B]

theorem flat_sub_apply {p : A → Prop} [Nonempty {a // p a}] (f : A → D) (d : D) :
    (Fintype.card {a // p a} : ℝ≥0∞) * ((unif {a // p a}).map Subtype.val).map f d = #{a | p a ∧ f a = d} := by
  have h0 : (Fintype.card {a // p a} : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype, mul_sum, ← filter_filter, card_filter, Nat.cast_sum,
    sum_subtype (p := p) _ (by simp)]
  refine sum_congr rfl fun a _ => ?_
  simp only [PMF.uniformOfFintype_apply, Function.comp_apply, eq_comm (a := d)]
  split_ifs
  · rw [ENNReal.mul_inv_cancel h0 (ENNReal.natCast_ne_top _), Nat.cast_one]
  · rw [mul_zero, Nat.cast_zero]
theorem law_of_joint {p : A → Prop} {p' : B → Prop} [Nonempty {a // p a}] [Nonempty {b // p' b}] (J : A → B → Prop)
    {f : A → D} {f' : B → D} (hJ : ∀ a b, J a b → p a ∧ p' b ∧ f a = f' b) {m n : ℕ} (hm : m ≠ 0)
    (h : ∀ a, p a → #{b | J a b} = m) (h' : ∀ b, p' b → #{a | J a b} = n) :
    ((unif {a // p a}).map Subtype.val).map f = ((unif {b // p' b}).map Subtype.val).map f' := by
  refine eq_of_mul (c := m * Fintype.card {a // p a}) (c' := n * Fintype.card {b // p' b})
    (mul_ne_zero (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)) fun d => ?_
  rw [mul_assoc, mul_assoc, flat_sub_apply, flat_sub_apply, mul_comm, mul_comm (n : ℝ≥0∞), ← Nat.cast_mul, ← Nat.cast_mul]
  refine congrArg _ (card_mul_eq_card_mul J (fun a ha => ?_) fun b hb => ?_)
  · rw [mem_filter] at ha
    rw [← h a ha.2.1]
    refine congrArg _ (Finset.ext fun b => ?_)
    simp only [mem_bipartiteAbove, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun e => ⟨(hJ a b e).2.1, (hJ a b e).2.2.symm.trans ha.2.2⟩
  · rw [mem_filter] at hb
    rw [← h' b hb.2.1]
    refine congrArg _ (Finset.ext fun a => ?_)
    simp only [mem_bipartiteBelow, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun e => ⟨(hJ a b e).1, (hJ a b e).2.2.trans hb.2.2⟩
theorem given_flat [Nonempty A] {p : A → Prop} [hp : Nonempty {a // p a}] :
    given (unif A) p = (unif {a // p a}).map Subtype.val := by
  obtain ⟨a₀, ha₀⟩ := id hp
  have hx : ∃ x ∈ {x | p x}, x ∈ (unif A).support := ⟨a₀, ha₀, by simp⟩
  rw [given, dif_pos hx, ← PMF.map_id (PMF.map _ _)]
  have h0 : (Fintype.card {a // p a} : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hA : (Fintype.card A : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hA' : (Fintype.card A : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  let t := ∑' a, Set.indicator {x | p x} (unif A) a
  have t0 : t ≠ 0 := fun e => hA (by simpa [ha₀] using ENNReal.tsum_eq_zero.1 e a₀)
  have t1 : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a).trans_eq (PMF.tsum_coe _))
  refine eq_of_mul (c := t) (c' := (Fintype.card A : ℝ≥0∞)⁻¹ * Fintype.card {a // p a}) t0 t1 fun d => ?_
  rw [mul_assoc, flat_sub_apply, PMF.filter_apply, mul_comm t, mul_assoc, ENNReal.inv_mul_cancel t0 t1, mul_one]
  by_cases hd : p d
  · rw [show ({a | p a ∧ id a = d} : Finset A) = {d} from Finset.ext fun a => by simp; exact fun e => e ▸ hd]
    simp [hd]
  · rw [show ({a | p a ∧ id a = d} : Finset A) = ∅ from Finset.ext fun a => by simp; exact fun h e => hd (e ▸ h)]
    simp [hd]
end Moulin.Base.Names
