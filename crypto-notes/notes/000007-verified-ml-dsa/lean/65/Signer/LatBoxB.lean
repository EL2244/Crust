import Signer.LatBoxA
/-! The failing attempts, real and simulated, against uniform vectors; the passing ones by a shift. -/
open Finset Real
namespace Rejected.Lat
noncomputable section
open Classical Fips
attribute [local irreducible] box ival

theorem avg_fiber {α T : Type} [Fintype T] (s : Finset α) (f : α → T) (g : T → ℝ) :
    avg s (fun x => g (f x)) = ∑ t, prob s (fun x => f x = t) * g t := by
  have e : ∀ t, prob s (fun x => f x = t) * g t = (∑ x ∈ s, (if f x = t then (1 : ℝ) else 0) * g t) / s.card := fun t => by
    rw [Pass.prob_eq_sum, div_mul_eq_mul_div, sum_mul]
  unfold avg
  rw [sum_congr rfl fun t _ => e t, ← sum_div, sum_comm]
  refine congrArg (· / (s.card : ℝ)) (sum_congr rfl fun x _ => ?_)
  beta_reduce
  rw [sum_eq_single (f x) (fun t _ h => by rw [if_neg fun e => h e.symm, zero_mul]) (fun h => absurd (mem_univ _) h),
    if_pos rfl, one_mul]
theorem near {T : Type} [Fintype T] (p k g : T → ℝ) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) :
    ∑ t, p t * g t ≤ ∑ t, k t * g t + ∑ t, |p t - k t| := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have a := mul_le_mul_of_nonneg_right (le_abs_self (p t - k t)) (hg t).1
  have b := mul_le_mul_of_nonneg_left (hg t).2 (abs_nonneg (p t - k t))
  linarith
theorem avg_add {α : Type} (s : Finset α) (f g : α → ℝ) : avg s (fun x => f x + g x) = avg s f + avg s g := by
  unfold avg; rw [sum_add_distrib, add_div]
theorem avg_congr {α : Type} {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x = g x) : avg s f = avg s g := by
  unfold avg; rw [sum_congr rfl h]

/-- The mean of g when the marks of z and a vector modulo q are independent and uniform. -/
def mid (B : ℤ) (g : (Idx 5 → Bool) → Vec 6 × (Idx 6 → Bool) → ℝ) : ℝ := ∑ β, pz B β * ∑ x, pw x.1 x.2 * g β x

theorem real_fail (A : Mat 6 5) {a₁ : Vec 5} {a₂ : Vec 6} (v : Vec 6) (h₁ : ∀ i, size (a₁ i) ≤ 196) (h₂ : ∀ j, size (a₂ j) ≤ 196)
    {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) (g : (Idx 5 → Bool) → Vec 6 × (Idx 6 → Bool) → ℝ) (hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1) :
    avg (box (-524287) 524288) (fun y => g (fZ B (y + a₁)) (hi6 (app (flat A) y + v), fR (app (flat A) y + v - a₂))) ≤
      mid B g + D A := by
  have e := avg_fiber (box (-524287) 524288)
    (fun y => (fZ B (y + a₁), hi6 (app (flat A) y + v), fR (app (flat A) y + v - a₂))) fun t => g t.1 t.2
  refine e.trans_le ((near _ (fun t => pz B t.1 * pw t.2.1 t.2.2) _ fun t => hg _ _).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun β _ => by rw [mul_sum]; exact sum_congr rfl fun x _ => mul_assoc _ _ _
  · rw [Fintype.sum_prod_type, sum_congr rfl fun β _ => Fintype.sum_prod_type _, sum_comm]
    refine (sum_le_sum fun w _ => le_of_eq_of_le ?_ (real_fixed A v h₁ h₂ hB w)).trans (le_of_eq ?_)
    · exact sum_congr rfl fun β _ => sum_congr rfl fun γ _ => congrArg (fun x => |x - _|)
        (Cells.prob_congr rfl fun y _ => by rw [Prod.mk.injEq, Prod.mk.injEq])
    · rw [← mul_sum, sum_cells, mul_one]

theorem S_nonempty : (box (-524287) 524288).Nonempty :=
  ⟨fun _ => ((0 : ℤ) : Zq), mem_box.2 fun _ => Cells.mem_ival.2 ⟨0, by omega, by omega, rfl⟩⟩
theorem sim_fail (A : Mat 6 5) (u : Vec 6) {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092)
    (g : (Idx 5 → Bool) → Vec 6 × (Idx 6 → Bool) → ℝ) (hg : ∀ a b, 0 ≤ g a b ∧ g a b ≤ 1) :
    mid B g ≤ avg (box (-524287) 524288) (fun y => avg (box (-(B - 1)) (B - 1)) fun z =>
      g (fZ B y) (hi6 (app (flat A) z + u), fR (app (flat A) z + u))) + D A := by
  have e := avg_fiber (box (-524287) 524288) (fZ B) fun β => avg (box (-(B - 1)) (B - 1)) fun z =>
      g β (hi6 (app (flat A) z + u), fR (app (flat A) z + u))
  have one : ∑ β, pz B β = 1 := by
    rw [← sum_congr rfl fun β _ => flags hB β]; exact Bridge.sum_prob S_nonempty (fZ B)
  rw [e, sum_congr rfl fun β _ => by rw [flags hB β], ← one_mul (D A), ← one, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun β _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by rw [← flags hB β]; exact Pass.prob_nonneg _ _)
  rw [avg_fiber (box (-(B - 1)) (B - 1)) (fun z => (hi6 (app (flat A) z + u), fR (app (flat A) z + u))) (g β)]
  refine (near (fun x : Vec 6 × (Idx 6 → Bool) => pw x.1 x.2) _ _ (hg β)).trans (add_le_add le_rfl ?_)
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun w _ => le_of_eq_of_le ?_ (sim_fixed A u hB w)).trans (le_of_eq ?_)
  · exact sum_congr rfl fun γ _ => (abs_sub_comm _ _).trans (congrArg (fun x => |x - _|)
      (Cells.prob_congr rfl fun y _ => by rw [Prod.mk.injEq]))
  · rw [← mul_sum, sum_cells, mul_one]

theorem mem_I {B : ℤ} {z : Vec 5} : z ∈ box (-(B - 1)) (B - 1) ↔ ∀ i, fZ B z i = false := by
  rw [mem_box]
  refine forall_congr' fun i => ?_
  unfold fZ
  rw [decide_eq_false_iff_not, not_le, Cells.mem_ival]
  constructor
  · rintro ⟨t, a, b, e⟩
    exact (size_le e).trans_lt (abs_lt.2 ⟨by omega, by omega⟩)
  · intro h
    obtain ⟨a, b⟩ := abs_lt.1 h
    exact ⟨(z i).valMinAbs, by omega, by omega, (ZMod.coe_valMinAbs _).symm⟩
/-- y ↦ y + a maps the passing masks onto the inner box. -/
theorem pass_sum {a : Vec 5} (ha : ∀ i, size (a i) ≤ 196) {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) (H : Vec 5 → ℝ) :
    ∑ y ∈ box (-524287) 524288, (if ∀ i, fZ B (y + a) i = false then H (y + a) else 0) = ∑ z ∈ box (-(B - 1)) (B - 1), H z := by
  rw [← sum_filter]
  refine sum_nbij' (· + a) (· - a) (fun y hy => mem_I.2 (mem_filter.1 hy).2) (fun z hz => mem_filter.2 ⟨mem_box.2 fun i => ?_, ?_⟩)
    (fun y _ => add_sub_cancel_right y a) (fun z _ => sub_add_cancel z a) fun _ _ => rfl
  · refine pZ_sub hB (ha i) (mem_pZ.2 ?_)
    have := mem_I.1 hz i
    unfold fZ at this
    rw [decide_eq_false_iff_not, not_le] at this
    rw [Pi.sub_apply, sub_add_cancel]; exact this
  · rw [sub_add_cancel]; exact mem_I.1 hz
theorem card_box {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) : (2 ^ 18) ^ 1280 ≤ (box (-(B - 1)) (B - 1)).card := by
  have := card_I hB
  unfold box
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) (5 * 256)
theorem pass_eq {a : Vec 5} (ha : ∀ i, size (a i) ≤ 196) {B : ℤ} (hB : 261948 ≤ B ∧ B ≤ 524092) (H : Vec 5 → ℝ) :
    avg (box (-524287) 524288) (fun y => if ∀ i, fZ B (y + a) i = false then H (y + a) else 0) =
      avg (box (-524287) 524288) (fun y => avg (box (-(B - 1)) (B - 1)) fun z => if ∀ i, fZ B y i = false then H z else 0) := by
  have c : ((box (-(B - 1)) (B - 1)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos (by decide))) (card_box hB)))
  have z := pass_sum (a := 0) (fun _ => size0) hB fun _ => avg (box (-(B - 1)) (B - 1)) H
  rw [avg_congr (g := fun y => if ∀ i, fZ B (y + 0) i = false then avg (box (-(B - 1)) (B - 1)) H else 0) (s := box (-524287) 524288)
    (f := fun y => avg (box (-(B - 1)) (B - 1)) fun z => if ∀ i, fZ B y i = false then H z else 0) fun y _ => by
      rw [add_zero]
      by_cases h : ∀ i, fZ B y i = false
      · simp only [if_pos h]
      · simp only [if_neg h]; unfold avg; rw [sum_const_zero, zero_div]]
  have k : ∑ _z ∈ box (-(B - 1)) (B - 1), avg (box (-(B - 1)) (B - 1)) H = ∑ z ∈ box (-(B - 1)) (B - 1), H z := by
    rw [sum_const, nsmul_eq_mul]; unfold avg; exact mul_div_cancel₀ _ c
  exact congrArg (· / _) ((pass_sum ha hB H).trans (z.trans k).symm)
end
end Rejected.Lat
