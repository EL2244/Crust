import LowerBounds.Reject.Rests.Witness.Wide
/-! # The count binds some set, and not each -/
noncomputable section
namespace LowerBounds.Reject.Rests.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Counts
open LowerBounds.Reject.Gauss (Vec negacyclic width65 Hard)
open scoped NNReal ENNReal

variable {T R n M : ℕ} {D : Type} [MeasurableSpace D]

namespace Favour

/-- One hidden vector for each signer of the favoured set, and one for each coalition. -/
abbrev Place := Fin 17 ⊕ Sets 25 (17 - 1)

/-- A vector over these places, numbered. -/
def up (x : Place → ℝ) : Fin (Fintype.card Place) → ℝ := x ∘ (Fintype.equivFin Place).symm

theorem up_dot (x y : Place → ℝ) : up x ⬝ᵥ up y = ∑ i, x (.inl i) * y (.inl i) + ∑ J, x (.inr J) * y (.inr J) := by
  rw [up, up, comp_equiv_dotProduct_comp_equiv, dotProduct, Fintype.sum_sum_type]

variable (S₀ : Sets 25 17)

/-- The even split of the favoured set. -/
def ev (i : Fin 17) (J : Sets 25 (17 - 1)) : ℝ := even S₀ (S₀.1.orderEmbOfFin S₀.2 i) J

/-- The direction that `J` lacks: the mean of the parts that it misses, and half of a vector of its own if they are several. -/
def lack (J : Sets 25 (17 - 1)) : Place → ℝ :=
  Sum.elim (fun i => ev S₀ i J) (Pi.single J (if #(S₀.1 \ J.1) = 1 then 0 else 1 / 2))

/-- The vector that is dual to the direction of `K`. -/
def dual (K : Sets 25 (17 - 1)) : Place → ℝ :=
  Sum.elim (fun i => if K = drop S₀ i then 1 else 0)
    fun J => 2 * ((if J = K then 1 else 0) - ∑ i, (if K = drop S₀ i then 1 else 0) * ev S₀ i J)

theorem sum_ev (J : Sets 25 (17 - 1)) : ∑ i, ev S₀ i J = 1 := Even.sum_even (by norm_num) S₀ J

theorem ev_mem (i : Fin 17) (J : Sets 25 (17 - 1)) : 0 ≤ ev S₀ i J ∧ ev S₀ i J ≤ 1 / #(S₀.1 \ J.1) := by
  simp only [ev, even]; split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by positivity, le_rfl⟩

theorem exists_drop {J : Sets 25 (17 - 1)} (h : #(S₀.1 \ J.1) = 1) : ∃ i, J = drop S₀ i := by
  obtain ⟨i, hi⟩ := Even.miss_nonempty (N := 25) (T := 17) (by norm_num) S₀ J
  refine ⟨i, eq_drop (eq_singleton_iff_unique_mem.2 ⟨hi, fun j hj => (S₀.1.orderEmbOfFin S₀.2).injective ?_⟩)⟩
  exact card_le_one.1 h.le _ (mem_sdiff.2 ⟨S₀.1.orderEmbOfFin_mem S₀.2 j, by simpa [miss] using hj⟩) _
    (mem_sdiff.2 ⟨S₀.1.orderEmbOfFin_mem S₀.2 i, by simpa [miss] using hi⟩)

theorem ev_drop (i j : Fin 17) : ev S₀ j (drop S₀ i) = if j = i then 1 else 0 := by
  have z : ∀ j, j ≠ i → ev S₀ j (drop S₀ i) = 0 := fun j hj => Even.even_zero (by simpa [miss_drop] using hj)
  split_ifs with h
  · rw [h, ← sum_ev S₀ (drop S₀ i), sum_eq_single i (fun j _ hj => z j hj) (by simp)]
  · exact z j h

theorem dual_lack (K J : Sets 25 (17 - 1)) : up (dual S₀ K) ⬝ᵥ up (lack S₀ J) = if J = K then 1 else 0 := by
  simp only [up_dot, dual, lack, Sum.elim_inl, Sum.elim_inr, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  by_cases h : #(S₀.1 \ J.1) = 1
  · obtain ⟨i, rfl⟩ := exists_drop S₀ h
    simp [h, ev_drop, eq_comm]
  · rw [if_neg h]; ring

theorem norm_lack (J : Sets 25 (17 - 1)) : up (lack S₀ J) ⬝ᵥ up (lack S₀ J) ≤ 1 := by
  have h1 : ∑ i, ev S₀ i J * ev S₀ i J ≤ 1 / #(S₀.1 \ J.1) := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ev_mem S₀ i J).2 (ev_mem S₀ i J).1).trans_eq ?_
    rw [← sum_mul, sum_ev, one_mul]
  have h2 := card_pos.2 (Even.sdiff_nonempty (N := 25) (T := 17) (by norm_num) S₀ J)
  simp only [up_dot, lack, Sum.elim_inl, Sum.elim_inr, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  split_ifs with h
  · simpa [h] using h1
  · have : (1 : ℝ) / #(S₀.1 \ J.1) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ #(S₀.1 \ J.1)))
    linarith

theorem norm_dual (K : Sets 25 (17 - 1)) : up (dual S₀ K) ⬝ᵥ up (dual S₀ K) ≤ 2 ^ 40 := by
  have a : ∀ i, (0 : ℝ) ≤ (if K = drop S₀ i then 1 else 0) ∧ (if K = drop S₀ i then 1 else 0 : ℝ) ≤ 1 := fun i => by
    split_ifs <;> norm_num
  have h1 : ∑ i, dual S₀ K (.inl i) * dual S₀ K (.inl i) ≤ 17 := by
    exact (sum_le_card_nsmul univ _ 1 fun i _ => mul_le_one₀ (a i).2 (a i).1 (a i).2).trans_eq (by simp)
  have h2 : ∑ J, dual S₀ K (.inr J) * dual S₀ K (.inr J) ≤ Fintype.card (Sets 25 (17 - 1)) * 4 := by
    refine (sum_le_card_nsmul univ _ 4 fun J _ => ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
    have b0 : 0 ≤ ∑ i, (if K = drop S₀ i then 1 else 0) * ev S₀ i J := sum_nonneg fun i _ => mul_nonneg (a i).1 (ev_mem S₀ i J).1
    have b1 : ∑ i, (if K = drop S₀ i then 1 else 0) * ev S₀ i J ≤ 1 :=
      (sum_le_sum fun i _ => mul_le_of_le_one_left (ev_mem S₀ i J).1 (a i).2).trans_eq (sum_ev S₀ J)
    simp only [dual, Sum.elim_inr]
    generalize ∑ i, (if K = drop S₀ i then 1 else 0) * ev S₀ i J = t at b0 b1
    split_ifs <;> nlinarith
  rw [up_dot]
  linarith [card_sets]

/-- The places of the favoured set's parts. -/
def spot (i : Fin 17) : Fin (Fintype.card Place) := Fintype.equivFin Place (.inl i)

theorem spot_inj : Function.Injective spot := (Fintype.equivFin Place).injective.comp Sum.inl_injective

theorem named_lack (i : Fin 17) (J : Sets 25 (17 - 1)) : named spot i ⬝ᵥ up (lack S₀ J) = ev S₀ i J := by
  rw [named, single_dotProduct, one_mul, spot, up, Function.comp_apply, Equiv.symm_apply_apply]; rfl

end Favour
open Favour

/-- **Control: the count binds some set, and not each.** For any set `S₀` of 17 among 25, a sharing, held rests and tests meet every
premise of `Sixty`, and `S₀` passes at least once in 22 attempts. The other sets never pass. -/
theorem control_favoured (D : Type) [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) (k : Sets 25 17 → Kind) (S₀ : Sets 25 17) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets 25 (17 - 1) → Fin M → ℝ) (P : Sets 25 17 → Model 17 11 256 M D)
      (v : Sets 25 17 → Fin 17 → Fin M → ℝ), Sharing a ψ ∧ Hard 1.41 6.3 ∧
      (∀ S, Signs a ψ 6.3 1.41 S (P S) ∧ Held ψ S (v S) ∧ factor (v S) ≤ 2 ^ 40 ∧ Reads (P S) (v S) (k S)) ∧
      1 / 22 ≤ (P S₀).pass ∧ ∀ S, S ≠ S₀ → (P S).pass = 0 := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := wide_facts data hm hc spot_inj
  refine ⟨_, ∑ h, named spot h, fun J => up (lack S₀ J),
    fun S => if S = S₀ then wide data c spot else Even.idle 17 data c (∑ h, named spot h) 6.3 1.41,
    fun S => if S = S₀ then named spot else fun h => up (dual S₀ (drop S h)),
    fun J => ⟨by simp only [sum_dotProduct, named_lack, sum_ev], norm_lack S₀ J⟩, Gauss.hard_vertex, fun S => ?_, by simpa using h2,
    fun S hS => by simp [hS, Model.pass, Even.idle]⟩
  beta_reduce
  split_ifs with h
  · subst h
    refine ⟨⟨h1, rfl, rfl, fun _ => rfl, h4 _ _ _ (Even.miss_nonempty (by norm_num) S) fun J h hh => ?_⟩, fun J h =>
      ⟨fun hh => (named_lack S h J).trans (Even.even_zero hh), fun hh => ?_⟩,
      (factor_le (by norm_num) fun i => by simp [named]).trans (show (1 : ℝ) ≤ _ by norm_num), h3 _⟩
    · rw [spot, up, Function.comp_apply, Equiv.symm_apply_apply]; exact Even.even_zero hh
    · rw [named_lack, eq_drop hh, ev_drop, if_pos rfl]
  · exact ⟨⟨Even.idle_ok data hm hc _ _ _, rfl, rfl, fun _ => rfl, idle_keyFree rfl _ _ _⟩,
      held_of_dual S fun h J => dual_lack S₀ _ J, factor_le (by norm_num) fun i => norm_dual S₀ _,
      reads_blind (fun _ => rfl) (fun _ _ _ _ => rfl) _ _⟩

end LowerBounds.Reject.Rests.Witness
