import RobustTables.Proof.Luck.Base

/-! # (Z1): false points pass fresh weights with a small chance -/
noncomputable section
namespace RobustTables.Luck.Lane
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal

/-- A function that moves by a multiple of a value other than zero along one direction is seldom zero. -/
theorem mean_zero_le {K ι : Type} [Field K] [Fintype K] [Fintype ι] [DecidableEq ι] (φ : (ι → K) → K) (e : ι → K) (a : K) (ha : a ≠ 0)
    (h : ∀ w c, φ (c • e + w) = φ w + c * a) : mean (unif (ι → K)) (fun w => ind (φ w = 0)) ≤ 1 / Fintype.card K := by
  have e1 : mean (unif (ι → K)) (fun w => ind (φ w = 0)) = mean (unif K) fun c => mean (unif (ι → K)) fun w => ind (φ w + c * a = 0) := by
    rw [← mean_const (unif K) (mean (unif (ι → K)) fun w => ind (φ w = 0))]
    refine mean_congr _ fun c _ => ?_
    rw [← mean_unif_equiv (Equiv.addLeft (c • e)) fun w => ind (φ w = 0)]
    exact mean_congr _ fun w _ => by rw [Equiv.coe_addLeft, h]
  rw [e1, mean_comm]
  refine mean_le _ fun w _ => ?_
  refine le_trans (mean_ind_mono _ (E' := fun c => c ∈ ({-φ w / a} : Set K)) fun c _ hc => ?_) ?_
  · rw [Set.mem_singleton_iff, eq_div_iff ha]; linear_combination hc
  · simpa using mean_unif_set ({-φ w / a} : Set K) 1 (by simp)

variable {p : Profile} {X : Firm p}
/-- The test of a run of (Z1) on the claimed points `z` and the true points `y`. -/
def Same (second : Bool) (χ : Vec 5 X.F) (z y : Vec 5 Fq) : Prop :=
  if second then laneSums χ z = laneSums χ y else ∑ t, χ t * X.emb (z t) = ∑ t, χ t * X.emb (y t)
theorem same_rare (hT : p.f < p.T) (second : Bool) {z y : Vec 5 Fq} (hne : z ≠ y) :
    mean (unif (Vec 5 X.F)) (fun χ => ind (Same second χ z y)) ≤ 1 / Fintype.card X.F := by
  have : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have ha : X.emb (z i) - X.emb (y i) ≠ 0 := sub_ne_zero.2 fun e => hi (X.emb.injective e)
  cases second with
  | false =>
    refine le_trans (mean_ind_mono _ fun χ _ h => ?_)
      (mean_zero_le (fun χ : Vec 5 X.F => ∑ t, χ t * (X.emb (z t) - X.emb (y t))) (Pi.single i 1) _ ha fun w c => ?_)
    · simp only [Same, Bool.false_eq_true, if_false] at h
      simp only [mul_sub, sum_sub_distrib, h, sub_self]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
      rw [add_comm, add_right_inj]
      rw [sum_eq_single i (fun t _ ht => by simp [Pi.single_eq_of_ne ht]) (by simp)]; simp
  | true =>
    have hk : 0 < p.T - p.f := by omega
    let s : Fin (p.T - p.f) := ⟨i.val % (p.T - p.f), Nat.mod_lt _ hk⟩
    let b (t : Fin (5 * 256)) : Fin (5 * 256) := ⟨t.val / (p.T - p.f), (Nat.div_le_self _ _).trans_lt t.2⟩
    refine le_trans (mean_ind_mono _ fun χ _ h => ?_)
      (mean_zero_le (fun χ : Vec 5 X.F => ∑ t with t.val % (p.T - p.f) = s.val, χ (b t) * (X.emb (z t) - X.emb (y t))) (Pi.single (b i) 1) _ ha fun w c => ?_)
    · simp only [Same, if_true] at h
      have := congrFun h s
      simp only [laneSums] at this
      simp only [mul_sub, sum_sub_distrib]
      exact sub_eq_zero.2 this
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
      rw [add_comm, add_right_inj]
      rw [sum_eq_single i (fun t ht hti => ?_) (by simp [s])]
      · simp
      · have : b t ≠ b i := fun e => hti (Fin.ext (by
          have e1 : t.val / (p.T - p.f) = i.val / (p.T - p.f) := congrArg Fin.val e
          have e2 : t.val % (p.T - p.f) = i.val % (p.T - p.f) := (mem_filter.1 ht).2
          rw [← Nat.div_add_mod t.val (p.T - p.f), e1, e2, Nat.div_add_mod]))
        simp [Pi.single_eq_of_ne this]
/-- One of at most `n` false vectors passes. -/
theorem some_rare (hT : p.f < p.T) (second : Bool) (S : Finset p.Party) (z y : p.Party → Vec 5 Fq) {n : ℕ} (hn : #S ≤ n) :
    mean (unif (Vec 5 X.F)) (fun χ => ind (∃ j ∈ S, z j ≠ y j ∧ Same second χ (z j) (y j))) ≤ n / Fintype.card X.F := by
  refine (mean_ind_exists_le S _ fun j χ => z j ≠ y j ∧ Same second χ (z j) (y j)).trans ((sum_le_card_nsmul _ _ (1 / Fintype.card X.F : ℝ≥0∞) fun j _ => ?_).trans ?_)
  · by_cases h : z j = y j
    · simp [h, ind_neg]
    · exact (mean_ind_mono _ fun χ _ e => e.2).trans (same_rare hT second h)
  · rw [nsmul_eq_mul, mul_one_div]; gcongr

end RobustTables.Luck.Lane
