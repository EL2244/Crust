import Ml87.Glaze.JointTest.Proof.SteerRare
import Ml87.Glaze.Common.Tools.EntropyClash
import Ml87.Glaze.Common.Tools.Ring
-- A copy of `Glaze.Game.Proof.Untested.Apart` at the constants of ML-DSA-87.
/-! # Sums of cells that lie half the range apart have no candidate in common -/
noncomputable section
namespace Glaze.Game.Untested.Proof.Apart
open Common Common.KeyOnly Common.Slots Common.Entropy Function Classical JointTest JointTest.Proof
open Finset hiding image
open scoped ENNReal

abbrev Offset := ZMod 512 × Fin 8
theorem ev_first (o : Offset) (i : Fin 256) : ev (rt i) (elt (modq (offsetVec o)) 0) = rt i ^ o.1.val := by
  have l : o.1.val < 512 := ZMod.val_lt _
  simp only [ev, elt, modq, offsetVec, Negacyclic.divNat_pair, Negacyclic.modNat_pair, if_true]
  by_cases h : o.1.val < 256
  · rw [sum_eq_single ⟨_, h⟩ (fun b _ ne => ?_) (by simp)]
    · simp
    · rw [if_neg fun e => ne (Fin.ext (by simp only; omega)), if_neg (by omega)]; simp
  · rw [sum_eq_single (⟨o.1.val - 256, by omega⟩ : Fin 256) (fun b _ ne => ?_) (by simp)]
    · rw [if_neg (by simp only; omega), if_pos (by simp only; omega)]
      conv_rhs => rw [show o.1.val = 256 + (o.1.val - 256) by omega, pow_add, rt_pow]
      simp
    · rw [if_neg (by omega), if_neg fun e => ne (Fin.ext (by simp only; omega))]; simp
theorem ev_second (o : Offset) (i : Fin 256) : ev (rt i) (elt (modq (offsetVec o)) 1) = rt i ^ o.2.val := by
  simp only [ev, elt, modq, offsetVec, Negacyclic.divNat_pair, Negacyclic.modNat_pair, one_ne_zero, if_false, true_and]
  rw [sum_eq_single (⟨o.2.val, by omega⟩ : Fin 256) (fun b _ ne => ?_) (by simp)]
  · simp
  · rw [if_neg fun e => ne (Fin.ext e)]; simp
theorem rt_primitive (i : Fin 256) : IsPrimitiveRoot (rt i) 512 :=
  (zeta_order ▸ IsPrimitiveRoot.orderOf (1753 : Fq)).pow_of_coprime _
    (Nat.Coprime.pow_right 9 (Nat.coprime_two_right.2 (odd_two_mul_add_one _)))
/-- The difference of two offsets. -/
def gap (o o' : Offset) : Vec 7 Fq := modq (offsetVec o') - modq (offsetVec o)
theorem zeros_gap {o o' : Offset} (ne : o ≠ o') : zeros (gap o o') = ∅ := by
  refine filter_eq_empty_iff.2 fun i _ h => ne (Prod.ext ?_ ?_)
  · have := (ev_sub _ (elt (modq (offsetVec o')) 0) (elt (modq (offsetVec o)) 0)).symm.trans (h 0)
    rw [ev_first, ev_first, sub_eq_zero] at this
    exact ZMod.val_injective _ ((rt_primitive i).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) this).symm
  · have := (ev_sub _ (elt (modq (offsetVec o')) 1) (elt (modq (offsetVec o)) 1)).symm.trans (h 1)
    rw [ev_second, ev_second, sub_eq_zero] at this
    exact Fin.ext ((rt_primitive i).pow_inj (by omega) (by omega) this).symm
/-- The value lies near half the modulus. -/
def Mid (v : Fq) : Prop := ∃ z : ℤ, |z| ≤ 600000 ∧ 4190208 + v = z
theorem not_mid : ¬ Mid 0 := by
  rintro ⟨z, hz, e⟩
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub 4190208 z 8380417).1 (by simpa using e)
  rw [abs_le] at hz
  omega
theorem mid_image {v : Vec 7 Fq} (hv : zeros v = ∅) (Q : Finset (Fin (8 * 256))) :
    mean (unif Mat) (fun A => ind (∀ i ∈ Q, Mid (A.app v i))) ≤ (1 / 4) ^ #Q := by
  choose B hB using reach v
  calc _ = mean (unif (Vec 8 Fq)) fun x => mean (unif Mat) fun A => ind (∀ i ∈ Q, Mid (Mat.app (A + B x) v i)) := by
        rw [← mean_const (unif (Vec 8 Fq)) (mean (unif Mat) _)]
        exact mean_congr _ fun x _ => (mean_unif_equiv (Equiv.addRight (B x)) fun A : Mat => ind (∀ i ∈ Q, Mid (A.app v i))).symm
    _ ≤ _ := by
      rw [mean_comm]
      refine mean_le _ fun A _ => ?_
      have h := each_events (fun _ : Fin (8 * 256) => unif Fq) Q
        (fun _ k x => ∃ z : ℤ, |z| ≤ 600000 ∧ 4190208 + A.app v k + x = z) (1 / 4) (fun _ _ _ => rfl) fun _ k => window _
      rw [← unif_pi] at h
      refine le_trans (mean_mono _ fun x _ => ind_mono fun hs k hk => ?_) h
      obtain ⟨z, hz, e⟩ := hs k hk
      exact ⟨z, hz, by rw [← e, add_app, Pi.add_apply, hB x k (by simp [hv]), add_assoc]⟩
/-- The places that neither of two choices moves. -/
def still (e : Fin 6 ⊕ Fin 6 → Fin (8 * 256)) : Finset (Fin (8 * 256)) := (univ.image e)ᶜ
theorem card_still (e) : 1524 ≤ #(still e) := by
  have : #(univ.image e) ≤ 12 := card_image_le.trans (by simp)
  rw [still, card_compl, Fintype.card_fin]; omega
/-- Two offsets take the image by half the modulus at all but twelve places. -/
def Folds (A : Mat) : Prop := ∃ u : (Offset × Offset) × (Fin 6 ⊕ Fin 6 → Fin (8 * 256)), ∀ i ∈ still u.2, Mid (A.app (gap u.1.1 u.1.2) i)
theorem folds_rare : mean (unif Mat) (fun A => ind (Folds A)) ≤ 1 / 2 ^ 2000 := by
  refine (union_le _ _ (ε := (1 / 4) ^ 1524) fun u => ?_).trans ?_
  · by_cases e : u.1.1 = u.1.2
    · obtain ⟨i, hi⟩ := card_pos.1 (lt_of_lt_of_le (by norm_num) (card_still u.2))
      refine mean_le _ fun A _ => (ind_neg fun h => not_mid ?_).trans_le zero_le
      have := h i hi
      rwa [gap, e, sub_self, app_zero] at this
    · exact (mid_image (zeros_gap e) _).trans (pow_le_pow_of_le_one zero_le (by norm_num) (card_still _))
  · have h := nat_div_le (a := 4096 * 4096 * 2048 ^ 12) (b := 4 ^ 1524) (c := 2 ^ 2000) (pow_ne_zero _ (by decide))
      (pow_ne_zero _ (by decide)) (by decide +kernel)
    rw [Nat.cast_pow 4, Nat.cast_pow 2] at h
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod, Nat.card_fun, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_fin,
      one_div (4 : ℝ≥0∞), ← ENNReal.inv_pow, ← div_eq_mul_inv]
    exact h
theorem apart (R : Rules) (k : Public) (h : ¬ Folds k.1.2) {δ : Pad 11} (hδ : ∀ i, (δ i).val = 1024) (x : Pad 11) (j j') :
    R.high k x j ≠ R.high k (x + δ) j' := fun e => by
  set x' : Pad 11 := x + δ
  refine h ⟨⟨(R.offset k x, R.offset k x'), Sum.elim (R.near k x) (R.near k x')⟩, fun i hi => ?_⟩
  have out : (∀ n, R.near k x n ≠ i) ∧ ∀ n, R.near k x' n ≠ i := by simpa [still] using hi
  have m : R.move k x j i = 0 := by rw [Rules.move, if_neg fun ⟨n, e, _⟩ => out.1 n e]
  have m' : R.move k x' j' i = 0 := by rw [Rules.move, if_neg fun ⟨n, e, _⟩ => out.2 n e]
  have := congrFun e i
  simp only [Rules.high, m, m', Int.cast_zero, add_zero, highBits_form] at this
  obtain ⟨z, hz, d⟩ := same_high this.symm
  simp only [Rules.point, summed, Pi.add_apply] at d
  have l : (x i).val < 2048 := ZMod.val_lt _
  have v : (x' i).val = ((x i).val + 1024) % 2048 := hδ i ▸ ZMod.val_add _ _
  have q1 : (8380417 : Fq) = 0 := by decide +kernel
  rw [abs_le] at hz
  rw [Mid, gap, app_sub, Pi.sub_apply]
  by_cases c : (x i).val < 1024
  · rw [v, show ((x i).val + 1024) % 2048 = (x i).val + 1024 by omega] at d
    exact ⟨z, abs_le.2 (by omega), by push_cast at d; linear_combination d⟩
  · obtain ⟨t, ht⟩ : ∃ t, (x i).val = t + 1024 := ⟨(x i).val - 1024, by omega⟩
    rw [v, ht, show (t + 1024 + 1024) % 2048 = t by omega] at d
    exact ⟨z - 1, abs_le.2 (by omega), by push_cast at d ⊢; linear_combination d + q1⟩

end Glaze.Game.Untested.Proof.Apart
