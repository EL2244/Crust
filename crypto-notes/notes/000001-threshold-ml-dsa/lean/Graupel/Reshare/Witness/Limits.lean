import Graupel.Proof.RangeWit
import Graupel.Reshare.Proof.Honest
import Graupel.Reshare.Witness.LimitsSpec
/-! # Graupel's resharing: proofs of the controls on the test of the lists -/
noncomputable section
namespace Graupel.Reshare.Limits
open Classical Finset Polynomial Graupel.Reshare.Range Graupel.Reshare.ZeroRows Graupel.Proof Graupel.Proof.Bind
open scoped ENNReal

theorem spreadNeeded : SpreadNeeded :=
  have ⟨_, good, _, one⟩ := noSpread
  ⟨2, _, 0, _, errors, _, blinds, fits.1, good, fun r => (norm_errors r).le, one 0⟩

/-- Fewer than t points lie on a polynomial of degree below t with any value at 0. -/
theorem shares_few {K : Type} [CommRing K] (hu : ∀ i ≤ 128, ∀ j ≤ 128, i ≠ j → IsUnit (((i : ℕ) : K) - (j : ℕ)))
    {t : ℕ} {H : Finset ℕ} (hH : H ⊆ Icc 1 128) (few : #H < t) (f : ℕ → K) (a : K) : Shares t H f a := by
  have h0 : 0 ∉ H := fun h => by simpa using hH h
  set S := insert 0 H with hS
  have le : ∀ i ∈ S, i ≤ 128 := fun i hi => by
    rcases mem_insert.1 hi with rfl | hi
    · omega
    · exact (mem_Icc.1 (hH hi)).2
  let g (j : ℕ) : K := if j = 0 then a else f j
  have ev : ∀ i ∈ S, (∑ j ∈ S, node K S j * C (g j)).eval (i : K) = g i := fun i hi => by
    simp only [eval_finsetSum, eval_mul, eval_C]
    rw [sum_eq_single_of_mem i hi fun j _ hj => ?_, node, eval_prod, prod_eq_one fun k hk => ?_, one_mul]
    · rw [eval_mul, eval_sub, eval_X, eval_C, eval_C]
      exact Ring.mul_inverse_cancel _ (hu i (le i hi) k (le k (mem_of_mem_erase hk)) (ne_of_mem_erase hk).symm)
    · rw [node, eval_prod, prod_eq_zero (mem_erase.2 ⟨hj.symm, hi⟩) (by simp), zero_mul]
  have deg : (∑ j ∈ S, node K S j * C (g j)).natDegree ≤ #S - 1 :=
    natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_mul_C_le ..).trans (node_degree S hj)
  have cS : #S = #H + 1 := card_insert_of_notMem h0
  refine ⟨∑ j ∈ S, node K S j * C (g j), by omega, by simpa [g] using ev 0 (mem_insert_self ..), fun i hi => ?_⟩
  rw [ev i (mem_insert_of_mem hi)]
  exact if_neg fun e : i = 0 => h0 (e ▸ hi)
theorem unitZ : ∀ i ≤ 128, ∀ j ≤ 128, i ≠ j → IsUnit (((i : ℕ) : ZMod Q) - (j : ℕ)) := fun i hi j hj hij => by
  simpa using rough_Q6.isUnit (u := (i : ℤ) - j) (by omega) (by rw [abs_le]; omega)
theorem unitR : ∀ i ≤ 128, ∀ j ≤ 128, i ≠ j → IsUnit (((i : ℕ) : RQ) - (j : ℕ)) := fun i hi j hj hij => by
  simpa using (unitZ i hi j hj hij).map scalar
theorem belowThreshold : BelowThreshold := fun _ _ hH few _ _ F _ =>
  ⟨fun _ _ => ⟨0, under_zero (by norm_num), shares_few unitZ hH few _ _⟩, shares_few unitR hH few F⟩

theorem through_points {T : ℕ} (two : 2 ≤ T) (le : T ≤ 128) (a : ZQ) :
    ∑ j ∈ ({j | j.val < T} : Finset Party), basis point {j | j.val < T} a j * point j = a := by
  have inj : Function.Injective fun i : Party => i.val + 1 := fun _ _ c => Fin.ext (Nat.succ_injective c)
  set S : Finset Party := {j | j.val < T}
  have card : #(S.image fun i => i.val + 1) = T := by
    rw [card_image_of_injective _ inj, Fin.card_filter_val_lt]; omega
  have top : ∀ i ∈ S.image fun i => i.val + 1, i ≤ 128 := fun i m => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 m
    exact j.2
  have := interpolate (K := ZQ) (S.image fun i => i.val + 1) (fun i hi j hj => unitZ i (top i hi) j (top j hj)) X
    (natDegree_X_le.trans_lt (by omega)) a
  rw [sum_image fun _ _ _ _ h => inj h, eval_X] at this
  refine Eq.trans (sum_congr rfl fun j _ => ?_) this
  rw [eval_X, node, ← image_erase inj, eval_prod, prod_image fun _ _ _ _ h => inj h]
  simp only [basis, point, eval_mul, eval_sub, eval_X, eval_C]
theorem ownTest : OwnTest := fun T N i v two le => by
  obtain ⟨u, hu⟩ : IsUnit (point i) := by simpa [point] using unitZ (i.val + 1) i.2 0 (by omega) (by omega)
  have line (a : ZQ) : ∑ j ∈ ({j | j.val < T} : Finset Party), basis point {j | j.val < T} a j • (point j * ↑u⁻¹) • v =
      (a * ↑u⁻¹) • v := by
    simp only [smul_smul, ← mul_assoc, ← sum_smul, ← sum_mul, through_points two le]
  refine ⟨fun j => (point j * ↑u⁻¹) • v, by simp [← hu], fun k _ => (line _).symm, fun s => ?_⟩
  simp only [line]; simp

theorem noBlinds : NoBlinds := fun t H key c1 e F he hF =>
  honestPass t H key c1 e F _ (fun _ => 0) he hF fun _ => by
    obtain ⟨p, hp, -⟩ := hF
    exact ⟨⟨0, by simp; omega, by simp, by simp⟩, under_zero (by norm_num)⟩

theorem two_half : ((2 : ℕ) : ZMod Q) * ((Q / 2 : ℕ) : ZMod Q) = -((1 : ℕ) : ZMod Q) := near_mul (by decide +kernel)
theorem one_test : (1 / 2 : ℝ≥0∞) ≤ Range.chance (weights 1) (Range.Passes halfway (128 * halfway 0)) := by
  have h := one_class two_half (Under (2 ^ 85)) (fun t ht => under_iff.2 ⟨-(t * (1 : ℕ)), by
    rw [abs_neg, Nat.cast_one, mul_one]; exact lt_of_le_of_lt ht (by norm_num), by push_cast; ring⟩) (by norm_num)
  rw [chance_class 2 128 (by decide +kernel)] at h
  refine le_trans (le_of_eq ?_) h
  rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
theorem notSmall : NotSmall := by
  refine ⟨⟨2, by norm_num, by norm_num, fun k => ?_⟩, ?_, ?_⟩
  · rw [halfway, two_half]; exact under_iff.2 ⟨-1, by norm_num, by simp⟩
  · rw [halfway, under_nat]; decide +kernel
  · have := chance_each 40 (fun _ => weights 1) fun _ => Range.Passes halfway (128 * halfway 0)
    rw [prod_const, card_univ, Fintype.card_fin] at this
    exact (pow_le_pow_left₀ (by simp) one_test 40).trans this.ge
end Graupel.Reshare.Limits
