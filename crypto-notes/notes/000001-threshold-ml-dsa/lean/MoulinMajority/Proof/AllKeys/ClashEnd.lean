import MoulinMajority.Proof.AllKeys.ClashEndWin
open Common.Hop Moulin.Proof.Box
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.OneKey (omega0 lookup_put)
open scoped ENNReal
variable {C : Caps} {g : (z : Ora) → z.Ans}

theorem planted_add (F G : Plants → ℝ≥0∞) : planted C (fun w => F w + G w) = planted C F + planted C G := by
  unfold planted
  simp only [nest_add]
theorem planted_sum {ι : Type} (s : Finset ι) (F : ι → Plants → ℝ≥0∞) :
    planted C (fun w => ∑ i ∈ s, F i w) = ∑ i ∈ s, planted C (F i) := by
  unfold planted
  simp only [nest_sum]
theorem inv_start (w : Plants) : Inv C g w ([], []) := ⟨Nat.zero_le _, nofun, fun _ _ h => by simp at h⟩
theorem finL_le {last : Box.Output → List KeyState → X Bool} {fin : Bool → Hop.Seen Ora.Ans → Prop} {a : Box.Output} {s : Logged}
    {E : Prop} (h : LeavesL g (fun r => fin r.1 r.2 → E) (last a s.1) s.2) : finL g last fin a s ≤ if E then 1 else 0 := by
  split_ifs with hE
  · exact PMF.coe_le_one _ _
  · unfold finL
    refine le_of_eq ((PMF.apply_eq_zero_iff _ _).2 fun ht => ?_)
    rw [fixed_map, PMF.support_map] at ht
    obtain ⟨r, hr, e⟩ := ht
    exact hE (h r hr (of_decide_eq_true e))

theorem fixed_pairDraw (same : Bool) : fixed g (pairDraw same) true =
    avg lateLaw fun x => avg lateLaw fun y => fixed g (pairTest same x (if same then x else y)) true := by
  show (lateLaw.bind fun x => lateLaw.bind fun y => fixed g (pairTest same x (if same then x else y))) true = _
  simp only [PMF.bind_apply]; rfl
theorem planted_testAt {i j : ℕ} (hi : i < C.keys) (hj : j < C.keys) :
    planted C (testAt g i j) = fixed g (pairDraw (decide (i = j))) true := by
  rw [fixed_pairDraw]
  by_cases e : i = j
  · subst e
    have : testAt g i i = atOne (fun x => fixed g (pairTest true x x) true) i := funext fun w => by simp [testAt]
    rw [this, planted_one C i hi]
    simp only [decide_true, if_true, avg_const']
  · have : testAt g i j = atTwo (fun x y => fixed g (pairTest false x y) true) i j := funext fun w => by simp [testAt, e]
    rw [this, planted_pair C i j e hi hj]
    simp only [e, decide_false, Bool.false_eq_true, if_false]
theorem pickPair_sum (K : ℕ) : ∑ i ∈ range K, ∑ j ∈ range K, fixed g (pairDraw (decide (i = j))) true ≤
    (K ^ 2 : ℝ≥0∞) * fixed g (pickPair K) true := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have : NeZero K := ⟨Nat.pos_iff_ne_zero.1 hK⟩
  have e : fixed g (pickPair K) true = ∑ ij : Fin K × Fin K, ((K : ℝ≥0∞) * K)⁻¹ * fixed g (pairDraw (decide (ij.1 = ij.2))) true := by
    rw [pickPair, dif_pos hK]
    show ((unif (Fin K × Fin K)).bind fun ij => fixed g (pairDraw (decide (ij.1 = ij.2)))) true = _
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [e, Finset.mul_sum]
  have c : (K ^ 2 : ℝ≥0∞) * ((K : ℝ≥0∞) * K)⁻¹ = 1 := by
    rw [sq]; exact ENNReal.mul_inv_cancel (by simp [hK.ne']) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top K) (ENNReal.natCast_ne_top K))
  simp only [← mul_assoc, c, one_mul]
  rw [Fintype.sum_prod_type]
  refine le_of_eq ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range K, fixed g (pairDraw (decide (i = j))) true) K]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => fixed g (pairDraw (decide ((i : ℕ) = j))) true) K]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.val_inj]

theorem sum_testAt_ge {w : Plants} {K : ℕ} (h : ∃ i < K, ∃ j < K, testAt g i j w = 1) :
    (1 : ℝ≥0∞) ≤ ∑ i ∈ range K, ∑ j ∈ range K, testAt g i j w := by
  obtain ⟨i, hi, j, hj, e⟩ := h
  calc (1 : ℝ≥0∞) = testAt g i j w := e.symm
    _ ≤ ∑ j ∈ range K, testAt g i j w :=
      Finset.single_le_sum (f := fun j => testAt g i j w) (fun _ _ => by positivity) (mem_range.2 hj)
    _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j ∈ range K, testAt g i j w) (fun _ _ => by positivity) (mem_range.2 hi)
theorem clash_end : ClashEnd := by
  intro C g B
  rw [val_planted]
  refine le_trans (planted_le_on C (G := fun w => ∑ i ∈ range C.keys, ∑ j ∈ range C.keys, testAt g i j w) fun w hw => ?_) ?_
  · refine le_trans (val_le_inv _ (Inv C g w) (fun x s h => inv_keep hw x s h)
      (fin' := fun _ _ => ∑ i ∈ range C.keys, ∑ j ∈ range C.keys, testAt g i j w) (fun a s h => ?_) (B ()) _ (inv_start w))
      (le_of_eq (val_const _ _ _ _))
    refine le_trans (finL_le (E := ∃ i < C.keys, ∃ j < C.keys, testAt g i j w = 1)
      (leavesL_imp (clash_leaves a h) fun r hr hf => hr hf.1 hf.2)) ?_
    split_ifs with hE
    · exact sum_testAt_ge hE
    · positivity
  · rw [planted_sum]; simp only [planted_sum]
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => planted_testAt (mem_range.1 hi) (mem_range.1 hj)]
    exact pickPair_sum C.keys
end MoulinMajority.AllKeys
