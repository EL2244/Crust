import Refine.MoulinMajorityFull.Witness.Top.Spec
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.TopWitness
open Classical Finset Function Shared.Games Moulin.Proof Common MeasureTheory
open scoped ENNReal

theorem big_on (ρ : ℕ) : big.members ρ = if ρ = 0 then univ else ∅ := by
  by_cases h : ρ = 0
  · subst h; ext j; simp [Setup.members, big]
  · rw [if_neg h]; exact eq_empty_of_forall_notMem fun j hj => h (mem_filter.1 hj).2.symm

theorem big_ok : big.Ok := by
  refine ⟨fun j => ⟨by simp [big], by simp only [big]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    have : a.val < b.val := hab
    show a.val + 1 < b.val + 1
    omega
  · rw [big_on]
    split_ifs
    · simp [Setup.f, big]; decide
    · simp
  · rw [big_on]
    split_ifs
    · exact .inr ⟨by simp [big], by rw [card_univ, Fintype.card_fin]; exact le_rfl, by simp [big, Up.most]⟩
    · exact .inl rfl

theorem kitB_ok : kitB.Ok := by
  refine ⟨big_ok, fun j => ?_, fun _ => rfl, fun _ m => ?_⟩
  swap
  · show (List.ofFn m ++ List.replicate 1536 0).length = 1568
    rw [List.length_append, List.length_ofFn, List.length_replicate]
  show j.val + 1 ≤ #(big.members 0)
  rw [big_on, if_pos rfl, card_univ, Fintype.card_fin]
  exact j.isLt

theorem kitB_takes : kitB.Takes := ⟨fun _ => Iff.rfl, fun s => by
  show (List.ofFn s ++ List.replicate 1504 0).length = 1568
  rw [List.length_append, List.length_ofFn, List.length_replicate]⟩

theorem kem2_dec (x : Dig × Coins) : kem2.dec (kem2.gen x.1).2 (kem2.enc (kem2.gen x.1).1 x.2).1 = (kem2.enc (kem2.gen x.1).1 x.2).2 := by
  funext i
  show (List.ofFn x.2 ++ List.replicate 1536 0).getD i.val 0 = x.2 i
  have h1 : i.val < (List.ofFn x.2).length := by rw [List.length_ofFn]; exact i.isLt
  have h2 : i.val < (List.ofFn x.2 ++ List.replicate 1536 0).length := by
    rw [List.length_append]; exact Nat.lt_add_right _ h1
  rw [List.getD_eq_getElem _ _ h2, List.getElem_append_left h1, List.getElem_ofFn]

theorem kem2_fail : kem2.fail = 0 := by
  unfold Kem.fail
  have e : {x : Dig × Coins | kem2.dec (kem2.gen x.1).2 (kem2.enc (kem2.gen x.1).1 x.2).1 ≠ (kem2.enc (kem2.gen x.1).1 x.2).2} = ∅ := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]; exact kem2_dec x
  rw [e]; simp

def diag : {x : Dig × Coins × Coins | x.2.1 = x.2.2} ≃ Dig × Coins where
  toFun x := (x.1.1, x.1.2.1)
  invFun p := ⟨(p.1, p.2, p.2), rfl⟩
  left_inv := by
    rintro ⟨⟨d, c, c'⟩, h⟩
    simp only [Set.mem_setOf_eq] at h
    subst h
    rfl
  right_inv _ := rfl

theorem kem2_clash : kem2.clash ≤ 1 / 2 ^ 255 := by
  unfold Kem.clash
  have e : {x : Dig × Coins × Coins | (kem2.enc (kem2.gen x.1).1 x.2.1).1 = (kem2.enc (kem2.gen x.1).1 x.2.2).1} =
      {x | x.2.1 = x.2.2} := by
    ext x
    show List.ofFn x.2.1 ++ List.replicate 1536 0 = List.ofFn x.2.2 ++ List.replicate 1536 0 ↔ x.2.1 = x.2.2
    rw [List.append_cancel_right_eq, List.ofFn_inj]
  rw [e]
  show ((PMF.uniformOfFintype (Dig × Coins × Coins)).toOuterMeasure {x | x.2.1 = x.2.2}).toReal ≤ _
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  have hc : Fintype.card {x : Dig × Coins × Coins | x.2.1 = x.2.2} = Fintype.card (Dig × Coins) :=
    Fintype.card_congr diag
  rw [hc, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  have hC : (Fintype.card Coins : ℝ) = 2 ^ 256 := by
    rw [show Fintype.card Coins = 256 ^ 32 by simp [Coins]]; norm_num
  have hD : (0 : ℝ) < Fintype.card Dig := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [hC, show (Fintype.card Dig : ℝ) * 2 ^ 256 / (Fintype.card Dig * (2 ^ 256 * 2 ^ 256)) = 1 / 2 ^ 256 by
    field_simp]
  norm_num

theorem caps_big : OnBytes.Caps kitB (sent (2 ^ 52 - 1)) := by
  refine ⟨by simp [big], by simp [big], by simp [big], by simp [big], by simp [sent], by simp [kitB], ?_, by show kem2.fail ≤ _; rw [kem2_fail]; positivity, kem2_clash⟩
  calc #{h | kitB.host h = h} ≤ #(univ : Finset (Party big)) := card_le_card (filter_subset _ _)
    _ ≤ 2 ^ 20 := by rw [card_univ, Fintype.card_fin]; show (3 : ℕ) ≤ 2 ^ 20; norm_num

theorem reach_big : Reach kitB (2 ^ 52 - 1) := by
  simp only [Reach, sent, big]
  norm_num

theorem topMet : TopMet :=
  ⟨fun _ => rfl, fun g => moulin_majority_full.ring.HeldLaws.of_center _ (fun _ _ => rfl) (fun _ => rfl), kitB_ok, kitB_takes, caps_big,
    reach_big⟩
end Refine.MoulinMajorityFull.TopWitness
