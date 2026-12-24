-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.HelpFib`.
import MoulinMajority.Adaptive.Static.Proof.Programs.HelpDefs
import MoulinMajority.Adaptive.Static.Proof.Programs.LawBBits
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable {r : Row} {y : Vals} {g o : ℕ → Moulin.Fp}

theorem bitNat_eq (v : Dealt) (i : ℕ) : bitNat y v i = (bitM y v i).toNat := by
  show (if read v (signsOf y i) = 1 then 1 else 0) = _
  by_cases h : read v (signsOf y i) = 1 <;> simp [bitM, h]
theorem want9_lt (b : SpaceM) (i : ℕ) : want9 b i < 9 := by unfold want9; split_ifs <;> exact Fin.is_lt _
theorem digit9_of {v : Dealt} {b : SpaceM} (hT : ∀ j < 5632, digit3 (v true (33 + j)) = want3 b j) {i : ℕ} (hi : i < 2816) :
    (digit9 v i).val = want9 b i := by
  have := want9_lt b i
  simp only [digit9, hT _ (show 2 * i < 5632 by omega), hT _ (show 2 * i + 1 < 5632 by omega), want3, Fin.val_ofNat,
    show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
    if_true, one_ne_zero, if_false]
  omega
theorem digitsAt_of {v : Dealt} {b : SpaceM} (hT : ∀ j < 5632, digit3 (v true (33 + j)) = want3 b j) : digitsAt v = b.1 := by
  refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_)
  · have := i.2
    refine (digit9_of hT (by omega)).trans ?_
    rw [want9, if_pos (by omega), nth, dif_pos i.2]
  · have := i.2
    refine (digit9_of hT (by omega)).trans ?_
    rw [want9, if_neg (by omega), Nat.add_sub_cancel_left, nth, dif_pos i.2]
theorem keyAt_of {v : Dealt} {b : SpaceM} (hT : ∀ j < 5632, digit3 (v true (33 + j)) = want3 b j) :
    keyAt y v = keyOf b.1 := by rw [keyAt, digitsAt_of hT]
theorem qmNat_of {v : Dealt} {b : SpaceM} (hB : ∀ n w, wantM r g o b n = some w → bitM y v n = w) (c : Fin 1536) :
    qmNat y v c = (b.2.1 c).val := by
  unfold qmNat
  rw [← bitsum_testBit 20 _ (b.2.1 c).isLt]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [bitNat_eq, hB (20 * c + j) _ ?_]
  unfold wantM
  rw [dif_pos (by omega)]
  have e1 : (20 * (c : ℕ) + j) / 20 = c := by omega
  have e2 : (20 * (c : ℕ) + j) % 20 = j := by omega
  simp only [e1, e2]
theorem candAt_bits (v : Dealt) (c : ℕ) : candAt y v c = ∑ l ∈ range 44, 2 ^ l * (bitM y v (30720 + 44 * c + l)).toNat := by
  unfold candAt
  refine sum_congr rfl fun l _ => ?_
  rw [bitNat_eq]
theorem foundOf_lt : ∀ c ∈ foundOf g, c < 6 := fun c hc => by
  simp [foundOf] at hc; exact hc.1
theorem foundOf_nodup : (foundOf g).Nodup := (List.nodup_range).filter _
theorem found_ne (h2 : 2 ≤ (foundOf g).length) : (foundOf g).getD 0 0 ≠ (foundOf g).getD 1 0 := by
  intro e
  have := List.Nodup.getElem_inj_iff (foundOf_nodup (g := g)) (i := 0) (j := 1) (hi := by omega) (hj := by omega)
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
  exact absurd (this.1 e) (by norm_num)
theorem cand_of {v : Dealt} {b : SpaceM} (hB : ∀ n w, wantM r g o b n = some w → bitM y v n = w)
    (h2 : 2 ≤ (foundOf g).length) {i : ℕ} (hi : i < 2) :
    candAt y v ((foundOf g).getD i 0) = needM r o (keyOf b.1) i := by
  have hc : (foundOf g).getD i 0 < 6 :=
    foundOf_lt _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have hv : needM r o (keyOf b.1) i < 2 ^ 44 := lt_of_lt_of_le (ZMod.val_lt _) (by norm_num)
  rw [candAt_bits, ← bitsum_testBit 44 _ hv]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.1 hl
  rw [hB (30720 + 44 * (foundOf g).getD i 0 + l) _ ?_]
  unfold wantM
  rw [dif_neg (by omega)]
  have e1 : (30720 + 44 * (foundOf g).getD i 0 + l - 30720) / 44 = (foundOf g).getD i 0 := by omega
  have e2 : (30720 + 44 * (foundOf g).getD i 0 + l - 30720) % 44 = l := by omega
  simp only [e1, e2]
  interval_cases i
  · rw [if_pos ⟨by omega, h2, rfl⟩]
  · rw [if_neg fun h => found_ne h2 h.2.2, if_pos ⟨by omega, h2, rfl⟩]
end MoulinMajority.Adaptive.Prog
