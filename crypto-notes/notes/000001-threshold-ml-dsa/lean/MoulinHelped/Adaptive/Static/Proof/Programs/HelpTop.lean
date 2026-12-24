-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.HelpTop`.
import MoulinHelped.Adaptive.Static.Proof.Programs.HelpKeep
open Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable {r : Row} {y : Vals} {g o : ℕ → Fp} {Fr : Bool → ℕ → Prop} {base : Dealt}

def drawM (y : Vals) (v : Dealt) : SpaceM :=
  (digitsAt v, fun c => ⟨qmNat y v c, by unfold qmNat; simp only [bitNat_eq]; exact bitsum_lt _ 20⟩,
    fun k => v true (21 + k), fun k => v true k)
theorem want3_draw (v : Dealt) {j : ℕ} (hj : j < 5632) : digit3 (v true (33 + j)) = want3 (drawM y v) j := by
  have e : want9 (drawM y v) (j / 2) = (digit9 v (j / 2)).val := by
    unfold want9 drawM digitsAt
    split_ifs with h
    · rw [nth, dif_pos (show j / 2 < 5 * 256 by omega)]
    · rw [nth, dif_pos (show j / 2 - 1280 < 6 * 256 by omega)]
      simp only [show 1280 + (j / 2 - 1280) = j / 2 by omega]
  have h0 := (digit3 (v true (33 + 2 * (j / 2)))).2; have h1 := (digit3 (v true (33 + (2 * (j / 2) + 1)))).2
  refine Fin.ext ?_
  rw [want3, e, Fin.val_ofNat]
  simp only [digit9]
  split_ifs with h
  · rw [show 2 * (j / 2) = j by omega] at h0 h1 ⊢; omega
  · rw [show 2 * (j / 2) + 1 = j by omega] at h1 ⊢; omega
theorem fibM_unique {x : Fresh} {b b' : SpaceM} (h : FibM r y g o Fr base x b) (h' : FibM r y g o Fr base x b') :
    b = b' := by
  obtain ⟨-, -, hB, hu, hω, hT⟩ := h
  obtain ⟨-, -, hB', hu', hω', hT'⟩ := h'
  refine Prod.ext ?_ (Prod.ext (funext fun c => Fin.ext ?_) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)))
  · rw [← digitsAt_of hT, digitsAt_of hT']
  · rw [← qmNat_of hB c, qmNat_of hB' c]
  · rw [← hω k k.isLt, hω' k k.isLt]
  · rw [← hu k k.isLt, hu' k k.isLt]
theorem cand_need {v : Dealt} (hg : ∀ c < 6, g c = if candAt y v c < P then 1 else 0)
    (ho : 2 ≤ (foundOf g).length → ∀ i < 2, o i = testX r (keyAt y v) i + (candAt y v ((foundOf g).getD i 0) : Fp))
    (h2 : 2 ≤ (foundOf g).length) {i : ℕ} (hi : i < 2) : candAt y v ((foundOf g).getD i 0) = needM r o (keyAt y v) i := by
  have hmem : (foundOf g).getD i 0 ∈ foundOf g := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hlt : candAt y v ((foundOf g).getD i 0) < P := by
    have := hg _ (foundOf_lt _ hmem)
    rw [found_one hmem] at this
    by_contra hn; rw [if_neg hn] at this; exact one_ne_zero this
  unfold needM
  rw [ho h2 i hi, add_sub_cancel_left, ZMod.val_natCast_of_lt hlt]
theorem fibM_drawM {x : Fresh} (hx : Rooted y (mergeWith Fr base x) ∧ CondMake r y (mergeWith Fr base x) g o) :
    FibM r y g o Fr base x (drawM y (mergeWith Fr base x)) := by
  obtain ⟨hR, hg, ho, hc3⟩ := hx
  refine ⟨hR, ⟨hg, ho, hc3⟩, fun n w hw => ?_, fun k hk => rfl, fun k hk => rfl, fun j hj => want3_draw _ hj⟩
  unfold wantM at hw
  by_cases h2 : n < 30720
  · rw [dif_pos h2] at hw; cases hw
    have hc : n / 20 < 1536 := by omega
    have := testBit_of_bitsum 20 (fun j => bitM y (mergeWith Fr base x) (20 * (n / 20) + j))
      (qmNat y (mergeWith Fr base x) (n / 20)) (by unfold qmNat; simp only [bitNat_eq]) (n % 20) (by omega)
    rw [show 20 * (n / 20) + n % 20 = n by omega] at this
    exact this
  rw [dif_neg h2] at hw
  have gate : ∀ i < 2, n < 30984 → 2 ≤ (foundOf g).length → (foundOf g).getD i 0 = (n - 30720) / 44 →
      bitM y (mergeWith Fr base x) n = (needM r o (keyOf (drawM y (mergeWith Fr base x)).1) i).testBit ((n - 30720) % 44) := by
    intro i hi hn h2' hc
    have e := cand_need hg ho h2' hi
    rw [hc] at e
    have := testBit_of_bitsum 44 (fun l => bitM y (mergeWith Fr base x) (30720 + 44 * ((n - 30720) / 44) + l))
      (candAt y (mergeWith Fr base x) ((n - 30720) / 44)) (candAt_bits _ _).symm ((n - 30720) % 44) (by omega)
    rw [show 30720 + 44 * ((n - 30720) / 44) + (n - 30720) % 44 = n by omega, e] at this
    exact this
  by_cases h3 : n < 30984 ∧ 2 ≤ (foundOf g).length ∧ (foundOf g).getD 0 0 = (n - 30720) / 44
  · rw [if_pos h3] at hw; cases hw; exact gate 0 (by norm_num) h3.1 h3.2.1 h3.2.2
  rw [if_neg h3] at hw
  by_cases h4 : n < 30984 ∧ 2 ≤ (foundOf g).length ∧ (foundOf g).getD 1 0 = (n - 30720) / 44
  · rw [if_pos h4] at hw; cases hw; exact gate 1 (by norm_num) h4.1 h4.2.1 h4.2.2
  rw [if_neg h4] at hw; cases hw
end MoulinHelped.Adaptive.Prog
