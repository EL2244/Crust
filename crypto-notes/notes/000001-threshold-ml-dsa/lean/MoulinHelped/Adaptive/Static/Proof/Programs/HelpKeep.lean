-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.HelpKeep`.
import MoulinHelped.Adaptive.Static.Proof.Programs.HelpFib
import MoulinHelped.Adaptive.Static.Proof.Programs.HelpMove
open Moulin
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Prog
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

variable {r : Row} {y : MoulinMajority.Vals} {g o : ℕ → Fp} {Fr : Bool → ℕ → Prop} {base : Dealt}

theorem found_one {c : ℕ} (hc : c ∈ foundOf g) : g c = 1 := by simp [foundOf] at hc; exact hc.2
theorem fibM_move (hF : (∀ n < 30984, Fr false n) ∧ ∀ n < 5665, Fr true n) {b b' : SpaceM} {x : Fresh}
    (h : FibM r y g o Fr base x b) : FibM r y g o Fr base (moveM r g o b b' x) b' := by
  obtain ⟨hR, ⟨hg, ho, hc3⟩, hB, hu, hω, hT⟩ := h
  have hbit := bitM_moveM (r := r) (g := g) (o := o) (base := base) hF.1 hR b b'
  have hB' : ∀ n w', wantM r g o b' n = some w' → bitM y (mergeWith Fr base (moveM r g o b b' x)) n = w' := by
    intro n w' hw'
    obtain ⟨w, hw⟩ : ∃ w, wantM r g o b n = some w := by
      have := wantM_isSome r g o b b' n
      rw [hw'] at this
      exact Option.isSome_iff_exists.1 (by simpa using this)
    rw [hbit n]
    by_cases hww : w = w'
    · subst hww
      rw [if_neg fun ⟨a, a', h1, h2, h3⟩ => h3 (by rw [hw] at h1; rw [hw'] at h2; cases h1; cases h2; rfl), hB n w hw]
    · rw [if_pos ⟨w, w', hw, hw', hww⟩, hB n w hw]
      revert hww; cases w <;> cases w' <;> decide
  have hR' : Rooted y (mergeWith Fr base (moveM r g o b b' x)) := fun n hn => by
    refine ⟨(hR n hn).1, ?_⟩
    rw [merge_moveM_false hF.1]
    split_ifs <;> simp only [neg_mul_neg, (hR n hn).2]
  have hT' : ∀ j < 5632, digit3 (mergeWith Fr base (moveM r g o b b' x) true (33 + j)) = want3 b' j := fun j hj => by
    rw [merge_moveM_cube (hF.2 _ (by omega)) hj, digit3_move (hc3.ne hj), hT j hj, add_sub_cancel]
  have hc3' : Cubed (mergeWith Fr base (moveM r g o b b' x)) g := fun j hj => by
    rw [merge_moveM_cube (hF.2 _ (by omega)) hj, cube_moves]; exact hc3 j hj
  have hkey := keyAt_of (y := y) hT'
  refine ⟨hR', ⟨fun c hc => ?_, fun h2 i hi => ?_, hc3'⟩, hB', fun k hk => ?_, fun k hk => ?_, hT'⟩
  · by_cases hfc : 2 ≤ (foundOf g).length ∧ ((foundOf g).getD 0 0 = c ∨ (foundOf g).getD 1 0 = c)
    · obtain ⟨h2, hcc⟩ := hfc
      obtain ⟨i, hi, rfl⟩ : ∃ i < 2, (foundOf g).getD i 0 = c := by
        rcases hcc with e | e
        · exact ⟨0, by norm_num, e⟩
        · exact ⟨1, by norm_num, e⟩
      rw [cand_of hB' h2 hi, if_pos (show needM r o (keyOf b'.1) i < P from ZMod.val_lt _)]
      exact found_one (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    · rw [hg c hc]
      have e : candAt y (mergeWith Fr base (moveM r g o b b' x)) c = candAt y (mergeWith Fr base x) c := by
        rw [candAt_bits, candAt_bits]
        refine sum_congr rfl fun l hl => ?_
        rw [hbit, if_neg]
        rintro ⟨w, _, h1, _, _⟩
        have hl' := mem_range.1 hl
        unfold wantM at h1
        rw [dif_neg (by omega)] at h1
        have e1 : (30720 + 44 * c + l - 30720) / 44 = c := by omega
        simp only [e1] at h1
        rw [if_neg fun h => hfc ⟨h.2.1, Or.inl h.2.2⟩, if_neg fun h => hfc ⟨h.2.1, Or.inr h.2.2⟩] at h1
        try cases h1
      rw [e]
  · rw [hkey, cand_of hB' h2 hi, needM, ZMod.natCast_zmod_val]; ring
  · have hk2 : k < 33 := by omega
    rw [merge_moveM_true (hF.2 k (by omega)) hk2, hu k hk]
    unfold shiftM; rw [dif_pos hk]; ring
  · have hk2 : 21 + k < 33 := by omega
    rw [merge_moveM_true (hF.2 (21 + k) (by omega)) hk2, hω k hk]
    unfold shiftM; rw [dif_neg (by omega), dif_pos (by omega)]
    simp only [Nat.add_sub_cancel_left]; ring
end MoulinHelped.Adaptive.Prog
