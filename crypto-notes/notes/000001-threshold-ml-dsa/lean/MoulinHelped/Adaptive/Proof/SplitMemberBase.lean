import MoulinHelped.Adaptive.Proof.SplitMemberBorn
/-! # When a test misses in a member of a family -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {i : Kin G} {C : Crowd G} {d : Transcript G} {n : Noise G} {v : Vals} {k : ℕ} {j : Party G}

variable (hG : G.Ok) (good : Good i.s i.Γ g i.w i.ds) (L : Live i C) (B : Based i C d)
include hG good L B
theorem misses_two (T : Truly i C d n v) : Misses 2 C.t (i.pts C n) (C.record d) (C.sums d) v ↔ Fit C ∧ Root (errs i.s C d) (C.r + spin i C n) ∨
    C.t.receivers ≠ ∅ ∧ Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) (C.r + spin i C n) := by
  simp only [Misses, if_true, coin_eq' hG good L, fit_iff hG good L, hidden_iff' hG good L]
  exact or_congr (and_congr_right fun fit => by rw [flaw_eq hG good L B T fit]) Iff.rfl
theorem key_error (T : Truly i C d n v) : tagKey (C.record d (crowd C.t (i.pts C n)).totT) - tagKey v = tagKey (errs i.s C d) := by
  rw [record_eq hG good L B, tagKey_add, tagKey_recGap, T.key, add_sub_cancel_right, ← (parts_cut (errs i.s C d)).2.1, errs, errors, cut_cat,
    (parts_cut _).2.1, tagKey_sub, (share_parts good.cut_first).2.1, sub_zero]
theorem misses_four (T : Truly i C d n v) (fit : Fit C) (op : ¬ Shut i.s C i.Γ) :
    Misses 4 C.t (i.pts C n) (C.record d) (C.sums d) v ↔ Met i.s C d 4 n := by
  simp only [Misses, Met, show ¬ 4 = 2 by decide, show ¬ 4 = 5 by decide, if_true, if_false, true_and, false_and, or_false, coin_eq' hG good L,
    spin, if_neg op, add_zero, flaw_eq hG good L B T fit, gap_eq hG good L B, key_error hG good L B T, T.keyOf]
/-- The test at step 5, with the multiplier and the second error as the member holds them. -/
theorem misses_last (T : Truly i C d n v) (fit : Fit C) (op : ¬ Shut i.s C i.Γ) :
    Misses 5 C.t (i.pts C n) (C.record d) (C.sums d) v ↔ let x := gapAt i C d n; let y := loc i.s C i.Γ n
      let z := y 2 * x + (element (C.sums d) 1 + element (C.totT .tagTest) 5 - element (notes i.s C.no) 5 - element (mend i.s C i.Γ y) 5)
      Dirty4 (errs i.s C d) ∧ (x.1 = 0 ∨ z.1 = 0) ∨ Dirty8 (errs i.s C d) ∧ (x.2 = 0 ∨ z.2 = 0) := by
  have e (a b c u w : Elt) : a + b - c + (c - u - w) = a + b - u - w := by ring
  simp only [Misses, gapAt, show ¬ 5 = 2 by decide, show ¬ 5 = 4 by decide, if_false, coin_eq' hG good L, spin, if_neg op, add_zero,
    flaw_eq hG good L B T fit, gap_eq hG good L B, second_error hG good L, test_free hG good L (m := 3) (by simp), testRow,
    (((good.hid L.mem L.test).prod L.free fit) _ _).2, e]
/-- Before the draw of step 5 the multiplier is a value of the noise. -/
theorem misses_five (T : Truly i C d n v) (fit : Fit C) (op : ¬ Shut i.s C i.Γ) (un : drew i.s C.no 5 = none) :
    Misses 5 C.t (i.pts C n) (C.record d) (C.sums d) v ↔ let x := gapAt i C d n
      let z := nth n C.no 2 * x + (element (C.sums d) 1 + element (C.totT .tagTest) 5)
      Dirty4 (errs i.s C d) ∧ (x.1 = 0 ∨ z.1 = 0) ∨ Dirty8 (errs i.s C d) ∧ (x.2 = 0 ∨ z.2 = 0) := by
  have e : loc i.s C i.Γ n 2 = nth n C.no 2 := if_neg (by rw [un]; nofun)
  simp only [misses_last hG good L B T fit op, e, mend_none un, good.notes_five L.mem un, element_zero, sub_zero]
variable (logged : Logged i.s i.cs)
include logged
theorem each_truly (h : Each (i.at n).2.1 k C.t (i.pts C n) C.keyNo (C.record d) (C.sums d)) :
    ∃ v, Truly i C d n v ∧ Misses k C.t (i.pts C n) (C.record d) (C.sums d) v := by
  unfold Each at h
  split_ifs at h with e
  · exact ⟨_, truly_make hG good L B e, h⟩
  · obtain ⟨D, sub, bears, h⟩ := h
    obtain ⟨v, T, b⟩ := born_truly (d := d) (n := n) hG good logged L.mem L.test e
    exact ⟨v, T, h v ((b D sub bears v).2 rfl)⟩
theorem some_truly (h : ∀ v, Truly i C d n v → Misses k C.t (i.pts C n) (C.record d) (C.sums d) v) :
    Some (i.at n).2.1 k C.t (i.pts C n) C.keyNo (C.record d) (C.sums d) := by
  unfold Some
  split_ifs with e
  · exact h _ (truly_make hG good L B e)
  · obtain ⟨v, T, b⟩ := born_truly (d := d) (n := n) hG good logged L.mem L.test e
    exact ⟨_, subset_rfl, bears_corrupt hG, v, (b _ subset_rfl (bears_corrupt hG) v).2 rfl, h v T⟩
end MoulinHelped.Adaptive.Rift
