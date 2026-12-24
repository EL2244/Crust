import MoulinHelped.Adaptive.Proof.SplitMemberPts
/-! # The values of a test in a member of a family -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {i : Kin G} {C : Crowd G} {d : Transcript G} {n : Noise G} {v : Vals} {k : ℕ} {j : Party G}

omit [Bad] in
theorem record_strip (o : OutputShares) : C.record d (strip o) = C.record d o := by
  have e {y : Output} (h : y ∈ [Output.key, .tieMask, .macKeys, .tagTest, .keyMask]) : strip o y = o y := strip_in h
  unfold Crowd.record; cases C.t
  case reshare => simp only [handShare, e (y := .keyMask) (by simp)]
  all_goals simp only [keyTagged, keyWithMasks, e (y := .key) (by simp), e (y := .tieMask) (by simp), e (y := .macKeys) (by simp)]
theorem withTags_eq (v : Vals) (v₀ tk : Elt) : withTags v v₀ tk = cut (2944, 1280) v + recGap tk v₀ (cut (2944, 1280) v) := by
  have hv : cut (2944, 1280) (cut (2944, 1280) v) = cut (2944, 1280) v := by rw [cut_cut]; rfl
  obtain ⟨h0, h1, -⟩ := share_parts hv
  have e := TrueTags.eq (tagged_recGap tk v₀ _ hv)
  have c : cut (2944, 1280) (cut (2944, 1280) v + recGap tk v₀ (cut (2944, 1280) v)) = cut (2944, 1280) v := by
    rw [Tags.cut_add, hv, (cut_recGap ..).1, add_zero]
  rw [recordAt_add, tagKey_add, h0, h1, recordAt_recGap, tagKey_recGap, if_pos rfl, zero_add, zero_add, Tags.cut_add, (cut_recGap ..).2, cut_cut] at e
  refine Eq.trans ?_ e.symm
  have q (y : Vals) : cat (2944, 1280) v y = cat (2944, 1280) (cut (2944, 1280) v + recGap tk v₀ (cut (2944, 1280) v)) y := by
    rw [← Tags.cat_cut _ (_ + _), c, Tags.cat_cut]
  simp only [withTags, q]
section
variable (hG : G.Ok) {ρ : ℕ} {T : Finset (Party G)} {m m' : Party G → Vals} {y : Vals} (e : ∀ j ∈ T, m' j = m j + vanishing ρ j • y)
include hG e
theorem fitted_shift (h : Tags.Fitted G.point T (G.f ρ) m) : Tags.Fitted G.point T (G.f ρ) m' := by
  obtain ⟨c, hc⟩ := curve_Z hG (cut (5960, 2704) y) h
  exact ⟨c, fun j hj => by rw [← hc j hj, e j hj, ← cutL_apply, map_add, map_smul]; rfl⟩
theorem sums_shift {r : Elt} (h : ∃ c, ∀ j ∈ T, fitSum (5960, 2704) r (m j) = curve (G.f ρ) c (G.point j)) :
    ∃ c, ∀ j ∈ T, fitSum (5960, 2704) r (m' j) = curve (G.f ρ) c (G.point j) := by
  obtain ⟨c, hc⟩ := curve_Z hG (fitSum (5960, 2704) r y) h
  exact ⟨c, fun j hj => by rw [← hc j hj, e j hj, ← fitSumL_apply, map_add, map_smul]; rfl⟩
omit hG in
theorem shift_back : ∀ j ∈ T, m j = m' j + vanishing ρ j • -y := fun j hj => by rw [e j hj, smul_neg, add_neg_cancel_right]
theorem fitted_iff : Tags.Fitted G.point T (G.f ρ) m' ↔ Tags.Fitted G.point T (G.f ρ) m := ⟨fitted_shift hG (shift_back e), fitted_shift hG e⟩
theorem hidden_iff {r : Elt} : Hidden G.point T (G.f ρ) m' r ↔ Hidden G.point T (G.f ρ) m r :=
  and_congr (not_congr (fitted_iff hG e)) ⟨sums_shift hG (shift_back e), sums_shift hG e⟩
end
theorem mend_off (x : Loc) {m : ℕ} (h : m < 8) (ne : m ≠ 5) : element (mend i.s C i.Γ x) m = 0 := by
  unfold mend; split_ifs
  exacts [element_single h ne _, element_zero _]

variable (hG : G.Ok) (good : Good i.s i.Γ g i.w i.ds) (L : Live i C)
include good L in
theorem row_at {m : ℕ} (h : m < 8) : element (rowGap i C n) m = (if m = C.coinAt then spin i C n else 0) + testRow C i.Γ (loc i.s C i.Γ n) m -
    element (notes i.s C.no) m - element (mend i.s C i.Γ (loc i.s C i.Γ n)) m := by
  rw [rowGap, Tags.element_sub, Tags.element_sub, Tags.element_add, element_row _ h, mask_at (good.at L.mem), spin]
  congr 3
  split_ifs with a b b
  exacts [by rw [b, element_row _ six_le.2, Pi.single_eq_same], element_single h b _, element_zero _, element_zero _]
include hG good L
theorem test_at (m : ℕ) : element ((crowd C.t (i.pts C n)).totT .tagTest) m = element (C.totT .tagTest) m + element (rowGap i C n) m := by
  rw [tot_eq hG good L, Pi.add_apply, strip_in (by simp), outGap_test, Tags.element_add]
theorem coin_eq' : (crowd C.t (i.pts C n)).r = C.r + spin i C n := by
  show wide (narrow (element ((crowd C.t (i.pts C n)).totT .tagTest) C.coinAt)) = wide (narrow (element (C.totT .tagTest) C.coinAt)) + _
  have six := six_le (C := C)
  have z : testRow C i.Γ (loc i.s C i.Γ n) C.coinAt = 0 := by
    rcases L.test.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
    · rw [show C.coinAt = 6 by rw [Crowd.coinAt, m]]; exact if_pos (new_make m)
    · rw [show C.coinAt = 7 by rw [Crowd.coinAt, m]]; rfl
  rw [wide_narrow, wide_narrow, test_at hG good L, row_at good L six.2, if_pos rfl, z, good.coin_off L.mem L.test, mend_off _ six.2 (by omega)]
  ring
/-- The hiding values and the multiplier of member n. -/
theorem test_free {m : ℕ} (h : m ∈ [0, 1, 3, 4]) : element ((crowd C.t (i.pts C n)).totT .tagTest) m = testRow C i.Γ (loc i.s C i.Γ n) m := by
  have six := six_le (C := C)
  have h' : m < 5 := by simp at h; omega
  rw [test_at hG good L, row_at good L (by omega), if_neg (by omega), mend_off _ (by omega) (by omega), (good.noted.zero C L.mem L.test).1 m h]
  ring
theorem first_error (fit : Fit C) : element (C.sums d) 0 - element (triples (crowd C.t (i.pts C n)).totT) 0 =
    element (C.totT .tagTest) 2 + element (C.sums d) 0 := by
  have six := six_le (C := C)
  rw [triples_zero, test_free hG good L (by simp), test_free hG good L (by simp), test_at hG good L, row_at good L (by decide), if_neg (by omega),
    mend_off _ (by decide) (by decide), good.notes_off L.mem (n := 2) (by simp)]
  simp only [testRow, (((good.hid L.mem L.test).prod L.free fit) _ _).1]
  ring
theorem second_error : element (C.sums d) 1 - element (triples (crowd C.t (i.pts C n)).totT) 1 = let x := loc i.s C i.Γ n
    element (C.sums d) 1 + element (C.totT .tagTest) 5 - x 2 * x 3 + (i.Γ.ρ₂ C.no (x 2) (x 3) - element (notes i.s C.no) 5 - element (mend i.s C i.Γ x) 5) := by
  have six := six_le (C := C)
  rw [show element (triples (crowd C.t (i.pts C n)).totT) 1 = _ from (element_cat_succ _ _ 0).trans ((element_at_zero _).trans (wide_narrow _)),
    test_free hG good L (by simp), test_free hG good L (by simp), test_at hG good L, row_at good L (by decide), if_neg (by omega)]
  simp only [testRow]
  ring
omit hG in
theorem dealt_eq (hj : j ∈ C.t.testers \ G.corrupt) : dealt (crowd C.t (i.pts C n)) j =
    dealt C j + vanishing (land C.t) j • cat (5912, 2608) (outGap i C n .keyMask) (outGap i C n .tagTest) := by
  show cat _ (i.pts C n j .keyMask) (i.pts C n j .tagTest) = _
  rw [pts_eq good L hj, Pi.add_apply, Pi.add_apply, strip_in (by simp), strip_in (by simp), dealt, ← cat_smul, ← cat_add]; rfl
theorem fit_iff : Fit (crowd C.t (i.pts C n)) ↔ Fit C := by
  refine or_congr Iff.rfl ?_
  show Tags.Fitted G.point (C.t.testers \ G.corrupt) (C.t.degree true) _ ↔ _
  rw [(testers_land (good.ok L.mem) L.test).2]
  exact fitted_iff hG fun j hj => dealt_eq good L hj
theorem hidden_iff' {r : Elt} : Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt (crowd C.t (i.pts C n))) r ↔
    Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) r := by
  rw [(testers_land (good.ok L.mem) L.test).2]
  exact hidden_iff hG fun j hj => dealt_eq good L hj
variable (B : Based i C d)
include B
theorem record_eq : C.record d (crowd C.t (i.pts C n)).totT =
    C.record d C.totT + recGap (nth n C.keyNo 6) (nth n C.keyNo 7) (first i.s C d) := by
  rw [tot_eq hG good L, ← record_strip C.totT, outGap]
  rcases L.test.cases with ⟨ρ, m⟩ | ⟨S, key, ρ, m⟩
  · rw [if_pos (new_make m), B (new_make m), record_make m, keyTagged_gap _ _ _ C.totT _ _ 1 (rowGap i C n) fun _ _ _ => (one_smul _ _).symm, one_smul]
  · have hn := new_hand (good.ok L.mem) m
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((good.hid L.mem L.test).hand hn).1
    rw [if_neg hn, record_hand m, handShare, handShare, Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by nofun), add_zero,
      add_right_comm, Tags.cut_add, keyGap, (cut_recGap ..).2, Tags.first, hv]; rfl
theorem flaw_eq (T : Truly i C d n v) (fit : Fit C) : flaw C.t (i.pts C n) (C.record d) (C.sums d) v = errs i.s C d := by
  rw [flaw, first_error hG good L fit, record_eq hG good L B, T.whole, errs, errors, errors, add_sub_add_right_eq_sub]
theorem gap_eq (r : Elt) : wide (skip (5912, 2608) (errs i.s C d)) + tagGap r (C.record d (crowd C.t (i.pts C n)).totT) =
    xOf (nth n C.keyNo 6) (nth n C.keyNo 7) (first i.s C d) (errs i.s C d) r := by
  rw [xOf_eq, record_eq hG good L B, ← tagGap_cut r (_ + _ + errs i.s C d), ← tagGap_cut r (C.record d _ + _), errs, errors,
    Tags.cut_add _ (_ + _), cut_cat, ← Tags.cut_add]
  congr 3; abel
end MoulinHelped.Adaptive.Rift
