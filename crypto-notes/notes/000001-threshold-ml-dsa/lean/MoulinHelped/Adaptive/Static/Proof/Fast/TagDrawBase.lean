-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagDrawBase`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagBump
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandPin
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C C₂ : Crowd G} {i j : Party G}
  {d d' : Transcript G} {n n' : Noise G} {k : ℕ} {v : Vals}

section
variable (hG : G.Ok) (ok : C.t.Ok) (ht : Tests C)
include ok ht in
theorem turned_E (hj : j ∈ C.t.testers) (v : Vals) : (turned v C).E j = C.E j + vanishing (land C.t) j • (Pi.single .tagTest v : OutputShares) := by
  have : j ∈ C.t.parties ∪ C.t.receivers := by
    unfold Task.testers at hj; split_ifs at hj
    exacts [mem_union_left _ hj, mem_union_right _ hj]
  show C.E j + fill _ _ _ _ = _
  rw [fill_bump ok this, lump_test ht hj, Pi.single_smul]
include hG ok ht
theorem turned_totT (v : Vals) : (turned v C).totT = C.totT + Pi.single .tagTest v := by
  obtain ⟨e, e'⟩ := testers_land ok ht
  have := total_Z hG e.le (e' ▸ honest_testers hG ok ht) (Pi.single .tagTest v)
  rw [← e'] at this
  rw [← this, Crowd.totT, Crowd.totT, ← total_add]
  exact funext fun y => total_congr fun j hj => congrFun (turned_E ok ht (mem_sdiff.1 hj).1 v) y
theorem turned_test (v : Vals) (m : ℕ) : element ((turned v C).totT .tagTest) m = element (C.totT .tagTest) m + element v m := by
  rw [turned_totT hG ok ht, Pi.add_apply, Pi.single_eq_same, element_add]
theorem turned_record (v : Vals) (d : Transcript G) : C.record d (turned v C).totT = C.record d C.totT := by
  rw [turned_totT hG ok ht]; exact record_test fun y hy => Pi.single_eq_of_ne hy _
theorem turned_r (h : element v C.coinAt = 0) : (turned v C).r = C.r := by
  show wide (narrow (element ((turned v C).totT .tagTest) C.coinAt)) = _
  rw [turned_test hG ok ht, h, add_zero]; rfl
theorem turned_l (h : element v C.coinAt = 0) (h0 : element v 0 = 0) (h1 : element v 1 = 0) :
    element ((turned v C).l d) 0 = element (C.l d) 0 ∧ element ((turned v C).l d) 1 = element (C.l d) 1 := by
  have e : (turned v C).l d = entryKey (C.record d) C.more (turned v C).r (turned v C).totT := rfl
  rw [e, Crowd.l, entryKey_zero, entryKey_zero, entryKey_one, entryKey_one, turned_test hG ok ht, turned_test hG ok ht,
    turned_record hG ok ht, turned_r hG ok ht h, h0, h1, add_zero, add_zero]
  exact ⟨rfl, rfl⟩
theorem turned_y (h : element v C.coinAt = 0) (h0 : ∀ m ∈ [0, 1, 2, 4], element v m = 0) : (turned v C).y d = C.y d := by
  obtain ⟨l0, l1⟩ := turned_l (d := d) hG ok ht h (h0 0 (by simp)) (h0 1 (by simp))
  have e : (turned v C).y d = wide (entryGap (C.record d) (C.sums d) (turned v C).r ((turned v C).l d) (turned v C).totT) := rfl
  rw [e]
  simp only [Crowd.y, entryGap, l0, l1, turned_test hG ok ht, turned_record hG ok ht, turned_r hG ok ht h, h0 0 (by simp),
    h0 1 (by simp), h0 2 (by simp), h0 4 (by simp), add_zero]
theorem turned_z (h : element v C.coinAt = 0) (h0 : ∀ m ∈ [0, 1, 2, 4], element v m = 0) (h3 : element v 3 = 0) :
    wide ((turned v C).z d) = wide (C.z d) + element v 5 := by
  have e : (turned v C).z d = entryTest (C.sums d) ((turned v C).y d) (turned v C).totT := rfl
  rw [e, turned_y hG ok ht h h0]
  simp only [Crowd.z, entryTest, wide_narrow, turned_test hG ok ht, h3]
  ring
omit ok ht in
theorem curve_Z {ρ : ℕ} {T : Finset (Party G)} {a : Party G → Vals} (y : Vals) (h : ∃ c, ∀ j ∈ T, a j = curve (G.f ρ) c (G.point j)) :
    ∃ c, ∀ j ∈ T, a j + vanishing ρ j • y = curve (G.f ρ) c (G.point j) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨z, hz⟩ := (zAt_deg hG ρ).map (LinearMap.toSpanSingleton Twin Vals y)
  obtain ⟨c', hc'⟩ := (Deg.of_curve _ c).add ⟨z, hz⟩
  exact ⟨c', fun j hj => by rw [← hc', hc j hj]; rfl⟩
theorem hidden_turned {r : Elt} (h : Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt (turned v C)) r) :
    Hidden G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) r := by
  have e (j) (hj : j ∈ C.t.testers \ G.corrupt) : dealt (turned v C) j = dealt C j + vanishing (land C.t) j • cat (5912, 2608) 0 v := by
    rw [dealt, turned_E ok ht (mem_sdiff.1 hj).1, dealt, ← cat_smul, ← cat_add]
    simp
  rw [(testers_land ok ht).2] at h ⊢
  refine ⟨fun f => h.1 ?_, ?_⟩
  · obtain ⟨c, hc⟩ := curve_Z hG (cut (5960, 2704) (cat (5912, 2608) 0 v)) f
    exact ⟨c, fun j hj => by rw [← hc j hj, e j hj, ← cutL_apply, map_add, map_smul]; rfl⟩
  · obtain ⟨c, hc⟩ := curve_Z hG (-fitSum (5960, 2704) r (cat (5912, 2608) 0 v)) h.2
    refine ⟨c, fun j hj => ?_⟩
    rw [← hc j hj, e j hj, ← fitSumL_apply, ← fitSumL_apply, ← fitSumL_apply, map_add, map_smul, smul_neg, add_neg_cancel_right]
end

variable (s w C d k v) in
def drawnState : State G := { (shift w (Pi.single C.no v)).state s with fast.drawn := drawnAt s C d k v }
theorem drew_drawn (no m : ℕ) : drew (drawnState w s C d k v) no m = if (no, m) = (C.no, k) then some v else
    if ¬ k < 5 ∧ (no, m) = (C.keyNo, 0) then some (first s C d) else drew s no m := by
  show List.lookup _ (_ :: _) = _
  rw [List.lookup_cons]
  by_cases c : (no, m) = (C.no, k)
  · rw [if_pos c, c]; simp
  · rw [if_neg c, show ((no, m) == (C.no, k)) = false from beq_false_of_ne c]
    by_cases h : k < 5
    · rw [if_pos h, if_neg fun x => x.1 h]; rfl
    · rw [if_neg h]
      show List.lookup _ (_ :: _) = _
      rw [List.lookup_cons]
      by_cases c' : (no, m) = (C.keyNo, 0)
      · rw [if_pos ⟨h, c'⟩, c']; simp
      · rw [if_neg fun x => c' x.2, show ((no, m) == (C.keyNo, 0)) = false from beq_false_of_ne c']; rfl
theorem drew_self : drew (drawnState w s C d k v) C.no k = some v := (drew_drawn ..).trans (if_pos rfl)
theorem drew_else {no m : ℕ} (h0 : m ≠ 0) (h : no ≠ C.no ∨ m ≠ k) : drew (drawnState w s C d k v) no m = drew s no m := by
  rw [drew_drawn, if_neg fun c => by simp at c; omega, if_neg fun c => h0 (Prod.mk.inj c.2).2]
theorem drew_kept (hk : k ≠ 0) {of : ℕ} (h : (drew s of 0).isSome ∨ of ≠ C.keyNo) : drew (drawnState w s C d k v) of 0 = drew s of 0 := by
  rw [drew_drawn, if_neg fun c => hk (Prod.mk.inj c).2.symm]
  split_ifs with c
  · obtain rfl := (Prod.mk.inj c.2).1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h.resolve_right fun x => x rfl)
    rw [first, hb]; rfl
  · rfl
theorem notes_drawn (hk : k ∈ Icc 3 5) (un : drew s C.no k = none) : notes (drawnState w s C d k v) = notes s + Pi.single C.no v := by
  funext no
  by_cases c : no = C.no
  · subst c
    obtain ⟨h3, h5⟩ := mem_Icc.1 hk
    rw [Pi.add_apply, Pi.single_eq_same]
    interval_cases k <;> simp only [notes, drew_self, un, drew_else (k := 3) (m := 4) (by decide) (.inr (by decide)),
      drew_else (k := 3) (m := 5) (by decide) (.inr (by decide)), drew_else (k := 4) (m := 3) (by decide) (.inr (by decide)),
      drew_else (k := 4) (m := 5) (by decide) (.inr (by decide)), drew_else (k := 5) (m := 3) (by decide) (.inr (by decide)),
      drew_else (k := 5) (m := 4) (by decide) (.inr (by decide)), Option.getD_some, Option.getD_none] <;> abel
  · simp only [notes, Pi.add_apply, Pi.single_eq_of_ne c, add_zero, drew_else (m := 3) (by decide) (.inl c),
      drew_else (m := 4) (by decide) (.inl c), drew_else (m := 5) (by decide) (.inl c)]
theorem first_drawn (hG : G.Ok) (ok : C.t.Ok) (ht : Tests C) (hk : k ≠ 0) (e : C.rep d' 1 = C.rep d 1) :
    first (drawnState w s C d k v) (turned v C) d' = first s C d' := by
  show (drew _ C.keyNo 0).getD (cut _ (C.record d' (turned v C).totT)) = _
  rw [turned_record hG ok ht, drew_drawn, if_neg fun c => hk (Prod.mk.inj c).2.symm]
  split_ifs
  exacts [(first_congr e).symm, rfl]
theorem errs_drawn (hG : G.Ok) (ok : C.t.Ok) (ht : Tests C) (hk : k ≠ 0) (e : C.rep d' 1 = C.rep d 1) (h2 : element v 2 = 0) :
    errs (drawnState w s C d k v) (turned v C) d' = errs s C d' := by
  show errors (C.record d' (turned v C).totT) _ (_ + element (C.sums d') 0) = _
  rw [turned_record hG ok ht, first_drawn hG ok ht hk e, turned_test hG ok ht, h2, add_zero]; rfl

variable (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (hk : k ∈ Icc 3 5) (un : drew s C.no k = none)
include good hk un in
theorem crowds_drawn (m : ℕ) : (crowds (drawnState w s C d k v) w ds)[m]? = (crowds s w ds)[m]?.map (turned ((Pi.single C.no v : ℕ → Vals) m)) := by
  have : virt w (drawnState w s C d k v) = (shift (virt w s) (Pi.single C.no v)).world (virt w s) := by
    rw [virt, notes_drawn hk un, ← shift_add, virt, shift_world]
  rw [crowds, this, crowds_shift good.well.owes]
include good hk un in
theorem mask_drawn : mask (drawnState w s C d k v) Γ (crowds (drawnState w s C d k v) w ds) n = mask s Γ (crowds s w ds) n := by
  funext m
  rw [mask, mask, crowds_drawn good hk un]
  cases (crowds s w ds)[m]? <;> rfl
include good hC hk
theorem base_other (ht : Tests C) (h₂ : C₂ ∈ crowds s w ds) (t₂ : Tests C₂) (ne : C₂.no ≠ C.no) :
    drew (drawnState w s C d k v) C₂.keyNo 0 = drew s C₂.keyNo 0 := by
  refine drew_kept (by have := mem_Icc.1 hk; omega) ?_
  rcases t₂.cases with m₂ | ⟨S, y, ρ, m₂⟩
  · rcases ht.cases with m | ⟨S, y, ρ, m⟩
    · refine .inr fun e => ne (congrArg Crowd.no (make_unique good.well.owes h₂ hC m₂ m ?_))
      obtain ⟨_, m⟩ := m; obtain ⟨_, m₂⟩ := m₂
      rwa [Crowd.keyNo, Crowd.keyNo, m, m₂] at e
    · exact (Classical.em _).symm.imp_left (fun x => not_not.1 x ▸ ((good.hid hC ht).hand (new_hand (good.ok hC) m)).1) |>.imp id id
  · exact .inl ((good.hid h₂ t₂).hand (new_hand (good.ok h₂) m₂)).1
omit hC in
theorem base_rec (hG : G.Ok) {x} (hx : x ∈ s.stored) : drew (drawnState w s C d k v) x.2.1.keyNo 0 = drew s x.2.1.keyNo 0 := by
  obtain ⟨C', h', d', W⟩ := wrote good.well.tidy hx
  refine drew_kept (by have := mem_Icc.1 hk; omega) (.inl ?_)
  exact W.of ▸ good.noted.based C' h' W.plain (good.sent h' hG W.plain W.reached (by decide) (W.last ▸ lag_lt (by decide) (by decide)))
end MoulinHelped.Adaptive.Tags
