import MoulinHelped.Adaptive.Proof.SplitKin
/-! # Members of a family send the same messages while no coin is a root -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Rift
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i j : Party G}
  {d : Transcript G} {n : Noise G} {o γ : OutputShares} {x : Party G × KeyInfo × Vals}

section
variable (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d)
include hG good hC ht re
theorem unrooted (nb : ¬ Rooty s Γ w ds) (h : C.lag 2 < C.at d) : ¬ RootFit s C d := fun x =>
  nb ⟨C, hC, ht, good.unstuck hC hG ht re enters_holds h, i, d, re, h, x⟩
/-- The rows fit once the row test has passed. -/
theorem fit_of (nb : ¬ Rooty s Γ w ds) (h : C.lag 3 < C.at d) : Fit C := by
  refine (Classical.em _).imp id fun hn => not_not.1 fun nf => unrooted hG good hC ht re nb ((lag_lt (by decide) (by decide)).trans h)
    (.inr ⟨hn, nf, ?_⟩)
  obtain ⟨-, c, hc⟩ := re.rows 3 (by decide) ht h
  refine ⟨fun k => skip (16, 32) (c k), fun j hj => ?_⟩
  have := congrArg (skip (16, 32)) (hc j hj)
  rw [show C.entry d 3 = entryKey (C.record d) C.more C.r from rfl, entryKey_rest] at this
  refine Eq.trans ?_ (this.trans (map_curve' (skipL _) ..))
  rcases ht.cases with ⟨ρ, e⟩ | ⟨S, k, ρ, e⟩
  · exact absurd (new_make e) hn
  · rw [Crowd.more, e]; rfl
theorem not_root (nb : ¬ Rooty s Γ w ds) (h : C.lag 3 < C.at d) : ¬ Root (errs s C d) C.r := fun x =>
  unrooted hG good hC ht re nb ((lag_lt (by decide) (by decide)).trans h) (.inl ⟨fit_of hG good hC ht re nb h, x⟩)
theorem entry_gap' (nb : ¬ Rooty s Γ w ds) {k : ℕ} (hk : k ∈ Icc 3 5) (st : C.at d = C.lag k) (dr : (drew s C.no k).isSome)
    (late : k < 5 → drew s C.no 5 = none) (hj : j ∈ C.t.testers \ G.corrupt) (hγ : ∀ y, y ≠ .tagTest → γ y = filled s C Γ (loc s C Γ n) j y)
    (hτ : γ .tagTest = vanishing (land C.t) j • (row (testRow C Γ (loc s C Γ n)) - notes s C.no - mend s C Γ (loc s C Γ n))) :
    C.entry d k (o + γ) = C.entry d k o := by
  obtain ⟨h3, h5⟩ := mem_Icc.1 hk
  have past : C.lag 2 < C.at d := st ▸ lag_lt (by decide) (by omega)
  have rep := rep_coin hG good.well.tidy hC ht re past
  obtain ⟨hx, hm⟩ := record_gap (o := o) enters_holds hG good hC ht re past hj _ hγ
  rw [row_less _ (good.cut_notes hC)] at hτ
  have two := good.notes_off hC (n := 2) (by simp)
  have three := good.notes_off hC (n := 3) (by simp)
  generalize hl : loc s C Γ n = x at hτ hx hm
  interval_cases k
  · obtain ⟨e0, e1, e4⟩ := loc_three (Γ := Γ) (n := n) dr
    rw [hl, first_congr rep] at e4; rw [hl] at e0 e1
    rw [mend_none (late (by decide)), sub_zero] at hτ
    refine key_gap _ _ _ _ hτ hx ?_ ?_ ?_
    · rw [element_row _ (by decide)]; exact sub_eq_of_eq_add e0
    · rw [element_row _ (by decide)]; exact sub_eq_of_eq_add e1
    · rcases ht.cases with ⟨ρ, m⟩ | ⟨S, k, ρ, m⟩
      · rw [Crowd.more, m]; rfl
      · have hn := new_hand (good.ok hC) m
        rw [show C.more = more by rw [Crowd.more, m]; rfl]
        refine more_gap _ _ _ _ hτ (hm hn) (blind_gap _ _ _ _ _ ?_)
        show (if C.t.receivers = ∅ then 0 else x 4) - _ = _
        rw [if_neg hn, e4 hn, sub_sub_cancel_left]
  · have lt : C.lag 3 < C.at d := st ▸ lag_lt (by decide) (by decide)
    obtain ⟨e0, e1, -⟩ := loc_three (Γ := Γ) (n := n) (good.sent hC hG ht re (k := 3) (by decide) lt)
    have e3 := loc_four (Γ := Γ) (n := n) dr
    have pr := ((good.hid hC ht).prod (good.unstuck hC hG ht re enters_holds past) (fit_of hG good hC ht re nb lt) (x 0) (x 1)).1
    rw [hl, first_congr rep, l_congr rep] at e3; rw [hl] at e0 e1
    rw [mend_none (late (by decide)), sub_zero] at hτ
    rw [Crowd.entry]; refine gap_gap _ _ _ _ hτ hx ?_
    simp only [element_row _ (show 0 < 8 by decide), element_row _ (show 1 < 8 by decide), element_row _ (show 2 < 8 by decide),
      element_row _ (show 4 < 8 by decide), testRow, pr, two]
    rw [e3]
    linear_combination element (C.l d) 0 * e1 + element (C.l d) 1 * e0
  · refine test_gap hτ ?_
    rw [mend, if_pos dr, y_congr rep, element_sub, element_sub, element_single (by decide) (by decide), element_row _ (by decide),
      element_row _ (by decide), element_row _ (by decide), Pi.single_eq_same, three]
    simp only [testRow]; ring
end
theorem blinds' : Blinds' := by
  intro G g s Γ w ds C a n hG good nb hC re ⟨u, own⟩ bar drawn shut fresh P R a' a''
  have mem := List.mem_of_getElem? hC
  have no : C.no = a.own.1 := (good.well.tidy.crowds.2 _ _ hC).1
  have hC' : (crowds s w ds)[C.no]? = some C := no ▸ hC
  have ok := good.ok mem
  let M := mask s Γ (crowds s w ds) n C.no; let x := loc s C Γ n; let j := a.party
  have e1 : a'.own.2 = a.own.2 + lump C.t M j := by
    show a.own.2 + lump (taskAt w a.own.1) (mask _ _ _ _ a.own.1) _ = _
    rw [← no, good.task mem]
  by_cases ht : Tests C
  swap
  · have z : lump C.t M j = 0 := lump_out (.inr (not_not.1 ht)) _
    have h1 : a' = a := run_zero (by rw [← no, good.task mem]; exact z)
    have h2 : a'' = a := by
      show ({ a' with own := (a'.own.1, a'.own.2 + (crowds s w ds)[a'.own.1]?.elim 0 _) } : OnlineRun G) = a
      rw [h1, hC, Option.elim, if_neg ht, add_zero]
    rw [h1, h2]
    exact ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun key share h => absurd (store_of h).1 ht, fun _ => ⟨rfl, rfl⟩⟩
  let γ := lump C.t M j + (filled s C Γ x j - lump C.t (notes s C.no + mend s C Γ x) j)
  have e2 : a''.own.2 = a.own.2 + γ := by
    show a'.own.2 + (crowds s w ds)[a.own.1]?.elim 0 _ = _
    rw [hC, Option.elim, if_pos ht, e1, add_assoc]
    show _ + (_ + (_ - lump _ (notes s a.own.1 + _) _)) = _
    rw [← no]; rfl
  have hγ (y) (hy : y ≠ Output.tagTest) : γ y = filled s C Γ x j y := by
    simp only [γ, Pi.add_apply, Pi.sub_apply, lump_ne _ _ _ hy, zero_add, sub_zero]
  have hM (y) (hy : y ≠ Output.tagTest) : lump C.t M j y = 0 := lump_ne _ _ _ hy
  have H := good.hid mem ht
  have seat := re.seat
  have un {k} (hk : k ≠ 0) (hj : j ∈ C.t.testers) (h : C.at a.transcript ≤ C.lag (k - 1)) : drew s C.no k = none :=
    good.undrawn mem hk (mem_sdiff.2 ⟨hj, (mem_sdiff.1 seat).2⟩) h (fresh ht)
  have opened (h : C.lag 2 < C.at a.transcript) : M = 0 :=
    (mask_at hC').trans (if_neg fun c => c.2.2 (some_tag hG good.well.tidy mem ht re (by decide) h))
  have first (h0 : C.at a.transcript = 0) : firstSum C j a'.own.2 = firstSum C j a.own.2 ∧ firstSum C j a''.own.2 = firstSum C j a.own.2 := by
    have c1 : cut (48, 96) (lump C.t M j .tagTest) = 0 := by
      by_cases c : j ∈ C.t.testers
      · rw [lump_at ht c, ← cutL_apply, map_smul, cutL_apply, cut_mask hC', smul_zero]
      · rw [lump_out (.inl c)]; exact map_zero (cutL _)
    have h1 : firstSum C j a'.own.2 = firstSum C j a.own.2 := by
      rw [e1]
      exact firstSum_congr (fun y hy => by rw [Pi.add_apply, hM y hy, add_zero])
        (by rw [Pi.add_apply, ← cutL_apply, map_add, cutL_apply, cutL_apply, c1, add_zero])
    have z : lump C.t (notes s C.no) j = 0 ∧ lump C.t (notes s C.no + mend s C Γ x) j = 0 := by
      by_cases c : j ∈ C.t.testers
      · have d5 := un (k := 5) (by decide) c (by omega)
        rw [mend_none d5, notes, un (k := 3) (by decide) c (by omega), un (k := 4) (by decide) c (by omega), d5]
        simp [lump_zero]
      · exact ⟨lump_out (.inl c) _, lump_out (.inl c) _⟩
    refine ⟨h1, Eq.trans ?_ h1⟩
    rw [e2, e1]
    simp only [γ, z.2, sub_zero, ← add_assoc]
    refine H.sum x j seat (bar h0) _ (fun y hy => ?_) ?_
    · have : y ≠ .tagTest ∧ y ≠ .part ∧ y ≠ .wideMask := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> simp
      rw [Pi.add_apply, hM y this.1, add_zero, own, Pi.add_apply, Pi.single_eq_of_ne this.2.2, add_zero, owns_eq y this.2.1]
    · rw [z.1, sub_zero, Pi.add_apply, ← cutL_apply, map_add, cutL_apply, cutL_apply, c1, add_zero, own, Pi.add_apply,
        Pi.single_eq_of_ne (show Output.tagTest ≠ .wideMask from nofun), add_zero, owns_eq .tagTest nofun]
  have early {ρ} (m : C.t = .keygen ρ) (A W) : _ ∧ _ := ⟨early_gap (o := a.own.2) (γ := lump C.t M j) (fun y hy => hM y (by
      rintro rfl; simp at hy)) A W, early_gap (o := a.own.2) (γ := γ) (fun y hy => by
    have : y ≠ .tagTest ∧ y ≠ .pad ∧ y ≠ .macKeys := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hγ y this.1, (H.make (new_make m)).2 x j (by rwa [new_make m, union_empty] at seat) y this.2.1 this.1, makeGap, Pi.add_apply,
      Pi.single_eq_of_ne this.2.2, Pi.single_eq_of_ne this.1, add_zero, smul_zero]) A W⟩
  refine ⟨fun f k hf => ?_, fun key share h => ?_, fun c => absurd ht c⟩
  · have D := C.does g a.party a.transcript
    generalize (C.flow g a.party a.transcript).asks g = l at D
    rw [show (C.flow g a.party a.transcript).head g = .send f k from hf] at D
    generalize e : PartySteps.send f k = p at D
    cases D with
    | key0 m h0 =>
      cases e
      have := first h0
      rw [firstSum, if_pos (new_make m)] at this
      exact ⟨congrArg (fun v => ({ sum := v } : Message G)) this.1, congrArg (fun v => ({ sum := v } : Message G)) this.2⟩
    | hand0 m h0 =>
      cases e
      have := first h0
      rw [firstSum, if_neg (new_hand ok m), show land C.t = _ from congrArg land m] at this
      exact ⟨congrArg (fun v => ({ sum := v } : Message G)) this.1, congrArg (fun v => ({ sum := v } : Message G)) this.2⟩
    | key1 m => cases e; obtain ⟨h1, h2⟩ := early m (C.A g) (C.W g); simp only [upList, e1, e2, h1.1, h2.1, and_self]
    | key2 m => cases e; obtain ⟨h1, h2⟩ := early m (C.A g) (C.W g); simp only [spreadSent, e1, e2, h1.2.1, h2.2.1, and_self]
    | key3 m => cases e; obtain ⟨h1, h2⟩ := early m (C.A g) (C.W g); simp only [restSent, upList, e1, e2, h1.2.2, h2.2.2, and_self]
    | store => cases e; exact ⟨rfl, rfl⟩
    | @tag k' _ hk hn =>
      cases e
      by_cases c : a.party ∈ C.t.testers
      swap
      · simp only [Crowd.tagSent, upList, if_neg c, and_self]
      have hj : j ∈ C.t.testers \ G.corrupt := mem_sdiff.2 ⟨c, (mem_sdiff.1 seat).2⟩
      obtain ⟨τ, t1, t2, t3⟩ := H.test x
      have test : γ .tagTest = vanishing (land C.t) j • (M + τ - notes s C.no - mend s C Γ x) := by
        have c' : j ∈ C.t.testers := c
        simp only [γ, Pi.add_apply, Pi.sub_apply, lump_at ht c', t1 j hj, smul_add, smul_sub]; abel
      suffices h : C.entry a.transcript k' a'.own.2 = C.entry a.transcript k' a.own.2 ∧ C.entry a.transcript k' a''.own.2 = C.entry a.transcript k' a.own.2 by
        simp only [Crowd.tagSent, upList, h.1, h.2, and_self]
      rw [e1, e2]
      obtain ⟨h2, h5⟩ := mem_Icc.1 hk
      rcases h2.eq_or_lt with rfl | h3
      · have z : M = 0 := by
          refine (mask_at hC').trans ?_
          split_ifs with sh
          exacts [by rw [shut sh ⟨re.under, hn⟩ c, row_single_zero], rfl]
        rw [z, lump_zero, Pi.zero_apply, add_zero]
        refine ⟨rfl, coin_gap test ?_⟩
        rw [z, mend_none (un (by decide) c (hn ▸ (lag_bounds 2).2 4 (by decide))), zero_add, sub_zero, element_sub, t2,
          good.coin_off mem ht, sub_zero]
      · have past : C.lag 2 < C.at a.transcript := hn ▸ lag_lt (by decide) h3
        rw [opened past, zero_add, t3 (good.unstuck mem hG ht re enters_holds past)] at test
        rw [opened past, lump_zero, Pi.zero_apply, add_zero]
        exact ⟨rfl, entry_gap' hG good mem ht re nb (mem_Icc.2 ⟨h3, h5⟩) hn (drawn k' (mem_Icc.2 ⟨h3, h5⟩) ht ⟨re.under, hn⟩)
          (fun h => un (by decide) c (hn ▸ (lag_bounds k').2 4 (by omega))) hj hγ test⟩
    | report | fail | load2 => cases e
    | load0 m | load1 m | wave3 m | wave4 m | wave5 m | wave6 m | wave7 m | wave8 m => exact absurd (by rw [m]) ht
  · obtain ⟨-, last, -, rfl, rfl⟩ := store_of h
    have past {k} (h1 : 1 ≤ k) (h6 : k < 6) : C.lag k < C.at a.transcript := last ▸ lag_lt h1 h6
    have hj : j ∈ C.t.testers \ G.corrupt := mem_sdiff.2 ⟨(re.rows 2 (by decide) ht (past (by decide) (by decide))).1, (mem_sdiff.1 seat).2⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (good.noted.based C mem ht (good.sent mem hG ht re (k := 5) (by decide) (past (by decide) (by decide))))
    have wr : (C.writes g).committee = land C.t ∧ (C.writes g).keyNo = C.keyNo := by
      unfold Crowd.writes Crowd.keyNo
      rcases ht.cases with ⟨ρ, m⟩ | ⟨S, k, ρ, m⟩ <;> rw [m]
      exacts [⟨congrArg Task.committee m, rfl⟩, ⟨rfl, rfl⟩]
    rw [e1, e2, record_test hM, (record_gap enters_holds hG good mem ht re (past (by decide) (by decide)) hj x hγ).1, wr.1, wr.2]
    rw [show R.recs C.keyNo = keyGap s C.keyNo (x 6) (x 7) from rfl, keyGap, Tags.first, hv]
    exact ⟨rfl, rfl⟩

section
variable (hG : G.Ok) (good : Good s Γ g w ds) (un : ¬ Marred s Γ w ds) (hC : C ∈ crowds s w ds) (h : Wrote g s C x d)
include hG good un hC h
theorem fitted' : ∃ c, ∀ j ∈ C.t.testers \ G.corrupt, C.record d (C.E j) = curve (C.t.degree true) c (G.point j) := by
  have T := good.well.tidy
  rcases m : C.t with ρ | _ | ⟨S, k, ρ⟩
  · obtain ⟨c, hc⟩ := good.well.fit C hC (by rw [m])
    refine ⟨_, fun j hj => ((congrFun (record_make m) _).trans (keyTagged_congr _ fun y h1 h2 => ?_)).trans
      ((aff_keyTagged _).curve (G.f ρ) c (G.point j))⟩
    rw [curve_name, hc j (by rw [m]; rwa [testers_make] at hj) y h1 h2, m]; rfl
  · exact absurd (by rw [m]) h.plain
  have past {k : ℕ} (h1 : 1 ≤ k) (h6 : k < 6) : C.lag k < C.at d := h.last ▸ lag_less h1 h6
  have fit : Tags.Fitted G.point (C.t.testers \ G.corrupt) (C.t.degree true) (dealt C) :=
    (fit_of hG good hC h.plain h.reached (fun r => un (.inl r)) (past (by decide) (by decide))).resolve_left
      (new_hand (good.ok hC) m)
  obtain ⟨c, hc⟩ := fit
  rw [← m]
  refine ⟨fun k => cut (5912, 2608) (c k) + if k = 0 then cut (5912, 2608) (C.rep d 1).sum else 0, fun j hj => ?_⟩
  have := congrArg (cutL (5912, 2608)) (hc j hj)
  rw [map_curve', cutL_apply, cut_cut, dealt] at this
  rw [record_hand m, curve_add_const, handShare, ← cutL_apply, map_add, cutL_apply, cutL_apply]
  exact congrArg (· + _) ((cut_cat ..).symm.trans this)
theorem clean' : ∃ b, drew s C.keyNo 0 = some b ∧ cut (2944, 1280) b = b ∧ ∃ c, c 0 = b ∧
    ∀ j ∈ C.t.testers \ G.corrupt, C.record d (C.E j) = curve (C.t.degree true) c (G.point j) := by
  have T := good.well.tidy
  have past {k : ℕ} (h1 : 1 ≤ k) (h6 : k < 6) : C.lag k < C.at d := h.last ▸ lag_less h1 h6
  obtain ⟨τ, hτ, st⟩ := tag_at hG T hC h.plain h.reached (k := 5) (by decide) (past (by decide) (by decide))
  have five := good.noted.sent C hC h.plain τ hτ 5 (by decide) st
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (good.noted.based C hC h.plain five)
  obtain ⟨C₀, h₀, m₀, of⟩ := good.noted.made _ b hb
  have cb : cut (2944, 1280) b = b := by rw [(good.noted.base C₀ h₀ m₀ b (of ▸ hb)).2]; exact cut_cut ..
  obtain ⟨c, hc⟩ := fitted' hG good un hC h
  refine ⟨b, hb, cb, c, ?_, hc⟩
  obtain ⟨e1, e2⟩ := test_congr (s := s) (rep_coined hG T hC h.plain h.reached (past (by decide) (by decide)))
  have e : errs s C d = 0 := by
    have nf : ¬ Fooled s C := fun f => un (.inr ⟨C, hC, h.plain, unstuck enters_holds hG good hC h, f⟩)
    simp only [Fooled, e1, e2, h.passed, five, Prod.fst_zero, Prod.snd_zero, and_true, true_and, not_or, Dirty4, Dirty8, not_exists,
      not_not] at nf
    exact funext fun k => Prod.ext (nf.1 k) (nf.2 k)
  have tot : C.record d C.totT = b := by
    have := congrArg (cutL (5912, 2608)) e
    rw [map_zero, cutL_apply, errs, errors, cut_cat, Tags.first, hb, Option.getD_some, ← cutL_apply, map_sub, cutL_apply, cutL_apply,
      cut_record, sub_eq_zero] at this
    rw [this, ← cb, cut_cut]; rfl
  obtain ⟨ρ, t, f, ne⟩ := testers_on (crowd_facts T hC).1 h.plain
  rw [← tot, Crowd.totT, t, f]
  rw [t, f] at hc
  have aff : ∃ L, Aff (C.record d) L := by
    unfold Crowd.record; split
    exacts [⟨_, aff_handHeld _⟩, ⟨_, aff_keyTagged _⟩]
  exact (Tags.aff_total hG aff.choose_spec ne hc).symm
end
theorem lasts' : Lasts' := by
  intro G g s Γ w ds n hG good un
  rintro ⟨of, no⟩
  have T := good.well.tidy
  let b := (drew s of 0).getD 0
  have cb : cut (2944, 1280) b = b := by
    rcases e : drew s of 0 with _ | v
    · simp only [b, e]; exact map_zero (cutL _)
    · obtain ⟨C₀, h₀, m₀, o⟩ := good.noted.made _ v e
      simp only [b, e, Option.getD_some]
      rw [(good.noted.base C₀ h₀ m₀ v (o ▸ e)).2]; exact cut_cut ..
  let R := keyGap s of (nth n of 6) (nth n of 7)
  have fact {x} (hx : x ∈ s.stored) (e : x.2.1.keyNo = of) : ∃ C ∈ crowds s w ds, ∃ d, Wrote g s C x d ∧ ∃ c, c 0 = b ∧
      ∀ j ∈ G.members x.2.1.committee \ G.corrupt, C.record d (C.E j) = curve (G.f x.2.1.committee) c (G.point j) := by
    obtain ⟨C, hC, d, h⟩ := wrote T hx
    obtain ⟨v, hv, -, c, c0, hc⟩ := clean' hG good un hC h
    obtain ⟨t, f⟩ := Tags.home_eq hG good.well hC hx h
    rw [h.of, e] at hv
    exact ⟨C, hC, d, h, c, by simp only [b, hv, c0, Option.getD_some], t ▸ f ▸ hc⟩
  refine no ⟨b + R, tagged_recGap _ _ _ cb, fun x' hx' e a' ha' na sa m => ?_, fun x' hx' e => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := member_recs hx'
    obtain ⟨a, ha, rfl⟩ := member_runs ha'
    obtain ⟨C, hC, d, h, c, c0, hc⟩ := fact hx e
    obtain ⟨ta, -, oa⟩ := own_of T hC h.plain ha (na.trans h.no.symm)
    obtain ⟨ρ, t⟩ : ∃ ρ, C.t = .keygen ρ := by
      change a.transcript.task matches .keygen _ at m
      rw [ta] at m; revert m; cases C.t <;> simp
    refine ⟨fun k => cut (2944, 1280) (c k), ?_, fun y' hy' ny _ => ?_⟩
    · show cut _ (c 0) = _
      rw [c0, show b + R = b + (1 : Twin) • R by rw [one_smul]]; exact (cut_gap ..).symm
    obtain ⟨y, hy, rfl⟩ := member_runs hy'
    obtain ⟨ty, sy, oy⟩ := own_of T hC h.plain hy (ny.trans h.no.symm)
    have hon : y.party ∈ G.members x.2.1.committee \ G.corrupt := by
      rw [← (Tags.home_eq hG good.well hC hx h).1, t, testers_make]; rw [t] at sy; simpa [Task.parties, Task.receivers] using sy
    have := congrArg (cutL (2944, 1280)) (hc _ hon)
    rw [map_curve', cutL_apply, record_make t, ← cut_moved _ (C.E x.1)] at this
    refine Eq.trans ?_ this
    rw [cut_add, cut_add, ← cutL_apply _ (_ - _), ← cutL_apply _ (_ - _), map_sub, map_sub, cutL_apply, cutL_apply, cutL_apply, cutL_apply,
      cut_gap, (held_gap good ha m _).2, (held_gap good hy (by rw [ty, t]) _).2, held_congr oa, held_congr oy, h.share, record_make t,
      show a.party = x.1 from sa]
  · obtain ⟨x, hx, rfl⟩ := member_recs hx'
    obtain ⟨C, hC, d, h, c, c0, hc⟩ := fact hx e
    obtain ⟨z, hz⟩ := (zAt_deg hG x.2.1.committee).map (LinearMap.toSpanSingleton Twin Vals R)
    have z0 : z 0 = R := by rw [← curve_at_zero (G.f x.2.1.committee) z, ← hz]; show zAt G _ 0 • R = R; rw [zAt_zero, one_smul]
    refine ⟨c + z, by rw [Pi.add_apply, c0, z0], fun j hj y' hy' => ?_⟩
    obtain ⟨y, hy, ey⟩ := member_recs hy'
    obtain ⟨rfl, ek, rfl⟩ : j = y.1 ∧ x.2.1 = y.2.1 ∧ y' = _ := by simpa only [Prod.mk.injEq] using ey
    obtain ⟨d', h', er⟩ := wrote_same hG T hC h hy (by rw [ek])
    rw [h'.share, (record_same er).1, hc _ hj, ← ek, show x.2.1.keyNo = of from e]
    exact (congrArg (_ + ·) (hz (G.point y.1))).trans (by simp only [curve, Pi.add_apply, smul_add, sum_add_distrib])
end MoulinHelped.Adaptive.Rift
