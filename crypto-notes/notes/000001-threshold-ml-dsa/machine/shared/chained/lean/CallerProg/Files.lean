import CallerProg.Parts
/-! The entries on namings and descriptions. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical

theorem c_naming.answers : Answers c_naming (Test.shows .naming) (Test.reply .naming) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_naming.Gives _ _ (Said pub [] (naming (args pub inp msg priv coins)))
  have e1 : (args pub inp msg priv coins).number = num (slice pub 32 8).toList := congrArg num cut_toList
  have e2 : (args pub inp msg priv coins).at fText = (slice pub 64 64).toList := cut_toList
  have e4 : SHEET = SHEET := rfl
  have e5 : oText = oText := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  conv at e5 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  unfold naming Args.text
  rw [e1, e2]
  vc_start
  vc
  · exact Said.no (List.prefix_refl _) (by rw [guard_neg (by simpa [e4] using hc)]; rfl) (Nat.le_refl _) (slice_wr_one (by simp)) rfl
  · refine Said.no (List.prefix_refl _) ?_ (by decide) (slice_wr_one (by simp)) rfl
    have := h_c_text.2.2.1 hc
    rw [h_c_num.1, ← e5] at this
    rw [guard_pos (by simp; omega)]
    exact bind_none (o := file pub.toList oText 32768) this
  · obtain ⟨t, n, f1, f4, -, f6⟩ := h_c_text.2.2.2 hc
    rw [h_c_num.1] at f4
    refine Said.yes (List.prefix_refl _) (by rw [guard_pos (by simp; omega), e5, f1]; simp only [Option.bind_eq_bind, Option.bind_some, f4]; rfl) ?_
    rw [← f6, bcongr vec_eq.symm, ← h_c_same]
    refine congrArg (fun y => [Ev.commit (pub.toList, []), .reply y []]) ?_
    refine (congrArg Array.toList (slice_all (n := 1 + (1 + 64)) (by simp)).symm).trans ?_
    rw [toList_slice_add, toList_slice_add]
    simp (disch := (try simp only [size_splice, size_wr, size_zeros]); omega) only [toList_slice_add, Nat.reduceAdd, Nat.zero_add, slice_splice_out, slice_splice_same,
      slice_wr_out, slice_wr_one, List.cons_append, List.nil_append]
  · have := h_c_num.2; rw [size_slice (by omega)] at this; omega

theorem committee_none {x : Args} (h : ∀ t r n, x.text = some t → x.desc = some r → named x.number t = some n → ¬ Described x.number r) : committee x = none := by
  unfold committee
  by_cases k : x.pub.length = SHEET
  · rw [guard_pos k]
    cases e : x.text with
    | none => rfl
    | some t => cases f : x.desc with
      | none => rfl
      | some r => cases g : named x.number t with
        | none => simp only [Option.bind_eq_bind, Option.bind_some, g]; rfl
        | some n => simp only [Option.bind_eq_bind, Option.bind_some, g]; rw [guard_neg fun y => h t r n e f g y.1]; rfl
  · rw [guard_neg k]; rfl
theorem committee_eq {x : Args} {t r : Bytes} {n : Naming} (hs : x.pub.length = SHEET) (ht : x.text = some t) (hr : x.desc = some r)
    (hn : named x.number t = some n) (hd : Described x.number r) : committee x =
    if (x.byte fThere ≠ 0 → (keys (r.drop 11) (r.getD 10 0))[x.byte fMe]? = some (x.at fEk)) ∧ (x.byte fKnown ≠ 0 → sha3 t = x.at fText) then
      some (1 :: word t r ++ marked (mark x) (word t r), []) else none := by
  unfold committee
  rw [guard_pos hs, ht, hr]
  simp only [Option.bind_eq_bind, Option.bind_some, hn]
  exact guard_bind (and_iff_right hd)
theorem c_committee.answers : Answers c_committee (Test.shows .committee) (Test.reply .committee) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_committee.Gives _ _ (Said pub [] (committee (args pub inp msg priv coins)))
  have e1 : (args pub inp msg priv coins).number = num (slice pub 32 8).toList := congrArg num cut_toList
  have e2 : (args pub inp msg priv coins).at fText = (slice pub 64 64).toList := cut_toList
  have e3 : (args pub inp msg priv coins).byte fMe = rd pub 40 := getD_toList
  have e6 : (args pub inp msg priv coins).byte fThere = rd pub 41 := getD_toList
  have e0 : (args pub inp msg priv coins).byte fKnown = rd pub 45 := getD_toList
  have e7 : (args pub inp msg priv coins).at fEk = (slice pub (448 + PK) EK).toList := cut_toList
  have e8 : mark (args pub inp msg priv coins) = (slice pub 0 ML).toList := take_toList
  have e4 : SHEET = SHEET := rfl
  have e5 : oText = oText := rfl
  have e9 : oDesc = oDesc := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  conv at e5 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  conv at e9 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  simp only [PK, EK, ML, Nat.reduceAdd] at e7 e8
  have no := @committee_none (args pub inp msg priv coins)
  have eq := @committee_eq (args pub inp msg priv coins)
  unfold Args.text Args.desc at no eq
  rw [e1, e5, e9] at no eq
  rw [e2, e3, e6, e7, e8, e0] at eq
  vc_start
  vc_step 1
  · vc
    exact Said.no (List.prefix_refl _) (by unfold committee; rw [guard_neg (by simpa [e4] using hc)]; rfl) (Nat.le_refl _) (slice_wr_one (by simp)) rfl
  vc_step 2
  obtain ⟨n1, n2⟩ := h_c_num
  rw [size_slice (by omega)] at n2
  rw [← n1] at no eq
  vc_step 2
  · vc
    refine Said.no (List.prefix_refl _) (no fun t r n h1 _ h2 _ => ?_) (by decide) (slice_wr_one (by simp)) rfl
    have := h_c_text.2.2.1 hc
    rw [h1, Option.bind_some, h2] at this
    cases this
  obtain ⟨t1, t3, -, t4⟩ := h_c_text
  obtain ⟨t, n, f1, f4, -, f6⟩ := t4 hc
  vc_step 2
  obtain ⟨d1, d2, d3, d4⟩ := h_c_described
  vc_step 1
  · vc
    exact Said.no (List.prefix_refl _) (no fun t' r n _ h2 _ => d3 hc r h2) (by decide) (slice_wr_one (by simp)) rfl
  obtain ⟨d0, d4, d5, -, d7, d8, d6⟩ := d4 (by omega)
  replace eq := eq (by simp; omega) f1 d4 f4 d5
  replace d6 := d6 t f6
  rw [d7, d8] at eq
  generalize (slice pub _ (11 + EK * _)).toList = r at *
  have km := c_mine.spec O (rd pub 40) pub (slice pub (448 + PK) EK) (by omega) (size_slice (by simp only [PK, EK]; omega)) (e9 ▸ d0) bp bp.slice
  rw [e9] at km
  simp only [PK, EK, Nat.reduceAdd] at km eq
  generalize keys _ _ = K at km eq
  vc_step 1
  vc_cut ok = bit (rd pub 41 ≠ 0 → K[rd pub 40]? = some (slice pub (448 + PK) EK).toList)
  · vc_split
    · vc_call km
      vc
      exact h_c_mine.trans (bcongr (by simp [hc, PK, EK]))
    · vc
      exact (show ok = 1 by omega).trans (bit_pos fun y => absurd y hc).symm
  vc_cut ok = bit ((rd pub 41 ≠ 0 → K[rd pub 40]? = some (slice pub (448 + PK) EK).toList) ∧ (rd pub 45 ≠ 0 → sha3 t = (slice pub 64 64).toList))
  · vc
    · rw [hok, hcut, h_c_same, band]
      exact bcongr (by rw [← f6, ← vec_eq]; simp [hc])
    · exact hcut.trans (bcongr (by simp [show rd pub 45 = 0 by omega]))
  vc_step 1
  · vc
    exact Said.no (List.prefix_refl _) (eq.trans (if_neg (bit_eq_zero.1 (hcut.symm.trans hc)))) (by decide) (slice_wr_one (by simp)) rfl
  vc
  refine Said.yes (List.prefix_refl _) (eq.trans (if_pos (Classical.not_not.1 fun y => hc (hcut.trans (bit_neg y))))) ?_
  rw [← d6, marked, ← h_c_sha3.1]
  refine congrArg (fun y => [Ev.commit (pub.toList, []), .reply y []]) ?_
  refine (congrArg Array.toList (slice_all (n := 1 + (64 + 64)) (by simp)).symm).trans ?_
  rw [toList_slice_add, toList_slice_add]
  simp (disch := (try simp only [size_splice, size_wr, size_zeros]); omega) only [toList_slice_add, Nat.reduceAdd, Nat.zero_add, slice_splice_out, slice_splice_same,
    slice_wr_out, slice_wr_one, List.cons_append, List.nil_append]
end Threshold.CCode
