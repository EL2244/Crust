import CallerProg.Parts
/-! The entries on namings and descriptions. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem c_operator.spec (k : Nat) (a pub p hd : Vec) (n : Naming) (t : Bytes) (sa : a.size = 100) (hs : pub.size = SHEET) (sp : p.size = 260)
    (ok : n.Ok) (h : Laid n t p hd) (ht : t = (slice pub (oText + 8) t.length).toList) (lt : t.length ≤ 32768) (hk : k = n.own.N) (bp : Bnd pub 256) :
    c_operator.Does O [k] [a, pub, p] fun r out => r ≤ 100 ∧ (slice (out 0) 0 r).toList = n.operators.getD (rd pub fMe) [] := by
  have f := h.fit.small
  have e : ∀ i < k, rd p (5 + 2 * i) ≤ 100 ∧ rd p (4 + 2 * i) + rd p (5 + 2 * i) ≤ 32768 ∧
      (slice pub (oText + 8 + rd p (4 + 2 * i)) (rd p (5 + 2 * i))).toList = n.operators.getD i [] := fun i hi => by
    obtain ⟨a, b, c⟩ := h.ops i (hk ▸ hi)
    rw [ht, cut_toList, slice_slice b] at c
    exact ⟨a, by omega, c⟩
  have z : n.operators.length = k := hk ▸ ok.2.2.2.2.2.2.2
  sheet at hs e ⊢
  vc_start
  vc_step 1
  vc_split
  · obtain ⟨e1, e2, e3⟩ := e _ hc
    vc
    subst hl
    exact ⟨e1, by rw [slice_splice_same (size_slice (by omega)) (by omega), e3]⟩
  · vc
    exact ⟨by omega, by rw [slice_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl⟩

theorem c_naming.answers : Answers c_naming (Test.shows .naming) (Test.reply .naming) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_naming.Gives _ _ (Said pub [] (naming (args pub inp msg priv coins)))
  have e1 : (args pub inp msg priv coins).number = num (slice pub 32 8).toList := congrArg num cut_toList
  have e2 : (args pub inp msg priv coins).at fText = (slice pub 64 64).toList := cut_toList
  have e3 : (args pub inp msg priv coins).byte fMe = rd pub fMe := getD_toList
  have e4 : SHEET = SHEET := rfl
  have e5 : oText = oText := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  conv at e5 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  unfold naming Args.text
  rw [e1, e2, e3]
  vc_start
  vc
  · exact Said.no (List.prefix_refl _) (by rw [guard_neg (by simpa [e4] using hc)]; rfl) (Nat.le_refl _) (slice_wr_one (by simp)) rfl
  · refine Said.no (List.prefix_refl _) ?_ (by decide) (slice_wr_one (by simp)) rfl
    have := h_c_text.2.2.2.1 hc
    rw [h_c_num.1, ← e5] at this
    rw [guard_pos (by simp; omega)]
    exact bind_none (o := file pub.toList oText 32768) this
  · obtain ⟨t1, t2, t3, -, t4⟩ := h_c_text
    obtain ⟨t, n, f1, f2, f3, f4, f5, f6⟩ := t4 (by omega)
    have hN : rd hd 2 = n.own.N := by rw [rd_of_toList f5.head]; rfl
    vc_call (c_operator.spec O _ _ pub p hd n t size_zeros (by omega) sz_p (named_some.1 f4).1 f5 (e5 ▸ f2) f3 hN bp)
    vc
    obtain ⟨o1, o2⟩ := h_c_operator
    rw [h_c_num.1] at f4
    refine Said.yes (List.prefix_refl _) (by rw [guard_pos (by simp; omega), e5, f1]; simp only [Option.bind_eq_bind, Option.bind_some, f4]; rfl) ?_
    rw [← f6, ← f5.head, ← o2, bcongr vec_eq.symm, ← h_c_same]
    congr 3
    rw [show 70 + l = 1 + (1 + (64 + (4 + l))) by omega]
    simp (disch := (try simp only [size_splice, size_wr, size_zeros]); omega) only [toList_slice_add, Nat.reduceAdd, Nat.zero_add, slice_splice_out, slice_splice_same,
      slice_wr_out, slice_wr_one, slice_splice_in, Nat.sub_self, List.cons_append, List.nil_append, List.append_assoc]
  · have := h_c_num.2; rw [size_slice (by omega)] at this; omega

theorem committee_none {x : Args} (h : ∀ t r, x.text = some t → x.desc = some r → described x.number t r = none) : committee x = none := by
  unfold committee
  by_cases k : x.pub.length = SHEET
  · rw [guard_pos k]
    cases e : x.text with
    | none => rfl
    | some t => cases f : x.desc with
      | none => rfl
      | some r => simp only [Option.bind_eq_bind, Option.bind_some, h t r e f]; rfl
  · rw [guard_neg k]; rfl
theorem committee_eq {x : Args} {t r : Bytes} {n : Naming} (hs : x.pub.length = SHEET) (ht : x.text = some t) (hr : x.desc = some r)
    (hn : described x.number t r = some n) : committee x =
    if x.byte fThere ≠ 0 → (keys (r.drop 12) n.own.N)[x.byte fMe]? = some (x.at fEk) ∧ sha3 t = x.at fText then
      some (1 :: word t r ++ marked (mark x) (word t r) ++ sha3 t ++ n.operators.getD (x.byte fMe) [], []) else none := by
  unfold committee mine
  rw [guard_pos hs, ht, hr]
  simp only [Option.bind_eq_bind, Option.bind_some, hn]
  refine guard_bind (imp_congr_right fun _ => ?_)
  rw [guard_bind .rfl]; split <;> simp [*]
theorem c_committee.answers : Answers c_committee (Test.shows .committee) (Test.reply .committee) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_committee.Gives _ _ (Said pub [] (committee (args pub inp msg priv coins)))
  have e1 : (args pub inp msg priv coins).number = num (slice pub 32 8).toList := congrArg num cut_toList
  have e2 : (args pub inp msg priv coins).at fText = (slice pub 64 64).toList := cut_toList
  have e3 : (args pub inp msg priv coins).byte fMe = rd pub fMe := getD_toList
  have e6 : (args pub inp msg priv coins).byte fThere = rd pub 41 := getD_toList
  have e7 : (args pub inp msg priv coins).at fEk = (slice pub (448 + PK) EK).toList := cut_toList
  have e8 : mark (args pub inp msg priv coins) = (slice pub 0 ML).toList := take_toList
  have e4 : SHEET = SHEET := rfl
  have e5 : oText = oText := rfl
  have e9 : oDesc = oDesc ∧ DESC = DESC := ⟨rfl, rfl⟩
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  conv at e5 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  conv at e9 => congr <;> rhs <;> simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  simp only [PK, EK, ML, Nat.reduceAdd] at e7 e8
  have no := @committee_none (args pub inp msg priv coins)
  have eq := @committee_eq (args pub inp msg priv coins)
  unfold Args.text Args.desc at no eq
  rw [e1, e5, e9.1] at no eq
  rw [e2, e3, e6, e7, e8] at eq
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
    refine Said.no (List.prefix_refl _) (no fun t r h1 _ => ?_) (by decide) (slice_wr_one (by simp)) rfl
    have := h_c_text.2.2.2.1 hc
    rw [h1, Option.bind_some] at this
    unfold described; rw [this]; rfl
  obtain ⟨t1, t2, t3, -, t4⟩ := h_c_text
  obtain ⟨t, n, f1, f2, f3, f4, f5, f6⟩ := t4 (by omega)
  have hN : rd hd 2 = n.own.N := by rw [rd_of_toList f5.head]; rfl
  have := f5.fit.small
  vc_step 2
  obtain ⟨d1, d2, d3⟩ := h_c_described
  obtain ⟨d3, d4⟩ := d3 t n f4 f5.head f6
  vc_step 1
  · vc
    refine Said.no (List.prefix_refl _) (no fun t' r h1 h2 => ?_) (by decide) (slice_wr_one (by simp)) rfl
    obtain rfl := Option.some.inj (f1.symm.trans h1)
    have := d3 hc
    rwa [h2] at this
  obtain ⟨d4, d5, d6⟩ := d4 (by omega)
  replace eq := eq (by simp; omega) f1 d4 d5
  generalize hr : (slice pub _ (12 + EK * n.own.N)).toList = r at *
  vc_step 1
  vc_cut ok = bit (rd pub 41 ≠ 0 → (keys (r.drop 12) n.own.N)[rd pub fMe]? = some (slice pub (448 + PK) EK).toList ∧ sha3 t = (slice pub 64 64).toList)
  · vc
    · rw [hok, h_c_mine, h_c_same, band]
      refine bcongr ?_
      rw [hN, e9.1, hr, ← f6, ← vec_eq]; simp [hc, PK, EK]
    · exact (show ok = 1 by omega).trans (bit_pos fun y => absurd y hc).symm
  vc_step 1
  · vc
    exact Said.no (List.prefix_refl _) (eq.trans (if_neg (bit_eq_zero.1 (hcut.symm.trans hc)))) (by decide) (slice_wr_one (by simp)) rfl
  vc_step 1
  vc_call (c_operator.spec O _ _ pub p hd n t size_zeros (by omega) sz_p (named_some.1 f4).1 f5 (e5 ▸ f2) f3 hN bp)
  vc
  obtain ⟨o1, o2⟩ := h_c_operator
  refine Said.yes (List.prefix_refl _) (eq.trans (if_pos (Classical.not_not.1 fun y => hc (hcut.trans (bit_neg y))))) ?_
  rw [← d6, ← f6, ← o2, marked, ← h_c_sha3.1]
  refine congrArg (fun y => [Ev.commit (pub.toList, []), .reply y []]) ?_
  rw [show 193 + l = 1 + (64 + (64 + (64 + l))) by omega]
  simp (disch := (try simp only [size_splice, size_wr, size_zeros]); omega) only [toList_slice_add, Nat.reduceAdd, Nat.zero_add, slice_splice_out, slice_splice_same,
    slice_wr_out, slice_wr_one, slice_splice_in, Nat.sub_self, List.cons_append, List.nil_append, List.append_assoc]
end Threshold.CCode
