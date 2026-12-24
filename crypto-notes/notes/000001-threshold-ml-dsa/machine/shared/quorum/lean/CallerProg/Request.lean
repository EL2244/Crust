import CallerProg.Link
/-! The entries on stored shares and on requests. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem c_share.answers : Answers c_share (Test.shows .share) (Test.reply .share) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_share.Gives _ _ (Said pub (showsStored (args pub inp msg priv coins) priv.toList) (share (args pub inp msg priv coins)))
  generalize hx : args pub inp msg priv coins = x
  have hp : x.pub = pub.toList := hx ▸ rfl
  have hm : x.msg = msg.toList := hx ▸ rfl
  have hs : x.priv = priv.toList := hx ▸ rfl
  obtain ⟨e1, -, e2, e3, -⟩ := head_eq hp
  have e4 : SHEET = SHEET := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  unfold share
  rw [hp, hm, hs, length_toList', length_toList', take_toList, cut_toList]
  vc_start
  vc
  rotate_right 2
  · have := four h_c_num.2; have := four h_c_num_0.2; omega
  · split <;> omega
  iterate 3 exact Said.no (shown := []) List.nil_prefix (by rw [guard_neg (by omega)]; rfl) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  all_goals
    obtain ⟨k1, k2, -, -, k3⟩ := h_c_stored
    rw [guard_pos (by omega), e1, ← he, e2, ← h_c_num_0.1, k3, k1]
  · exact Said.no List.prefix_rfl (by rw [if_neg hc]; rfl) (c := 22 - 6 * ok) (by omega) rfl (by rw [slice_wr_one (by simp)]; simp)
  · refine Said.yes List.prefix_rfl (by rw [if_pos (by omega)]; rfl) ?_
    rw [toList_first (n := FP) (by simp only [size_splice, size_zeros, FP]), slice_splice_same sz_a' (by simp)]; simp
theorem testBit_iff {a i : Nat} : a / 2 ^ i % 2 ^ 1 = 1 ↔ a.testBit i = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
theorem c_members.spec (a A : Vec) (sa : a.size = 540) (sA : A.size = 16) (ba : Bnd a 256) (bA : Bnd A 256) : c_members.Does O [] [a, A] fun r out =>
    r ≤ 512 ∧ (slice (out 0) 0 r).toList = if members A.toList = [] then str "-" else indices (members A.toList) := by
  unfold members
  vc_start
  vc
  vc_for n ≤ i ∧ Bnd s 256 ∧ s.toList.take n = (List.range i).filter fun i => (A.toList.getD (i / 8) 0).testBit (i % 8)
  · exact ⟨by omega, Bnd.zeros (by decide), rfl⟩
  · vc
    · refine ⟨by omega, inv.2.1.wr (by omega), ?_⟩
      rw [hn, take_wr_succ (by omega), inv.2.2, List.range_succ, List.filter_append, List.filter_cons_of_pos (by rw [getD_toList]; exact testBit_iff.1 hc)]; rfl
    · refine ⟨by omega, inv.2.1, ?_⟩
      rw [inv.2.2, List.range_succ, List.filter_append, List.filter_cons_of_neg (by rw [getD_toList]; exact mt testBit_iff.2 hc)]; simp
  obtain ⟨i1, i2, i3⟩ := inv
  rw [← i3]
  vc
  · exact ⟨by omega, by rw [slice_wr_one (by omega), hc]; rfl⟩
  · rw [size_slice (by omega), ← take_toList] at h_c_list
    refine ⟨by omega, ?_⟩
    rw [← take_toList, h_c_list.2.2.1, if_neg fun k => by have := congrArg List.length k; rw [List.length_take, length_toList', List.length_nil] at this; omega]

/-- The further tests on the line M of a test. -/
def Passes (x : Args) (M : Bytes) : Prop := ∃ t r n report, x.text = some t ∧ x.desc = some r ∧ described x.number t r = some n ∧
  (file x.pub oReport (256 + PK)).bind (opened none (192 + PK)) = some report ∧ M = testLine x.number (x.at fName) (x.at fText) ∧ sha3 t = x.at fText ∧
  report.take 64 = x.at fName ∧ cut report (64 + PK) 64 = marked (mark x) (word t r)
theorem described_named {d : Nat} {t r : Bytes} {n : Naming} (h : described d t r = some n) : named d t = some n := by
  unfold described at h
  cases k : named d t with
  | none => rw [k] at h; cases h
  | some m =>
    simp only [k, Option.bind_eq_bind, Option.bind_some, guard_bind Iff.rfl] at h
    split at h
    · exact h
    · cases h
theorem c_test.spec (pub M : Vec) (x : Args) (hx : x.pub = pub.toList) (hs : pub.size = SHEET) (bp : Bnd pub 256) (bM : Bnd M 256) :
    c_test.Does O [] [pub, M] fun r _ => (r = 1 ∨ r = 16 ∨ r = 17) ∧ (r = 1 ↔ Passes x M.toList) := by
  have e1 : x.number = num (slice pub 32 8).toList := congrArg num (at_eq hx fNumber)
  have e2 : x.at fText = (slice pub 64 64).toList := at_eq hx _
  have e3 : x.at fName = (slice pub 384 64).toList := at_eq hx _
  have e4 : mark x = (slice pub 0 ML).toList := by rw [mark, hx, take_toList]
  have d8 : num (slice pub 32 8).toList < 2 ^ 64 := Nat.lt_of_lt_of_le (num_lt fun _ => bp.slice.mem)
    (Nat.pow_le_pow_right (n := 256) (j := 8) (by decide) (by simpa using size_slice_le))
  unfold Passes Args.text Args.desc
  rw [e1, e2, e3, e4, hx]
  sheet at hs ⊢
  vc_start
  vc
  rotate_left
  · exact ⟨by omega, nofun, fun ⟨_, _, _, _, _, _, _, _, k, _⟩ => absurd (h_c_tested.trans (bit_pos (h_c_num.1 ▸ k))) hc⟩
  rw [← h_c_num.1]
  obtain ⟨t1, t2, t3, t4, t5⟩ := h_c_text
  vc_split
  · have o1 : ok_0 = 1 ∧ th = slice pub 64 64 := by
      rw [hok, h_c_same, and_bit t1 Iff.rfl] at hc; exact bit_eq_one.1 hc
    obtain ⟨t, n, f1, -, -, f2, f3, f4⟩ := t5 o1.1
    vc
    all_goals obtain ⟨d1, d2⟩ := h_c_described.2.2 t n f2 f3.head f4
    · obtain ⟨g1, g2, g3⟩ := d2 hc
      have k : ok = 1 ↔ c_opens_r = 1 ∧ c_same_r_2 = 1 ∧ c_same_r_3 = 1 := by
        rw [hok, h_c_same, h_c_same_1, and_bit h_c_opens.1 Iff.rfl, bit_and, bit_eq_one, bit_eq_one, bit_eq_one, and_assoc]
      rw [h_c_same, h_c_same_1, bit_eq_one, bit_eq_one, vec_eq, vec_eq, h_c_sha3.1, g3] at k
      refine ⟨by split at hr <;> omega, Iff.trans (by split at hr <;> omega) (k.trans ⟨fun ⟨a, b, c⟩ => ?_, fun ⟨t', r', _, rep, a, b, _, c, _, _, y, z⟩ => ?_⟩)⟩
      · refine ⟨t, _, n, _, f1, g1, g2, h_c_opens.2.trans (if_pos a), bit_eq_one.1 (h_c_tested.symm.trans hc_0), f4.symm.trans (vec_eq.1 o1.2), ?_, ?_⟩
        · rw [take_toList, slice_slice (by omega)]; exact b
        · rw [cut_toList, slice_slice (by omega)]; exact c
      · obtain rfl := Option.some.inj (f1.symm.trans a)
        obtain rfl := Option.some.inj (g1.symm.trans b)
        have c' := h_c_opens.2.symm.trans c
        split at c'
        · rename_i w
          obtain rfl := Option.some.inj c'
          rw [take_toList, slice_slice (by omega)] at y
          rw [cut_toList, slice_slice (by omega)] at z
          exact ⟨w, y, z⟩
        · cases c'
    · refine ⟨by omega, nofun, fun ⟨t', r, _, _, a, b, c, _⟩ => ?_⟩
      obtain rfl := Option.some.inj (f1.symm.trans a)
      have := d1 (by omega)
      rw [show file pub.toList _ DESC = _ from b, Option.bind_some, c] at this; cases this
  · vc
    all_goals try omega
    refine ⟨by omega, nofun, fun ⟨t, r, n, _, a, b, c, _, _, e, _⟩ => absurd (show ok = 1 from ?_) (by omega)⟩
    have o : ok_0 = 1 := Classical.not_not.1 fun y => by
      have := t4 (by omega)
      rw [a, Option.bind_some, described_named c] at this; cases this
    obtain ⟨t', n, f1, -, -, -, -, f4⟩ := t5 o
    obtain rfl := Option.some.inj (f1.symm.trans a)
    rw [hok, o, h_c_same, bit_pos (vec_eq.2 (f4.trans e))]; rfl
theorem passes_eq (x : Args) (M a : Bytes) : (do
      let t ← x.text
      let r ← x.desc
      let _ ← described x.number t r
      let report ← (file x.pub oReport (256 + PK)).bind (opened none (192 + PK))
      guard (M = testLine x.number (x.at fName) (x.at fText) ∧ sha3 t = x.at fText ∧
        report.take 64 = x.at fName ∧ cut report (64 + PK) 64 = marked (mark x) (word t r))
      pure (a, [])) = if Passes x M then some (a, ([] : Bytes)) else none := by
  unfold Passes
  split
  · rename_i h
    obtain ⟨t, r, n, rep, h1, h2, h3, h4, h5⟩ := h
    simp only [h1, h2, h3, h4, Option.bind_eq_bind, Option.bind_some]
    rw [guard_pos h5]; rfl
  · rename_i h
    refine Option.eq_none_iff_forall_ne_some.2 fun y e => h ?_
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨t, h1, r, h2, n, h3, rep, h4, _, h5, -⟩ := e
    exact ⟨t, r, n, rep, h1, h2, h3, Option.bind_eq_some_iff.2 h4, Classical.not_not.1 fun k => by rw [guard_neg k] at h5; cases h5⟩
theorem mem_members {A : Bytes} {i : Nat} : i ∈ members A ↔ i < 128 ∧ (A.getD (i / 8) 0).testBit (i % 8) = true := by simp [members]
theorem c_request.answers : Answers c_request (Test.shows .request) (Test.reply .request) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_request.Gives _ _ (Said pub [] (request (args pub inp msg priv coins)))
  generalize hx : args pub inp msg priv coins = x
  have hp : x.pub = pub.toList := hx ▸ rfl
  have hm : x.msg = msg.toList := hx ▸ rfl
  obtain ⟨e1, -, e2, e3, -⟩ := head_eq hp
  have e4 : SHEET = SHEET := rfl
  conv at e4 => rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  unfold request
  simp only [passes_eq, byte_eq hp, at_eq hp fPk, fLive, fKind, fState, fMe]
  simp only [hp, hm, length_toList', cut_toList, drop_toList]
  vc_start
  vc
  rotate_right
  · have := four h_c_num.2; have := four h_c_num_0.2; omega
  iterate 3 exact Said.no (shown := []) List.nil_prefix (by rw [guard_neg (by omega)]; rfl) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  all_goals
    rw [e1, ← he, e2, ← h_c_num_0.1, e3, ← h_c_num.1, show msg.size - (n + 64) = m - 64 by omega]
    have S : c_same_r = bit ((slice msg n 64).toList = sha3 (0 :: 0 :: (slice msg (n + 64) (m - 64)).toList)) :=
      h_c_same.trans (bit_congr (by rw [vec_eq, h_c_sha3.1, toList_zeros]; exact eq_comm))
  · exact Said.no (shown := []) List.nil_prefix (by rw [guard_neg fun y => bit_eq_zero.1 (S ▸ hc) y.2.2.2.1]; rfl) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  rw [guard_pos ⟨by omega, by omega, by omega, Classical.not_not.1 fun y => hc (S.trans (bit_neg y)), by omega⟩, ← ho]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have o1 : o + 16 ≤ msg.size := by split at ho <;> omega
  vc_cut kind = if e = 15 then 4 else if rd pub 40 ∈ members (slice msg o 16).toList then 2 else 3
  · vc
    · have := Nat.mod_lt (rd msg (16 + rd pub 40 / 8) / 2 ^ (rd pub 40 % 8)) (show 0 < 2 ^ 1 by decide)
      have k : rd pub 40 ∈ members (slice msg o 16).toList ↔ rd msg (16 + rd pub 40 / 8) / 2 ^ (rd pub 40 % 8) % 2 ^ 1 = 1 := by
        rw [mem_members, getD_toList, rd_slice_lt (by omega), testBit_iff, ho, if_pos hc_4]; simp [hc]
      rw [if_neg (by omega)]; simp only [k]; split <;> omega
    · rw [if_neg (by omega), if_neg fun y => hc (mem_members.1 y).1]
    · rw [if_pos (by omega)]
  rw [← hcut]
  have k4 : kind ≤ 4 := by rw [hcut]; repeat' split
                           all_goals omega
  have W : (slice c_words.data 49 15).toList = str "test of sharing" := by decide
  vc_step 1
  rw [W] at h_c_starts
  have fin : ∀ {a1 a2 a3 : Vec} {l : Nat}, a1.size = 64 → a2.size = 64 → a3.size = 540 → l ≤ 512 →
      (slice (splice (splice (splice (wr (zeros 669) 0 kind) 1 a1) 65 a2) 129 a3) 0 (129 + l)).toList = kind :: a1.toList ++ a2.toList ++ (slice a3 0 l).toList := by
    intro a1 a2 a3 l s1 s2 s3 hl
    rw [← take_toList, take_splice (by simp; omega) (by omega), take_put (by omega) (by simp), take_put (by omega) (by simp), take_wr_succ (i := 0) (by simp),
      take_toList (a := a3)]; rfl
  vc_split
  · have T := bit_eq_one.1 (h_c_starts.symm.trans hc)
    rw [if_pos (show IsTest _ from T)]
    vc_call c_test.spec O pub _ x hp (by omega) bp bm.slice
    vc
    · exact Said.no (shown := []) List.nil_prefix (if_neg (mt h_c_test.2.2 hc)) (c := r) (by omega) (slice_wr_one (by simp)) rfl
    · refine Said.yes (shown := []) List.nil_prefix (if_pos (h_c_test.2.1 (by omega))) ?_
      rw [fin sz_a'_0 sz_a'_1 sz_a' h_c_members.1, h_c_sha3.1, h_c_sha3_1.1, h_c_members.2]; simp; rfl
  · rw [if_neg (show ¬ IsTest _ from fun y => hc (h_c_starts.trans (bit_pos y)))]
    vc
    · exact Said.yes (shown := []) List.nil_prefix (by rw [if_pos hc]; rfl) (by rw [slice_wr_one (by simp)]; rfl)
    · refine Said.yes (shown := []) List.nil_prefix (by rw [if_neg hc]; rfl) ?_
      rw [fin sz_a'_0 sz_a'_1 sz_a' h_c_members.1, h_c_sha3.1, h_c_sha3_1.1, h_c_members.2]; simp; rfl
end Threshold.CCode
