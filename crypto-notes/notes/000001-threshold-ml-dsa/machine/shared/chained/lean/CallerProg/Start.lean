import CallerProg.Run
/-! The entry that decides a start. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical

/-- The first tests of a start. -/
def Opens (x : Args) : Prop := x.pub.length = SHEET ∧ x.entry ∈ [1, 2, 3, 4] ∧ (x.entry ≠ 1 → x.inp.getD 67 0 ≤ 128 ∧ 68 + x.inp.getD 67 0 ≤ x.inp.length)
theorem second {a b : Bytes} : (a, b).2 = b := rfl
theorem start_none {x : Args} (h : task x = none) : start x = none := by rw [start, h]; rfl
theorem task_shut {x : Args} (h : ¬ Opens x) : task x = none := by unfold Opens at h; rw [task, guard_neg h]; rfl
theorem task_eq {x : Args} (h : Opens x) : task x = (secret (mark x) x.priv).bind fun s =>
    (if x.entry = 2 then some (none, none) else sides x s).bind fun y => some ⟨s, y.1, y.2⟩ := by unfold Opens at h; rw [task, guard_pos h]; rfl
/-- A start after the approval and the tests on bound numbers. -/
noncomputable def late (x : Args) (k : Task) : Option (Bytes × Bytes) :=
  (if x.entry ∈ [2, 3] then stored x k else some ([k.s.index], [])).bind fun s => (shape x k (Sizes.read (s.1.drop (FP - 4)))).bind fun h =>
    if Later (file x.pub oPeriod 72) (num (x.at fNow)) then
      let who := if x.entry = 2 then indices (cut x.inp 68 (h.getD 7 0)) else []
      some (1 :: k.s.index :: k.s.text ++ h ++ markedOf x k.own ++ markedOf x k.other ++ le 2 who.length ++ who ++
        (k.s.ek ++ s.1 ++ descOf k.own ++ descOf k.other), k.s.sk ++ s.2) else none
theorem start_eq {x : Args} {k : Task} (h : task x = some k) : start x = if x.entry ≠ 2 ∧ x.at fYes ≠ sha3 (line x k) then
    some (2 :: k.s.index :: k.s.text ++ hashOf k.own ++ hashOf k.other ++ sha3 (line x k) ++ line x k, []) else
    if (k.own.isSome → Bound (file x.pub oBound 128) (hashOf k.own)) ∧ (k.other.isSome → Bound (file x.pub oBound2 128) (hashOf k.other)) then late x k else none := by
  rw [start, h, Option.bind_eq_bind, Option.bind_some]
  split
  · rfl
  · by_cases b : (k.own.isSome → Bound (file x.pub oBound 128) (hashOf k.own)) ∧ (k.other.isSome → Bound (file x.pub oBound2 128) (hashOf k.other))
    · rw [if_pos b, guard_pos b]
      simp only [late, Option.bind_eq_bind, Option.bind_some, guard_bind Iff.rfl]
    · rw [if_neg b, guard_neg b]; rfl
theorem c_start.answers : Answers c_start (Test.shows .start) (Test.reply .start) := by
  refine answers_of (fun _ _ _ _ _ _ => rfl) fun O pub inp msg priv coins ⟨bp, bi, bm, bs, bc, lp, li, lm, ls, lc⟩ => ?_
  show c_start.Gives _ _ (Said pub (showsSecret priv.toList ++ shows none (FP + FS) coins.toList [(0, FP)]) (start (args pub inp msg priv coins)))
  generalize hx : args pub inp msg priv coins = x
  have hp : x.pub = pub.toList := hx ▸ rfl
  have hi : x.inp = inp.toList := hx ▸ rfl
  have hs : x.priv = priv.toList := hx ▸ rfl
  have hk : x.coins = coins.toList := hx ▸ rfl
  obtain ⟨e1, e2, e3⟩ := head_eq hp
  have em : mark x = (slice pub 0 ML).toList := by rw [mark, hp, take_toList]
  have pl : SHEET = SHEET ∧ oBound = oBound ∧ oBound2 = oBound2 ∧ oPeriod = oPeriod := ⟨rfl, rfl, rfl, rfl⟩
  conv at pl => congr; (· rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]); congr; (· rhs; simp only [places, EK, PK, Nat.reduceAdd]); congr <;> (rhs; simp only [places, EK, PK, Nat.reduceAdd])
  have op : Opens x ↔ pub.size = SHEET ∧ (1 ≤ rd pub 336 ∧ rd pub 336 ≤ 4) ∧ (rd pub 336 ≠ 1 → rd inp 67 ≤ 128 ∧ 68 + rd inp 67 ≤ inp.size) := by
    simp only [Opens, hp, hi, e1, length_toList', getD_toList, List.mem_cons, List.not_mem_nil, or_false]; omega
  have zb : ∀ n, Bnd (zeros n) 256 := fun _ => Bnd.zeros (by decide)
  vc_start
  vc
  iterate 2 exact Said.no (shown := []) List.nil_prefix (start_none (task_shut (mt op.1 (by omega)))) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
  vc_cutE tr = tr₀ ∧ pub = pub₀ ∧ a = a₀ ∧ Opens x
  · vc
    iterate 2 exact Said.no (shown := []) List.nil_prefix (start_none (task_shut (mt op.1 (by omega)))) (Nat.le_refl 16) (slice_wr_one (by simp)) rfl
    all_goals exact ⟨rfl, rfl, op.2 (by omega)⟩
  obtain ⟨rfl, rfl, rfl, o⟩ := hcut
  have o' := op.1 o
  vc_step 1
  obtain ⟨s1, s2, s3, s4, s5⟩ := h_c_secret
  have tk := task_eq o
  rw [em, hs, s5] at tk
  vc_step 1
  · vc
    exact Said.no (List.prefix_append _ _) (start_none (by rw [tk, if_neg (by omega)]; rfl)) (Nat.le_refl 16) rfl (by rw [s1, slice_wr_one (by simp)]; simp)
  rw [if_pos (by omega), Option.bind_some] at tk
  have s6 := s4 (by omega)
  generalize hS : Secret.mk (slice s 0 EK).toList _ _ _ = S at tk
  have S1 : S.ek = (slice s 0 EK).toList := by rw [← hS]
  have S2 : S.index = rd s EK := by rw [← hS]
  have S3 : S.text = (slice s (EK + 1) 64).toList := by rw [← hS]
  have S4 : S.sk = (slice priv EK SK).toList := by rw [← hS]
  have S5 : (slice s EK 65).toList = S.index :: S.text := by rw [S2, S3]; exact slice_cons (by simp only [EK]; omega)
  clear hS s5 s4
  subst s1
  vc
  vc_cutE tr = tr₀ ∧ pub = pub₀ ∧ a = a₀ ∧ Bnd h 256 ∧ ∃ k : Task, k.s = S ∧ start x = late x k ∧ (slice h 0 128).toList = markedOf x k.own ++ markedOf x k.other ∧
    (if e = 1 ∨ e = 4 then Has k.own pub oDesc else k.own = none) ∧ (if e = 3 ∨ e = 4 then Has k.other pub oDesc2 else k.other = none)
  · vc_split
    · vc_call c_run.spec O _ _ pub inp s x S hp hi rfl rfl o'.1 sz_s (by omega) (by omega) li bp bi s3 S1 S2 S3
      obtain ⟨r1, r2, r3, r4, r5⟩ := h_c_run
      rw [e1, if_neg (he ▸ hc)] at tk
      vc_step 1
      · vc
        exact Said.no (List.prefix_append _ _) (start_none (by rw [tk, r4 hc]; rfl)) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by simp)]; simp)
      obtain ⟨A, B, u1, u2, u3, u4, u5, u6, u7, u8⟩ := r5 (by omega)
      rw [u1, Option.bind_some] at tk
      have st := start_eq tk
      rw [← he] at u7 u8
      vc
      rotate_right 2
      · exact eight h_c_num_0.2
      · exact eight h_c_num.2
      all_goals
        have ln : (slice t 0 l).toList = line x ⟨S, A, B⟩ := by
          rw [h_c_line.2.2, line, e1, ← he, e2, e3, hi, em, u4, u5, u6, h_c_num.1, h_c_num_0.1]
        have yy : y.toList = sha3 (line x ⟨S, A, B⟩) := by rw [h_c_sha3.1, ln, List.append_nil]
        have sm : c_same_r = bit (x.at fYes = sha3 (line x ⟨S, A, B⟩)) := h_c_same.trans (bcongr (by rw [vec_eq, yy, at_eq hp]; exact eq_comm))
        have qq : q.toList = hashOf A ++ hashOf B := by rw [toList_split (n := 64) (m := 64) sz_q, u2, u3]
      · refine Said.yes (List.prefix_append _ _) (st.trans (if_pos ⟨by omega, bit_eq_zero.1 (sm ▸ hc)⟩)) ?_
        have := h_c_line.1
        rw [← take_toList, take_put (by omega) (by simp; omega), take_put (by omega) (by simp), take_put (by omega) (by simp), take_put (by omega) (by simp),
          take_wr_succ (i := 0) (by simp), ln, yy, qq, show (slice s _ 65).toList = _ from S5]
        simp
      rw [if_neg fun z => hc (sm.trans (bit_neg z.2))] at st
      vc_cutE tr = tr₀ ∧ pub = pub₀ ∧ a = a₀ ∧ (A.isSome → Bound (file x.pub oBound 128) (hashOf A))
      · vc
        · refine Said.no (List.prefix_append _ _) (st.trans (if_neg fun z => ?_)) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by simp)]; simp)
          rw [if_neg (by omega)] at u7
          exact bit_eq_zero.1 (h_c_bound.symm.trans hc) (by rw [u2, ← pl.2.1, ← hp]; exact z.1 u7.1)
        · exact ⟨rfl, rfl, fun _ => by rw [← u2, pl.2.1, hp]; exact Classical.not_not.1 fun z => hc (h_c_bound.trans (bit_neg z))⟩
        · rw [if_pos (by omega)] at u7
          exact ⟨rfl, rfl, by rw [u7]; nofun⟩
      obtain ⟨rfl, rfl, rfl, bA⟩ := hcut
      have hh : (slice h 0 128).toList = markedOf x A ++ markedOf x B := by rw [show 128 = 64 + 64 from rfl, toList_slice_add, u4, u5]
      have w1 : if e = 1 ∨ e = 4 then Has A pub oDesc else A = none := by
        by_cases z : e = 3
        · rw [if_pos z] at u7; rw [if_neg (by omega)]; exact u7
        · rw [if_neg z] at u7; rw [if_pos (by omega)]; exact u7
      have w2 : if e = 3 ∨ e = 4 then Has B pub oDesc2 else B = none := by
        by_cases z : e = 1
        · rw [if_pos z] at u8; rw [if_neg (by omega)]; exact u8
        · rw [if_neg z] at u8; rw [if_pos (by omega)]; exact u8
      vc
      · refine Said.no (List.prefix_append _ _) (st.trans (if_neg fun z => ?_)) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by simp)]; simp)
        rw [if_neg (by omega)] at u8
        exact bit_eq_zero.1 (h_c_bound.symm.trans hc) (by rw [u3, ← pl.2.2.1, ← hp]; exact z.2 u8.1)
      · exact ⟨rfl, rfl, r3, ⟨S, A, B⟩, rfl, st.trans (if_pos ⟨bA, fun _ => by
          rw [← u3, pl.2.2.1, hp]; exact Classical.not_not.1 fun z => hc (h_c_bound.trans (bit_neg z))⟩), hh, w1, w2⟩
      · rw [if_pos (by omega)] at u8
        exact ⟨rfl, rfl, r3, ⟨S, A, B⟩, rfl, st.trans (if_pos ⟨bA, by rw [u8]; nofun⟩), hh, w1, w2⟩
    · vc
      rw [e1, if_pos (by omega), Option.bind_some] at tk
      refine ⟨rfl, rfl, zb _, ⟨S, none, none⟩, rfl, by rw [start_eq tk, if_neg fun y => y.1 (by omega), if_pos ⟨nofun, nofun⟩], ?_, by rw [if_neg (by omega)], by rw [if_neg (by omega)]⟩
      rw [slice_zeros (by decide), toList_zeros]; rfl
  obtain ⟨rfl, rfl, rfl, bh, K, k1, k2, k3, k4, k5⟩ := hcut
  rw [k2]
  subst k1
  clear tk k2 op
  simp only [EK, SK, ML] at s6
  vc
  vc_cutE pub = pub₀ ∧ a = a₀ ∧ Bnd fp 256 ∧ k ≤ SK + FS ∧ ∃ z : Bytes × Bytes, ∃ l : List Bytes, tr = tr₀ ++ l.map .reveal ∧
    l <+: shows none (FP + FS) coins.toList [(0, FP)] ∧ (if x.entry ∈ [2, 3] then stored x K else some ([K.s.index], [])) = some z ∧
    z.1 = (if e = 2 ∨ e = 3 then fp.toList else [rd s EK]) ∧ (slice b 0 k).toList = K.s.sk ++ z.2
  · vc_split
    · vc_call c_stored.spec O _ _ coins pub _ x K hp hk (hi ▸ take_toList) S2 size_zeros o'.1 (size_slice (by omega)) (zb _) bc bp bi.slice
      obtain ⟨u1, u2, u3, u4, u5⟩ := h_c_stored
      have m : x.entry ∈ [2, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      vc_step 1
      · vc
        refine Said.no List.prefix_rfl (by rw [late, if_pos m, u5, if_neg (by omega)]; rfl) (Nat.le_refl 16) rfl ?_
        rw [slice_wr_one (by simp), u1]; simp
      have := u4 (by omega)
      simp only [FP, FS] at this
      vc
      refine ⟨rfl, rfl, u3, Nat.le_refl _, _, _, by rw [u1], List.prefix_rfl, by rw [if_pos m, u5, if_pos (by omega)], by rw [if_pos (by omega)], ?_⟩
      rw [second, ← take_toList, take_put (by omega) (by simp), take_put (by omega) (by simp), S4, List.take_zero, List.nil_append]
    · vc
      refine ⟨rfl, rfl, zb _, by decide, ([K.s.index], []), [], by simp, List.nil_prefix,
        if_neg (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), by rw [if_neg hc, S2], ?_⟩
      rw [second, ← take_toList, take_put (by omega) (by simp), S4, List.append_nil, List.take_zero, List.nil_append]
  obtain ⟨rfl, rfl, bf, kk, z, l, rfl, l1, z1, z2, z3⟩ := hcut
  have pre : showsSecret priv.toList ++ l <+: showsSecret priv.toList ++ shows none (FP + FS) coins.toList [(0, FP)] := (List.prefix_append_right_inj _).2 l1
  rw [late, z1, Option.bind_some]
  simp only [SK, FS] at kk
  vc_call c_shape.spec O e _ _ _ inp pub x K (Sizes.read (z.1.drop (FP - 4))) (e1.trans he.symm) hi rfl o'.1 bi bp (bf _) (bf _) (by omega) (by omega)
    (fun y => by rw [z2, if_pos y]; simp only [Sizes.read, List.getD_eq_getElem?_getD, List.getElem?_drop, rd_eq, Array.getElem?_toList]; exact ⟨rfl, rfl⟩)
    (fun y => by rw [if_pos y] at k4; exact k4) (fun y => by rw [if_pos y] at k5; exact k5)
  obtain ⟨g1, g2, g3, g4⟩ := h_c_shape
  rw [g4]
  vc
  · exact Said.no pre (by rw [if_neg (by omega)]; rfl) (Nat.le_refl 16) rfl (by rw [slice_wr_one (by simp)]; simp)
  all_goals
    rw [if_pos (show ok = 1 by omega), Option.bind_some]
    rw [h_c_num.1, ← pl.2.2.2, ← hp, show (slice pub 48 8).toList = x.at fNow from (at_eq hp fNow).symm] at h_c_later
  · exact Said.no pre (if_neg (bit_eq_zero.1 (h_c_later.symm.trans hc))) (c := 23) (by decide) rfl (by rw [slice_wr_one (by simp)]; simp)
  vc_call c_form.spec O e _ pub inp s h fp g size_zeros o'.1 sz_s sz_h sz_fp sz_g (zb _) bp bi s3 bh g2 li
    (fun y => by have := g3 (by omega) y; omega) (fun y => by rw [if_pos y] at k4; exact k4.2.1) (fun y => by rw [if_pos y] at k5; exact k5.2.1) _ rfl
  obtain ⟨f1, f2⟩ := h_c_form
  rw [size_zeros] at f1
  vc
  refine Said.yes pre (if_pos (Classical.not_not.1 fun y => hc (h_c_later.trans (bit_neg y)))) ?_
  have d1 : descOf K.own = if e = 1 ∨ e = 4 then (slice pub (oDesc + 8) (11 + EK * rd pub (oDesc + 18))).toList else [] := by
    split
    · rw [if_pos ‹_›] at k4; exact k4.2.2.1
    · rw [if_neg ‹_›] at k4; rw [k4]; rfl
  have d2 : descOf K.other = if e = 3 ∨ e = 4 then (slice pub (oDesc2 + 8) (11 + EK * rd pub (oDesc2 + 18))).toList else [] := by
    split
    · rw [if_pos ‹_›] at k5; exact k5.2.2.1
    · rw [if_neg ‹_›] at k5; rw [k5]; rfl
  rw [f2, z3, S5, k3, ← S1, ← z2, ← d1, ← d2, e1, ← he, hi, cut_toList, getD_toList]
  simp only [List.nil_append, List.map_append, List.append_assoc, List.cons_append]
end Threshold.CCode
