import CallerProg.Link
/-! Contracts of the tests of a key run and of the shape of a store. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

/-- The side o was read at place p of the sheet, and hd is its head. -/
def Has (o : Side) (pub : Vec) (p : Nat) (hd : Vec) : Prop :=
  ∃ n t, o = some (n, t, (slice pub (p + 8) (12 + EK * n.own.N)).toList) ∧ hd.toList = n.own.head ∧ n.own.Fit
theorem hashOf_some {n : Naming} {t r : Bytes} : hashOf (some (n, t, r)) = word t r := rfl
theorem markedOf_some {x : Args} {n : Naming} {t r : Bytes} : markedOf x (some (n, t, r)) = sha3 (mark x ++ word t r) := rfl
theorem verdict {T A B D F : Prop} {_ : Decidable T} {_ : Decidable A} {_ : Decidable B} {_ : Decidable D} {_ : Decidable F} {r : Nat}
    (h : r = if T then if bit A &&& (bit B ||| bit D) = 1 then if bit F = 1 then 1 else 21 else 20 else 19) :
    (T ∧ A ∧ (D ∨ B) ∧ F ↔ r = 1) ∧ (r ≠ 1 → 16 ≤ r) := by
  by_cases T <;> by_cases A <;> by_cases B <;> by_cases D <;> by_cases F <;> simp [bit, *]
theorem c_theirs.spec (q h hd pub inp ek p hd1 : Vec) (x : Args) (n : Naming) (t : Bytes) (hx : x.pub = pub.toList) (hi : x.inp = inp.toList) (sq : q.size = 64)
    (sh : h.size = 128) (sd : hd.size = 4) (hs : pub.size = SHEET) (se : ek.size = EK) (sp : p.size = 260) (hl : 68 ≤ inp.size) (li : inp.size < 2 ^ 32)
    (bq : Bnd q 256) (bh : Bnd h 256) (bd : Bnd hd 256) (bp : Bnd pub 256) (bi : Bnd inp 256) (be : Bnd ek 256)
    (hn : named x.number t = some n) (ht : t = (slice pub (oText + 8) t.length).toList) (lt : t.length ≤ 32768) (la : Laid n t p hd1) :
    c_theirs.Does O [] [q, h, hd, pub, inp, ek, p] fun r out => r < 256 ∧ Bnd (out 0) 256 ∧ Bnd (out 1) 256 ∧ Bnd (out 2) 256 ∧
      (r ≠ 1 → 16 ≤ r ∧ theirs x ek.toList n = none) ∧
      (r = 1 → ∃ b, theirs x ek.toList n = some b ∧ (out 0).toList = hashOf (some b) ∧ (slice (out 1) 0 64).toList = markedOf x (some b) ∧
        (slice (out 1) 64 64).toList = keyHash x ∧ Has (some b) pub oDesc2 (out 2)) := by
  have hs' := hs
  have l1 := la.fixed.1
  have l2 := la.key.1
  obtain ⟨ok, hd', -⟩ := named_some.1 hn
  have e0 := (head_eq hx).1
  have e1 : x.number = num (slice pub 32 8).toList := congrArg num (at_eq hx fNumber)
  have e2 : x.other = num (slice pub 338 8).toList := by rw [Args.other, at_eq hx, cut_toList, slice_slice (by decide)]; rfl
  have e3 : x.at fNow = (slice pub 48 8).toList := at_eq hx fNow
  have e4 : keyHash x = sha3 (slice inp (68 + rd inp 67) PK).toList := by rw [keyHash, hi, getD_toList, cut_toList]
  have e5 : mark x = (slice pub 0 ML).toList := by rw [mark, hx, take_toList]
  have k1 : (slice pub (oText + 8 + rd p 1) (rd p 2)).toList = n.key := by rw [← la.key.2, ht, cut_toList, slice_slice l2]
  have k2 : (slice pub (oText + 8) (rd p 0)).toList = n.fixed.flatMap (· ++ [10]) := by rw [← la.fixed.2, ht, take_toList, slice_slice (by omega)]
  have k3 : rd p 2 = n.key.length := by rw [← la.key.2, length_cut l2]
  have o1 : oText2 = oText2 ∧ oDesc2 = oDesc2 := ⟨rfl, rfl⟩
  conv at o1 => congr <;> rhs <;> simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  have o2 : SHEET = SHEET ∧ DESC = DESC := ⟨rfl, rfl⟩
  conv at o2 => congr <;> rhs <;> simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  sheet at hs' se e4 e5 k1 k2
  unfold theirs Args.desc' Args.text'
  rw [hx, hi, getD_toList, length_toList', e0, e3]
  vc_start
  vc_step 2
  have := eight h_c_num.2
  vc_step 1
  rw [← o1.1] at h_c_text
  obtain ⟨t1, t2, t3, t4, t5⟩ := h_c_text
  rw [e2, ← h_c_num.1]
  vc_split
  · obtain ⟨t', n', f1, f2, f3, f4, f5, f6⟩ := t5 hc
    vc_step 1
    rw [← o1.2] at h_c_described
    obtain ⟨d1, d2, d3⟩ := h_c_described
    obtain ⟨d3, d4⟩ := d3 t' n' f4 f5.head f6
    rw [f1, Option.bind_eq_bind, Option.bind_some]
    vc_split
    · obtain ⟨d4, d5, d6⟩ := d4 hc
      obtain ⟨ok', hd'', -⟩ := named_some.1 f4
      have hN : rd hd 2 = n'.own.N := by rw [rd_of_toList f5.head]; rfl
      have := f5.fit.small
      have m1 := f5.fixed.1
      have m2 := f5.key.1
      have j1 : (slice pub (oText2 + 8 + rd p2 1) (rd p2 2)).toList = n'.key := by rw [← f5.key.2, f2, cut_toList, slice_slice m2]
      have j2 : (slice pub (oText2 + 8) (rd p2 0)).toList = n'.fixed.flatMap (· ++ [10]) := by rw [← f5.fixed.2, f2, take_toList, slice_slice (by omega)]
      have j3 : rd p2 2 = n'.key.length := by rw [← f5.key.2, length_cut m2]
      have j4 : (slice pub (oDesc2 + 8) (12 + EK * n'.own.N)).toList.drop 12 = (slice pub (oDesc2 + 20) (EK * rd hd 2)).toList := by
        have : oDesc2 + 8 + (12 + EK * n'.own.N) ≤ pub.size := by sheet at ⊢; omega
        rw [drop_toList, slice_slice (by rw [size_slice this]; omega), size_slice this, Nat.add_sub_cancel_left, hN]
      simp only [d4, d5, Option.bind_eq_bind, Option.bind_some]
      rw [j4, ← hN]
      have nw := c_new.spec O (rd hd 2) (slice pub (oDesc2 + 20) (EK * rd hd 2)) ek (Nat.le_of_eq (size_slice (by sheet at ⊢; omega)).symm) (by omega) se bp.slice be
      generalize keys _ _ = K at nw ⊢
      sheet at j1 j2 nw
      vc_step 1
      vc_call nw
      vc
      · have w : h'.toList = keyHash x_0 := by rw [h_c_sha3.1, List.append_nil, e4]
        have a1 : k = bit (n.key = hex (keyHash x_0)) := h_c_equal_0.trans (bcongr (by rw [vec_eq, k1, h_c_hex.1, w]))
        have a2 : k2 = bit (n'.key = hex (keyHash x_0)) := h_c_equal_1.trans (bcongr (by rw [vec_eq, j1, h_c_hex.1, w]))
        have a3 : c_equal_r = bit (n.fixed = n'.fixed) := h_c_equal.trans (bcongr (by rw [vec_eq, k2_0, j2, fixed_eq ok_0 ok']))
        have a4 : rd p 2 = 1 ↔ n.key = str "-" := by rw [k3, key_dash ok_0]
        have a5 : rd p2 2 = 1 ↔ n'.key = str "-" := by rw [j3, key_dash ok']
        have a6 : c_num_r = n.number := by rw [h_c_num_1.1, hd', e1]
        have E : ((ek.toList ∉ K ∧ 68 + rd inp 67 + PK ≤ inp.size ∧ (if rd pub 336 = 3 then n' else n).number ≤ num (slice pub 48 8).toList / 10 ^ 9 ∧
            (if rd pub 336 = 3 then n' else n).key = hex (keyHash x_0) ∧ (if rd pub 336 = 3 then n else n').key ∈ [str "-", hex (keyHash x_0)] ∧
            (if rd pub 336 = 3 then n else n').fixed = (if rd pub 336 = 3 then n' else n).fixed) ↔ r = 1) ∧ (r ≠ 1 → 16 ≤ r) := by
          have b1 := bit_eq_one.1 (h_c_new.symm.trans hc.1)
          have b2 : 68 + rd inp 67 + PK ≤ inp.size := hc.2
          rw [hkey, a1, a2, a3, a6, ← hd'', h_c_num.1] at hr
          simp only [b1, b2, true_and, not_false_eq_true, List.mem_cons, List.not_mem_nil, or_false, ← a4, ← a5]
          by_cases y : rd pub 336 = 3 <;> simp only [y, if_true, if_false] at hr ⊢
          · rw [← a4]; exact verdict hr
          · rw [← a5, @eq_comm _ n'.fixed]; exact verdict hr
        rw [guard_bind E.1]
        refine ⟨by omega, d2, (bh.splice h_c_sha3_0.2).splice h_c_sha3.2, t2, fun z => ⟨E.2 z, if_neg z⟩, fun z => ⟨_, if_pos z, by rw [hashOf_some, hN, d6], ?_, ?_, n', t', by rw [hN], f5.head, f5.fit⟩⟩
        · rw [slice_splice_out (by omega), slice_splice_same sz_h'_0 (by omega), h_c_sha3_0.1, ← e5, d6, hN, markedOf_some]
        · rw [slice_splice_same sz_h' (by simp; omega), w]
      · exact ⟨by omega, d2, bh, t2, fun _ => ⟨by omega, by rw [guard_neg fun y => hc ⟨h_c_new.trans (bit_pos y.1), y.2.1⟩]; rfl⟩, nofun⟩
    · vc
      exact ⟨by omega, d2, bh, t2, fun _ => ⟨by omega, bind_none (o := file pub.toList oDesc2 DESC) (d3 (by omega))⟩, by omega⟩
  · vc
    refine ⟨by omega, bq, bh, t2, fun _ => ⟨by omega, ?_⟩, by omega⟩
    have := t4 (by omega)
    cases k : file pub.toList oText2 32768 with
    | none => rfl
    | some t' =>
      rw [k, Option.bind_some] at this
      cases file pub.toList oDesc2 DESC with
      | none => rfl
      | some r => simp only [Option.bind_eq_bind, Option.bind_some, described, this, Option.bind_none]
theorem c_run.spec (q h hd pub inp ek : Vec) (x : Args) (hx : x.pub = pub.toList) (hi : x.inp = inp.toList) (hq : q = zeros 128) (hh : h = zeros 192)
    (hd0 : hd = zeros 8) (hs : pub.size = SHEET) (se : ek.size = EK) (he : rd pub 336 = 1 ∨ rd pub 336 = 3 ∨ rd pub 336 = 4) (hl : rd pub 336 ≠ 1 → 68 ≤ inp.size)
    (li : inp.size < 2 ^ 32) (bp : Bnd pub 256) (bi : Bnd inp 256) (be : Bnd ek 256) :
    c_run.Does O [] [q, h, hd, pub, inp, ek] fun r out => r < 256 ∧ Bnd (out 0) 256 ∧ Bnd (out 1) 256 ∧ Bnd (out 2) 256 ∧
      (r ≠ 1 → 16 ≤ r ∧ sides x ek.toList = none) ∧
      (r = 1 → ∃ a b, sides x ek.toList = some (a, b) ∧ (slice (out 0) 0 64).toList = hashOf a ∧ (slice (out 0) 64 64).toList = hashOf b ∧
        (slice (out 1) 0 64).toList = markedOf x a ∧ (slice (out 1) 64 64).toList = markedOf x b ∧
        (slice (out 1) 128 64).toList = (if rd pub 336 = 1 then List.replicate 64 0 else keyHash x) ∧
        (if rd pub 336 = 3 then a = none else Has a pub oDesc (slice (out 2) 0 4)) ∧ (if rd pub 336 = 1 then b = none else Has b pub oDesc2 (slice (out 2) 4 4))) := by
  subst hq hh hd0
  have hs' := hs
  have e0 := (head_eq hx).1
  have e1 : x.number = num (slice pub 32 8).toList := congrArg num (at_eq hx fNumber)
  have e2 : x.at fText = (slice pub 64 64).toList := at_eq hx fText
  have e3 : x.at fNow = (slice pub 48 8).toList := at_eq hx fNow
  have e5 : mark x = (slice pub 0 ML).toList := by rw [mark, hx, take_toList]
  have o1 : oText = oText ∧ oDesc = oDesc := ⟨rfl, rfl⟩
  conv at o1 => congr <;> rhs <;> simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  have o2 : SHEET = SHEET ∧ DESC = DESC := ⟨rfl, rfl⟩
  conv at o2 => congr <;> rhs <;> simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]
  have zz : ∀ {n o : Nat}, o + 64 ≤ n → (slice (zeros n) o 64).toList = List.replicate 64 0 := fun h => by rw [slice_zeros h, toList_zeros]
  have bz : ∀ n, Bnd (zeros n) 256 := fun _ => Bnd.zeros (by decide)
  sheet at hs' se e5
  unfold sides Args.text
  rw [hx, e0, e2, e3]
  vc_start
  vc_step 2
  have := eight h_c_num.2
  rw [← e1] at h_c_num
  obtain rfl := h_c_num.1
  vc_step 1
  rw [← o1.1] at h_c_text
  obtain ⟨t1, t2, t3, t4, t5⟩ := h_c_text
  have b8 := (bz 8).splice (o := 0) t2
  vc_step 1
  vc_split
  · obtain ⟨t, n, f1, f2, f3, f4, f5, f6⟩ := t5 hc.1
    have f7 : sha3 t = (slice pub 64 64).toList := by rw [← f6, bit_eq_one.1 (h_c_same.symm.trans hc.2)]
    have hN : rd hd' 2 = n.own.N := by rw [rd_of_toList f5.head]; rfl
    have := f5.fit.small
    simp only [f1, f4, Option.bind_eq_bind, Option.bind_some]
    generalize ho : (if rd pub 336 = 3 then some none else (mine x ek.toList).map some) = own
    vc_cut ok ≤ 1 ∧ Bnd q 256 ∧ Bnd h 256 ∧ (ok = 0 → own = none) ∧ slice q 64 64 = zeros 64 ∧ slice h 64 128 = zeros 128 ∧
      (ok = 1 → ∃ a, own = some a ∧ (slice q 0 64).toList = hashOf a ∧ (slice h 0 64).toList = markedOf x a ∧ if rd pub 336 = 3 then a = none else Has a pub oDesc hd')
    · vc_split
      · rw [if_neg hc] at ho
        vc_step 1
        rw [← o1.2] at h_c_described
        obtain ⟨d1, d2, d3⟩ := h_c_described
        obtain ⟨d3, d4⟩ := d3 t n f4 f5.head f6
        vc_cut ok ≤ 1 ∧ (ok = 0 → own = none) ∧ (ok = 1 → own = some (some (n, t, (slice pub (oDesc + 8) (12 + EK * n.own.N)).toList)) ∧
          q'.toList = word t (slice pub (oDesc + 8) (12 + EK * n.own.N)).toList)
        · unfold mine Args.text Args.desc at ho
          rw [hx, f1, Option.bind_eq_bind, Option.bind_some] at ho
          vc
          · obtain ⟨d4, d5, d6⟩ := d4 hc
            simp only [d4, d5, Option.bind_eq_bind, Option.bind_some] at ho
            rw [guard_bind (q := ok = 1) (by rw [h_c_mine, bit_eq_one, e2, byte_eq hx, hN]; exact and_iff_left f7)] at ho
            exact ⟨h_c_mine ▸ bit_le, fun z => by rw [← ho, if_neg (by omega)]; rfl, fun z => ⟨by rw [← ho, if_pos z]; rfl, d6⟩⟩
          · exact ⟨d1, fun z => by rw [← ho, Option.bind_eq_bind, bind_none (o := file pub.toList oDesc DESC) (d3 z)]; rfl, fun z => absurd z hc⟩
        vc
        refine ⟨hcut.1, (bz _).splice d2, (bz _).splice h_c_sha3.2, hcut.2.1, by rw [slice_splice_out (by omega), slice_zeros (by omega)],
          by rw [slice_splice_out (by omega), slice_zeros (by omega)], fun z => ⟨_, (hcut.2.2 z).1, ?_, ?_, ?_⟩⟩
        · rw [slice_splice_same sz_q' (by simp), hashOf_some, (hcut.2.2 z).2]
        · rw [slice_splice_same sz_h' (by simp), markedOf_some, h_c_sha3.1, e5, (hcut.2.2 z).2]
        · rw [if_neg hc]; exact ⟨n, t, rfl, f5.head, f5.fit⟩
      · vc
        rw [if_pos (by omega)] at ho
        exact ⟨t1, bz _, bz _, by omega, slice_zeros (by omega), slice_zeros (by omega), fun _ => ⟨none, ho.symm, zz (by omega), zz (by omega), by rw [if_pos (by omega)]⟩⟩
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hcut
    vc_split
    · obtain ⟨a, rfl, a1, a2, a3⟩ := c7 hc
      vc_split
      · vc
        have a4 : rd p 2 = 1 ↔ n.key = str "-" := by rw [key_dash (named_some.1 f4).1, ← f5.key.2, length_cut f5.key.1]
        have E : (sha3 t = (slice pub 64 64).toList ∧ (rd pub 336 = 1 → x.number ≤ num (slice pub 48 8).toList / 10 ^ 9 ∧ n.key = str "-")) ↔ r = 1 := by
          rw [hr, h_c_num.1, ← a4]; simp only [f7, hc, true_and, forall_const]; (repeat' split) <;> omega
        simp only [if_pos hc, Option.bind_some]
        rw [guard_bind E, slice_splice_same sz_hd' (by simp)]
        refine ⟨by omega, c2, c3, b8, fun z => ⟨?_, if_neg z⟩, fun z => ⟨_, _, if_pos z, a1, by rw [c5, toList_zeros]; rfl, a2, ?_, ?_, a3, rfl⟩⟩
        · rw [hr] at z ⊢; revert z; (repeat' split) <;> omega
        · show _ = List.replicate 64 0
          rw [← zz (n := 128) (o := 0) (by omega), ← c6, slice_slice (by omega)]
        · rw [← zz (n := 128) (o := 64) (by omega), ← c6, slice_slice (by omega)]
      · vc_call (c_theirs.spec O (slice q 64 64) (slice h 64 128) _ pub inp ek p hd' x n t hx hi (size_slice (by omega)) (size_slice (by omega)) size_zeros hs se sz_p (hl hc) li c2.slice c3.slice (bz _) bp bi be f4 f2 f3 f5)
        vc
        obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h_c_theirs
        simp only [if_neg hc, Option.bind_some]
        rw [guard_pos ⟨f7, fun y => absurd y hc⟩, Option.bind_some]
        refine ⟨g1, c2.splice g2, c3.splice g3, b8.splice g4, fun z => ⟨(g5 z).1, by rw [(g5 z).2]; rfl⟩, fun z => ?_⟩
        obtain ⟨b, b1, b2, b3, b4, b5⟩ := g6 z
        refine ⟨a, some b, by rw [b1]; rfl, ?_⟩
        rw [slice_splice_out (by omega), slice_splice_same sz_q' (by omega), slice_splice_out (by omega), slice_splice_in (by omega) (by omega) (by omega),
          slice_splice_in (by omega) (by omega) (by omega), slice_splice_out (by omega), slice_splice_same (by assumption) (by simp),
          slice_splice_same (by assumption) (by simp)]
        exact ⟨a1, b2, a2, b3, b4, a3, b5⟩
    · vc
      rw [c4 (by omega)]
      refine ⟨by omega, c2, c3, b8, fun _ => ⟨by omega, ?_⟩, nofun⟩
      exact Option.bind_eq_none_iff.2 fun _ _ => rfl
  · vc
    refine ⟨by omega, bz _, bz _, b8, fun _ => ⟨by omega, ?_⟩, nofun⟩
    by_cases z : ok = 1
    · obtain ⟨t, n, f1, -, -, f4, -, f6⟩ := t5 z
      simp only [f1, f4, Option.bind_eq_bind, Option.bind_some]
      rw [guard_neg fun y => hc ⟨z, h_c_same.trans (bit_pos (vec_eq.2 (f6.trans y.1)))⟩]; rfl
    · exact bind_none (o := file pub.toList oText 32768) (t4 (by omega))
end Threshold.CCode
