import CallerProg.Form
/-! Contracts of the tests of a key run. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

theorem hashOf_some {t r : Bytes} : hashOf (some (t, r)) = word t r := by rw [hashOf, Option.elim_some]
theorem markedOf_some {x : Args} {b : Bytes × Bytes} : markedOf x (some b) = marked (mark x) (hashOf (some b)) := by rw [markedOf, Option.elim_some]
theorem descOf_some {t r : Bytes} : descOf (some (t, r)) = r := by rw [descOf, Option.elim_some]
theorem sizesOf_some {t r : Bytes} : sizesOf (some (t, r)) = Sizes.read (r.drop 8) := by rw [sizesOf, descOf_some]
theorem sides_none {x : Args} {S : Secret} (h : ∀ t n, x.text = some t → named x.own t = some n → sha3 t ≠ S.text) : sides x S = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun b e => ?_
  simp only [sides, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨t, a1, n, a2, _, a3, -⟩ := e
  rw [guard_neg (h t n a1 a2)] at a3; cases a3
theorem sides_eq {x : Args} {S : Secret} {t : Bytes} {n : Naming} (h1 : x.text = some t) (h2 : named x.own t = some n) (h3 : sha3 t = S.text) :
    sides x S = (if x.entry = 3 then some none else (mine x S t).map some).bind fun a => (if x.entry = 1 then some none else (theirs x S n).map some).bind fun b =>
      if 2 * (sizesOf (if x.entry = 3 then b else a)).f + 3 ≤ (sizesOf (if x.entry = 3 then b else a)).N then some (a, b) else none := by
  simp only [sides, h1, h2, Option.bind_eq_bind, Option.bind_some, guard_pos h3, guard_bind Iff.rfl]
theorem c_ours.spec (q pub th s : Vec) (x : Args) (S : Secret) (t : Bytes) (hx : x.pub = pub.toList) (sq : q.size = 64) (hs : pub.size = SHEET)
    (st : th.size = 64) (ss : s.size = EK + 65 + ML) (bq : Bnd q 256) (bp : Bnd pub 256) (bt : Bnd th 256) (bs : Bnd s 256)
    (h1 : S.ek = (slice s 0 EK).toList) (h2 : S.index = rd s EK) (ht : th.toList = sha3 t) :
    c_ours.Does O [] [q, pub, th, s] fun r out => r ≤ 1 ∧ Bnd (out 0) 256 ∧ (r = 0 → mine x S t = none) ∧
      (r = 1 → ∃ b, mine x S t = some b ∧ (out 0).toList = hashOf (some b) ∧ Has (some b) pub oDesc) := by
  unfold mine Args.desc Has
  rw [(head_eq hx).2.1, hx, h1, h2]
  have hs' := hs
  sheet at hs' ss ⊢
  vc_start
  vc_step 1
  have := eight h_c_num.2
  vc_step 1
  sheet at h_c_described
  obtain ⟨d1, d2, d3, d4⟩ := h_c_described
  rw [← h_c_num.1]
  vc_split
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := d4 hc
    vc_call c_mine.spec O _ pub _ hs (size_slice (by simp only [EK]; omega)) (by sheet at ⊢; exact f1) bp bs.slice
    sheet at h_c_mine
    vc
    generalize (slice pub _ (11 + _)).toList = y at f2 f3 f4 f5 f6 f7 ⊢
    rw [f2, Option.bind_eq_bind, Option.bind_some, f5, f6]
    refine ⟨h_c_mine ▸ bit_le, d2, fun z => ?_, fun z => ⟨(t, y), ?_, (f7 t ht).trans hashOf_some.symm, Option.isSome_some, f1, descOf_some, sizesOf_some.trans f4⟩⟩
    · rw [guard_neg fun y => bit_eq_zero.1 (h_c_mine.symm.trans z) y.2]; rfl
    · rw [guard_pos ⟨f3, bit_eq_one.1 (h_c_mine.symm.trans z)⟩]; rfl
  · vc
    refine ⟨d1, d2, fun z => ?_, fun z => absurd z hc⟩
    generalize file pub.toList _ _ = o at d3 ⊢
    cases o with
    | none => rfl
    | some r => rw [Option.bind_eq_bind, Option.bind_some, guard_neg fun y => d3 z r rfl y.1]; rfl
theorem c_theirs.spec (p : Nat) (q pub ek : Vec) (x : Args) (S : Secret) (n : Naming) (hx : x.pub = pub.toList) (sq : q.size = 64) (hs : pub.size = SHEET)
    (se : ek.size = EK) (bq : Bnd q 256) (bp : Bnd pub 256) (be : Bnd ek 256) (h1 : S.ek = ek.toList) (hp : p ≠ 0 ∧ p ≤ 32768) (nk : n.Ok)
    (hf : (slice pub (oText + 8) p).toList = n.fixed.flatMap (· ++ [10])) :
    c_theirs.Does O [p] [q, pub, ek] fun r out => r ≤ 1 ∧ Bnd (out 0) 256 ∧ (r = 0 → theirs x S n = none) ∧
      (r = 1 → ∃ b, theirs x S n = some b ∧ (out 0).toList = hashOf (some b) ∧ Has (some b) pub oDesc2) := by
  unfold theirs Args.desc' Args.text' Has
  rw [(head_eq hx).2.2, hx, h1]
  sheet at hs hf ⊢
  vc_start
  vc_step 1
  have := eight h_c_num.2
  vc_step 1
  obtain ⟨t1, t2, t3, t4⟩ := h_c_text
  vc_step 1
  sheet at h_c_described t4
  obtain ⟨d1, d2, d3, d4⟩ := h_c_described
  rw [← h_c_num.1]
  vc_step 2
  rw [h_c_equal, @and_bit _ _ _ _ inferInstance d1 Iff.rfl] at hok
  have E := (Eq.to_iff (congrArg (· = 1) hok)).trans bit_eq_one
  vc_split
  · obtain ⟨e1, e2⟩ := E.1 hc
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := d4 e1
    have z : p2 ≠ 0 := fun z => by
      have := congrArg Array.size e2
      rw [size_slice (by omega), size_slice (by omega)] at this; omega
    obtain ⟨t, n', g1, g2, g3, g4⟩ := t4 z
    vc
    rotate_right
    · rw [size_slice (by omega)]; exact Nat.le_refl _
    generalize (slice pub _ (11 + _)).toList = y at f2 f3 f4 f5 f6 f7 ⊢
    simp only [g1, f2, g2, Option.bind_eq_bind, Option.bind_some, f5, f6]
    refine ⟨h_c_new ▸ bit_le, d2, fun z => ?_, fun z => ⟨(t, y), ?_, (f7 t g4).trans hashOf_some.symm, Option.isSome_some, f1, descOf_some, sizesOf_some.trans f4⟩⟩
    · rw [guard_neg fun y => bit_eq_zero.1 (h_c_new.symm.trans z) y.2.2]; rfl
    · rw [guard_pos ⟨f3, (fixed_eq nk (named_some.1 g2).1).1 (by rw [← hf, ← g3, e2]), bit_eq_one.1 (h_c_new.symm.trans z)⟩]; rfl
  · vc
    refine ⟨bok, d2, fun _ => Option.eq_none_iff_forall_ne_some.2 fun b e => hc (E.2 ?_), fun z => absurd z hc⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨t, a1, r, a2, n', a3, _, a4, -⟩ := e
    have a5 := Classical.not_not.1 fun k => by rw [guard_neg k] at a4; cases a4
    have z : p2 ≠ 0 := fun z => by have := t3 z; rw [a1, Option.bind_some, a3] at this; cases this
    obtain ⟨t', n'', g1, g2, g3, -⟩ := t4 z
    obtain rfl := Option.some.inj (a1.symm.trans g1)
    obtain rfl := Option.some.inj (a3.symm.trans g2)
    exact ⟨Classical.not_not.1 fun k => d3 (by omega) r a2 a5.1, vec_eq.2 (by rw [hf, g3, a5.2.1])⟩
theorem c_run.spec (q h pub inp s : Vec) (x : Args) (S : Secret) (hx : x.pub = pub.toList) (hi : x.inp = inp.toList) (hq : q = zeros 128) (hh : h = zeros 192)
    (hs : pub.size = SHEET) (ss : s.size = EK + 65 + ML) (he : rd pub 336 = 1 ∨ rd pub 336 = 3 ∨ rd pub 336 = 4) (hl : rd pub 336 ≠ 1 → 68 ≤ inp.size)
    (li : inp.size < 2 ^ 32) (bp : Bnd pub 256) (bi : Bnd inp 256) (bs : Bnd s 256)
    (h1 : S.ek = (slice s 0 EK).toList) (h2 : S.index = rd s EK) (h3 : S.text = (slice s (EK + 1) 64).toList) :
    c_run.Does O [] [q, h, pub, inp, s] fun r out => r ≤ 1 ∧ Bnd (out 0) 256 ∧ Bnd (out 1) 256 ∧ (r = 0 → sides x S = none) ∧
      (r = 1 → ∃ a b, sides x S = some (a, b) ∧ (slice (out 0) 0 64).toList = hashOf a ∧ (slice (out 0) 64 64).toList = hashOf b ∧
        (slice (out 1) 0 64).toList = markedOf x a ∧ (slice (out 1) 64 64).toList = markedOf x b ∧ (slice (out 1) 128 64).toList = keyHash x ∧
        (if rd pub 336 = 3 then a = none else Has a pub oDesc) ∧ (if rd pub 336 = 1 then b = none else Has b pub oDesc2)) := by
  subst hq hh
  have em : mark x = (slice pub 0 ML).toList := by rw [mark, hx, take_toList]
  have z64 : ∀ {n o : Nat}, o + 64 ≤ n → (slice (zeros n) o 64).toList = List.replicate 64 0 := fun h => by rw [slice_zeros h, toList_zeros]
  have hs' := hs
  have ss' := ss
  obtain ⟨e1, e2, -⟩ := head_eq hx
  have et : x.text = file pub.toList oText 32768 := by rw [Args.text, hx]
  have ek : keyHash x = if rd pub 336 ≠ 1 ∧ 68 + rd inp 67 + PK ≤ inp.size then sha3 (slice inp (68 + rd inp 67) PK).toList else List.replicate 64 0 := by
    rw [keyHash, e1, hi, getD_toList, length_toList', cut_toList]
  have zb : ∀ n, Bnd (zeros n) 256 := fun _ => Bnd.zeros (by decide)
  have pl : oText = oText ∧ oDesc = oDesc ∧ oDesc2 = oDesc2 := ⟨rfl, rfl, rfl⟩
  conv at pl => congr; (· rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul]); congr <;> (rhs; simp only [places, DESC, EK, PK, Nat.reduceAdd, Nat.reduceMul])
  sheet at hs' ss' em et ek h3
  vc_start
  vc_step 2
  have := eight h_c_num.2
  vc_step 3
  obtain ⟨t1, t2, t3, t4⟩ := h_c_text
  rw [h_c_num.1, ← e2, ← et] at t3 t4
  rw [← he] at e1 ek he_0 hl ⊢
  rw [h_c_same, bit_and] at hok
  have E := (Eq.to_iff (congrArg (· = 1) hok)).trans bit_eq_one
  by_cases k0 : ok = 1
  rotate_left
  · obtain rfl : ok = 0 := by omega
    iterate 2 (vc_split; omega; vc)
    rw [Nat.zero_and]
    refine ⟨by omega, zb _, zb _, fun _ => sides_none fun t n a b c => k0 (E.2 ?_), nofun⟩
    have z : p ≠ 0 := fun z => by have := t3 z; rw [a, Option.bind_some, b] at this; cases this
    obtain ⟨t', _, g1, -, -, g4⟩ := t4 z
    obtain rfl := Option.some.inj (a.symm.trans g1)
    exact ⟨z, vec_eq.2 (g4.trans (c.trans h3))⟩
  subst k0
  obtain ⟨p0, p1⟩ := E.1 rfl
  obtain ⟨t, n, f1, f2, f3, f4⟩ := t4 p0
  rw [sides_eq f1 f2 (f4.symm.trans ((vec_eq.1 p1).trans h3.symm)), e1]
  vc_cut ok ≤ 1 ∧ Bnd q 256 ∧ Bnd h 256 ∧ slice q 64 64 = zeros 64 ∧ slice h 64 64 = zeros 64 ∧ slice h 128 64 = zeros 64 ∧
    (ok = 0 → (if e = 3 then some none else (mine x S t).map some) = none) ∧
    (ok = 1 → ∃ a, (if e = 3 then some none else (mine x S t).map some) = some a ∧ (slice q 0 64).toList = hashOf a ∧ (slice h 0 64).toList = markedOf x a ∧
      if e = 3 then a = none else Has a pub oDesc)
  · vc_split
    · vc_call c_ours.spec O _ pub th s x S t hx size_zeros hs sz_th ss (zb _) bp t2 bs h1 h2 f4
      obtain ⟨o1, o2, o3, o4⟩ := h_c_ours
      vc
      rw [if_neg hc.2]
      refine ⟨o1, (zb _).splice o2, (zb _).splice h_c_sha3.2, by rw [slice_splice_out (by omega), slice_zeros (by decide)],
        by rw [slice_splice_out (by omega), slice_zeros (by decide)], by rw [slice_splice_out (by omega), slice_zeros (by decide)], fun z => by rw [o3 z]; rfl, fun z => ?_⟩
      obtain ⟨b, b1, b2, b3⟩ := o4 z
      exact ⟨some b, by rw [b1]; rfl, by rw [slice_splice_same sz_q' (by simp), b2],
        by rw [slice_splice_same sz_h' (by simp), h_c_sha3.1, b2, markedOf_some, em]; rfl, by rw [if_neg hc.2]; exact b3⟩
    · vc
      have e3 : e = 3 := by omega
      exact ⟨by omega, zb _, zb _, slice_zeros (by decide), slice_zeros (by decide), slice_zeros (by decide), nofun,
        fun _ => ⟨none, if_pos e3, z64 (by decide), z64 (by decide), by rw [if_pos e3]⟩⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcut
  vc_cut ok ≤ 1 ∧ Bnd q 256 ∧ Bnd h 256 ∧ slice q 0 64 = slice q₀ 0 64 ∧ slice h 0 64 = slice h₀ 0 64 ∧
    (ok = 0 → ok₀ = 0 ∨ (if e = 1 then some none else (theirs x S n).map some) = none) ∧
    (ok = 1 → ok₀ = 1 ∧ ∃ b, (if e = 1 then some none else (theirs x S n).map some) = some b ∧ (slice q 64 64).toList = hashOf b ∧
      (slice h 64 64).toList = markedOf x b ∧ (slice h 128 64).toList = keyHash x ∧ if e = 1 then b = none else Has b pub oDesc2)
  · vc_split
    · vc_call c_theirs.spec O p _ pub _ x S n hx (size_slice (by omega)) hs (size_slice (by simp only [EK]; omega)) c2.slice bp bs.slice h1 ⟨p0, t1⟩
        (named_some.1 f2).1 (pl.1 ▸ f3)
      obtain ⟨o1, o2, o3, o4⟩ := h_c_theirs
      have := hl hc.2
      have := bi 67
      vc_step 1
      rw [if_neg hc.2]
      vc
      all_goals
        refine ⟨o1, c2.splice o2, ?_, slice_splice_out (by omega), ?_, fun z => .inr (by rw [o3 z]; rfl), fun z => ?_⟩
        rotate_right
        obtain ⟨b, b1, b2, b3⟩ := o4 z
      · exact ⟨hc_0.1, some b, by rw [b1]; rfl, by rw [slice_splice_same sz_q' (by omega), b2],
          by rw [slice_splice_out (by omega), slice_splice_same sz_h'_0 (by omega), h_c_sha3_0.1, b2, markedOf_some, em]; rfl,
          by rw [slice_splice_same sz_h' (by simp; omega), h_c_sha3.1, ek, if_pos ⟨hc_0.2, hc⟩, List.append_nil], by rw [if_neg hc_0.2]; exact b3⟩
      · exact (c3.splice h_c_sha3_0.2).splice h_c_sha3.2
      · rw [slice_splice_out (by omega), slice_splice_out (by omega)]
      · exact ⟨hc_0.1, some b, by rw [b1]; rfl, by rw [slice_splice_same sz_q' (by omega), b2],
          by rw [slice_splice_same sz_h' (by omega), h_c_sha3.1, b2, markedOf_some, em]; rfl,
          by rw [slice_splice_out (by omega), c6, ek, if_neg fun y => hc y.2, toList_zeros], by rw [if_neg hc_0.2]; exact b3⟩
      · exact c3.splice h_c_sha3.2
      · rw [slice_splice_out (by omega)]
    · vc
      refine ⟨c1, c2, c3, rfl, rfl, .inl, fun z => ?_⟩
      have e3 : e = 1 := by omega
      exact ⟨z, none, if_pos e3, by rw [c4, toList_zeros]; rfl, by rw [c5, toList_zeros]; rfl, by rw [c6, ek, if_neg fun y => y.1 e3, toList_zeros], by rw [if_pos e3]⟩
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := hcut
  have : (if e = 3 then oDesc2 else oDesc) + 18 < pub.size := by rw [pl.2.1, pl.2.2]; split <;> omega
  rw [pl.2.1, pl.2.2] at this
  vc
  rw [← pl.2.1, ← pl.2.2] at ho
  rw [@and_bit _ _ _ _ inferInstance d1 Iff.rfl]
  have K : ok = 1 → ∃ a b, (if e = 3 then some none else (mine x S t).map some) = some a ∧ (if e = 1 then some none else (theirs x S n).map some) = some b ∧
      sizesOf (if e = 3 then b else a) = ⟨rd pub (o + 16), f, rd pub (o + 18)⟩ ∧ (slice q 0 64).toList = hashOf a ∧ (slice q 64 64).toList = hashOf b ∧
      (slice h 0 64).toList = markedOf x a ∧ (slice h 64 64).toList = markedOf x b ∧ (slice h 128 64).toList = keyHash x ∧
      (if e = 3 then a = none else Has a pub oDesc) ∧ (if e = 1 then b = none else Has b pub oDesc2) := fun z => by
    obtain ⟨z0, b, b1, b2, b3, b4, b5⟩ := d7 z
    obtain ⟨a, a1, a2, a3, a4⟩ := c8 z0
    refine ⟨a, b, a1, b1, ?_, d4 ▸ a2, b2, d5 ▸ a3, b3, b4, a4, b5⟩
    rw [hf, ho]
    split
    · rw [if_neg (by omega)] at b5; exact b5.2.2.2
    · rw [if_neg ‹_›] at a4; exact a4.2.2.2
  refine ⟨bit_le, d2, d3, fun z => ?_, fun z => ?_⟩
  · by_cases y : ok = 1
    · obtain ⟨a, b, a1, b1, k, -⟩ := K y
      rw [a1, Option.bind_some, b1, Option.bind_some, k, if_neg fun w => bit_eq_zero.1 z ⟨y, w⟩]
    · rcases d6 (by omega) with w | w
      · rw [c7 w]; rfl
      · rw [w]; simp
  · obtain ⟨y, w⟩ := bit_eq_one.1 z
    obtain ⟨a, b, a1, b1, k, r⟩ := K y
    exact ⟨a, b, by rw [a1, Option.bind_some, b1, Option.bind_some, k, if_pos w], r⟩
end Threshold.CCode
