import CallerProg.Code
import CallerProg.NamingSpec
/-! Contracts of the tests on namings, descriptions and stored shares. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

/-- Places and lengths as numbers. -/
theorem places : oPeriod = 448 + PK + EK ∧ oBound = 528 + PK + EK ∧ oBound2 = 664 + PK + EK ∧ oReport = 800 + PK + EK ∧ oText = 1064 + 2 * PK + EK ∧
    oText2 = 33840 + 2 * PK + EK ∧ oDesc = 66616 + 2 * PK + EK ∧ oDesc2 = 66624 + 2 * PK + EK + DESC ∧ SHEET = 66632 + 2 * PK + EK + 2 * DESC := by decide +kernel
macro "sheet" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [places, DESC, EK, SK, FP, FS, PK, ML, fMe, fThere, fLive, fKind, fState, fKnown,
  fNumber, fNow, fText, fYes, fHead, fName, fPk, fEk, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] $l)
theorem named_some {d : Nat} {t : Bytes} {n : Naming} : named d t = some n ↔ n.Ok ∧ n.number = d ∧ n.text = t := named_iff
theorem fixed_eq {n n' : Naming} (h : n.Ok) (h' : n'.Ok) : n.fixed.flatMap (· ++ [10]) = n'.fixed.flatMap (· ++ [10]) ↔ n.fixed = n'.fixed :=
  ⟨unlines_inj (fun l m => (h.1 l m).1) fun l m => (h'.1 l m).1, congrArg _⟩
theorem c_text.spec (o d : Nat) (th pub : Vec) (st : th.size = 64) (hs : pub.size = SHEET)
    (ho : o + 32776 ≤ SHEET) (hd' : d < 2 ^ 64) (bt : Bnd th 256) (bp : Bnd pub 256) :
    c_text.Does O [o, d] [th, pub] fun r out => r ≤ 32768 ∧ Bnd (out 0) 256 ∧
      (r = 0 → (file pub.toList o 32768).bind (named d) = none) ∧
      (r ≠ 0 → ∃ t n, file pub.toList o 32768 = some t ∧ named d t = some n ∧
        (slice pub (o + 8) r).toList = n.fixed.flatMap (· ++ [10]) ∧ (out 0).toList = sha3 t) := by
  sheet at hs ho
  vc_start
  vc
  · obtain ⟨f1, f2⟩ := h_c_file
    obtain ⟨n1, n3, n4⟩ := h_c_named
    rw [size_slice (by omega)] at n1
    rw [if_neg hc] at f2
    rw [List.append_nil] at h_c_sha3
    refine ⟨by omega, h_c_sha3.2, fun e => f2 ▸ n3 e, fun e => ?_⟩
    obtain ⟨m, m1, m2⟩ := n4 e
    exact ⟨_, m, f2, m1, by rw [← m2, take_toList, slice_slice (by omega)], h_c_sha3.1⟩
  · exact ⟨by omega, bt, fun _ => by rw [h_c_file.2, if_pos (by omega)]; rfl, fun z => absurd rfl z⟩
theorem c_described.spec (o d : Nat) (h pub th : Vec) (sh : h.size = 64) (hs : pub.size = SHEET) (st : th.size = 64)
    (ho : o + 8 + DESC ≤ SHEET) (hd' : d < 2 ^ 64) (bh : Bnd h 256) (bp : Bnd pub 256) (bt : Bnd th 256) :
    c_described.Does O [o, d] [h, pub, th] fun r out => r ≤ 1 ∧ Bnd (out 0) 256 ∧
      (r = 0 → ∀ x, file pub.toList o DESC = some x → ¬ Described d x) ∧
      (r = 1 → let x := (slice pub (o + 8) (11 + EK * rd pub (o + 18))).toList
        rd pub (o + 18) ≤ 128 ∧ file pub.toList o DESC = some x ∧ Described d x ∧
        Sizes.read (x.drop 8) = ⟨rd pub (o + 16), rd pub (o + 17), rd pub (o + 18)⟩ ∧ x.getD 10 0 = rd pub (o + 18) ∧
        keys (x.drop 11) (rd pub (o + 18)) = keys (slice pub (o + 19) (EK * rd pub (o + 18))).toList (rd pub (o + 18)) ∧
        ∀ t, th.toList = sha3 t → (out 0).toList = word t x) := by
  have e1 : EK * rd pub (o + 18) = EK * rd pub (o + 18) := rfl
  have e2 : DESC = DESC := rfl
  conv at e1 => rhs; simp only [EK]
  conv at e2 => rhs; simp only [DESC, EK, Nat.reduceAdd, Nat.reduceMul]
  have rs : ∀ n, 11 ≤ n → Sizes.read ((slice pub (o + 8) n).toList.drop 8) = ⟨rd pub (o + 16), rd pub (o + 17), rd pub (o + 18)⟩ := fun n h => by
    have g : ∀ i < 3, ((slice pub (o + 8) n).toList.drop 8).getD i 0 = rd pub (o + 8 + (8 + i)) := fun i hi => by
      rw [← rd_slice_lt (n := n) (by omega), ← getD_toList]; simp [List.getD_eq_getElem?_getD]
    unfold Sizes.read; rw [g 0 (by omega), g 1 (by omega), g 2 (by omega)]
  rw [e2] at ho ⊢
  sheet at hs ho
  vc_start
  vc
  · obtain ⟨c1, c2⟩ := hc
    obtain ⟨-, g⟩ := h_c_file
    rw [hn, ← e1] at c2 h_c_keys h_c_apart h_c_sha3_0
    rw [hn] at c1
    rw [if_neg (by omega), show c_file_r - 1 = 11 + EK * rd pub (o + 18) by omega] at g
    have l : (slice pub (o + 8) (11 + EK * rd pub (o + 18))).toList.length = 8 + 3 + EK * rd pub (o + 18) := by rw [length_toList', size_slice (by omega)]
    have k : (slice pub (o + 8) (11 + EK * rd pub (o + 18))).toList.drop 11 = (slice pub (o + 19) (EK * rd pub (o + 18))).toList := by
      rw [drop_toList, slice_slice (by rw [size_slice (by omega)]; omega), size_slice (by omega), Nat.add_sub_cancel_left]
    have hh : cut (slice pub (o + 8) (11 + EK * rd pub (o + 18))).toList 8 3 = [rd pub (o + 16), rd pub (o + 17), rd pub (o + 18)] := by
      rw [cut_toList, slice_slice (by omega), toList_slice_map (by omega)]; rfl
    have q : Described d (slice pub (o + 8) (11 + EK * rd pub (o + 18))).toList ↔ ok = 1 := by
      unfold Described
      simp only [rs _ (Nat.le_add_right ..)]
      rw [hok, h_c_keys, h_c_apart, band, band, bit_eq_one, h_c_num.1, num_iff (size_slice (by omega)) bp.slice hd',
        parts_iff length_le (k := 3) rfl l, take_toList, hh, slice_slice (by omega), k, l, hf, hn]
      simp only [Sizes.Fit, Sizes.head, c1, and_assoc, true_and, and_true, Nat.add_zero, Nat.reduceAdd]
      exact ⟨fun ⟨a, b, c, e, x⟩ => ⟨e, a, b, c, x⟩, fun ⟨e, a, b, c, x⟩ => ⟨a, b, c, e, x⟩⟩
    refine ⟨bok, h_c_sha3.2, fun z x y w => ?_, fun z => ⟨c1, g, q.2 z, rs _ (Nat.le_add_right ..), by rw [getD_toList, rd_slice_lt (by omega)], by rw [k], fun t h3 => ?_⟩⟩
    · obtain rfl := Option.some.inj (g.symm.trans y)
      have := q.1 w; omega
    · rw [h_c_sha3.1, List.append_nil, toList_split (n := 64) (m := 64) (by simp), slice_splice_same sz_x' (by simp), slice_splice_out (by omega),
        slice_splice_same st (by simp), h_c_sha3_0.1, List.append_nil, h3]; rfl
  · refine ⟨by omega, bh, fun _ x y w => hc ?_, nofun⟩
    rw [h_c_file.2] at y
    split at y
    · cases y
    · obtain rfl := Option.some.inj y
      obtain ⟨w1, -, w2, -⟩ := w
      rw [length_toList', size_slice (by omega)] at w2
      rw [rs _ (by omega)] at w1 w2
      have := w1.2.2.2
      simp only at this w2
      omega
  all_goals rw [size_slice (by omega)]; exact Nat.le_refl _
theorem c_mine.spec (me : Nat) (pub ek : Vec) (hs : pub.size = SHEET) (se : ek.size = EK) (hn : rd pub (oDesc + 18) ≤ 128) (bp : Bnd pub 256) (be : Bnd ek 256) :
    c_mine.Does O [me] [pub, ek] fun r _ =>
      r = bit ((keys (slice pub (oDesc + 19) (EK * rd pub (oDesc + 18))).toList (rd pub (oDesc + 18)))[me]? = some ek.toList) := by
  have k : ∀ j < rd pub (oDesc + 18), (keys (slice pub (oDesc + 19) (EK * rd pub (oDesc + 18))).toList (rd pub (oDesc + 18)))[j]? =
      some (slice pub (oDesc + 19 + EK * j) EK).toList := fun j hj => by
    have : EK * j + EK ≤ EK * rd pub (oDesc + 18) := Nat.mul_le_mul_left EK hj
    simp only [keys, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    rw [cut_toList, slice_slice (by omega)]
  have z : ∀ j, rd pub (oDesc + 18) ≤ j → (keys (slice pub (oDesc + 19) (EK * rd pub (oDesc + 18))).toList (rd pub (oDesc + 18)))[j]? = none :=
    fun j hj => List.getElem?_eq_none (by rw [length_keys]; exact hj)
  generalize keys _ _ = K at k z ⊢
  sheet at hs se k z hn
  vc_start
  vc
  · exact h_c_same.trans (bcongr (by rw [k _ hc, vec_eq, Option.some.injEq]))
  · exact (bit_neg (by rw [z _ (by omega)]; nofun)).symm
theorem stored_eq {f pub name : Vec} {x : Args} {k : Task} (hx : x.pub = pub.toList) (hc : x.coins = f.toList) (hn : x.inp.take 64 = name.toList)
    (hf : f.size = FP + FS + 64) (ho : opened none (FP + FS) f.toList = some (f.toList.take (FP + FS))) : stored x k =
    if (slice f 0 64 = name ∧ slice f (FP - 12) 8 = slice pub 338 8) ∧ rd f (FP - 1) = k.s.index then
      some ((slice f 0 FP).toList, (slice f FP FS).toList) else none := by
  have p : 64 ≤ FP := by decide
  have s : (f.toList.take (FP + FS)).drop FP = (slice f FP FS).toList := by rw [List.drop_take, Nat.add_sub_cancel_left, toList_slice]
  unfold stored Args.at
  rw [hc, ho, hx, hn]
  simp only [Option.bind_eq_bind, Option.bind_some, List.take_take, Nat.min_eq_left (Nat.le_add_right FP FS), s]
  rw [take_toList (n := FP)]
  refine guard_bind ?_
  rw [cut_cut (by decide), cut_toList, cut_toList, slice_slice (by omega), getD_toList, rd_slice_lt (by omega), take_toList, Nat.zero_add, Nat.zero_add,
    show min (min 64 FP) (FP + FS) = 64 by omega, ← vec_eq, ← vec_eq, and_assoc]
  simp only [fHead]
theorem c_stored.spec (me : Nat) (fp f pub name : Vec) (x : Args) (k : Task) (hx : x.pub = pub.toList) (hf : x.coins = f.toList)
    (hn : x.inp.take 64 = name.toList) (hk : k.s.index = me) (sf : fp.size = FP) (hs : pub.size = SHEET) (sn : name.size = 64)
    (bfp : Bnd fp 256) (bf : Bnd f 256) (bp : Bnd pub 256) (bn : Bnd name 256) :
    c_stored.Shows O [me] [fp, f, pub, name] fun r out ms => ms = (shows none (FP + FS) f.toList [(0, FP)]).map .reveal ∧ r ≤ 1 ∧ Bnd (out 0) 256 ∧
      (r = 1 → f.size = FP + FS + 64) ∧ stored x k = if r = 1 then some ((out 0).toList, (slice f FP FS).toList) else none := by
  have e := @stored_eq f pub name x k hx hf hn
  have no : opened none (FP + FS) f.toList = none → stored x k = none := fun y => by unfold stored; rw [hf, y]; rfl
  have cs := opened_cases none (FP + FS) f.toList
  have ln : f.size ≠ FP + FS + 64 → opened none (FP + FS) f.toList = none := fun y => if_neg fun z => y (by simpa using z.1)
  unfold shows
  rw [length_toList']
  rw [hk] at e
  sheet at hs sf e no cs ln ⊢
  vc_start
  vc
  · have y := bit_eq_one.1 (h_c_whole.symm.trans hc)
    rw [if_neg (by decide)] at y
    rw [e hc_0 y, y, if_neg (by omega), hc]
    rw [h_c_same_0, h_c_same, band, band] at hok
    refine ⟨by simp only [List.map, cut_zero, List.take_take]; rw [take_toList]; rfl, bok, bf.slice, fun z => hc_0, ?_⟩
    exact ite_congr (propext (by rw [hok, bit_eq_one])) (fun _ => rfl) fun _ => rfl
  · have y := cs.resolve_left fun y => hc (h_c_whole.trans (bit_pos (by rw [if_neg (by decide)]; exact y)))
    have z : c_whole_r = 0 := by have := h_c_whole ▸ bit_le; omega
    rw [no y, y, if_neg (by omega), z]
    exact ⟨rfl, by omega, bfp, nofun, rfl⟩
  · rw [no (ln hc), if_pos hc]
    exact ⟨rfl, by omega, bfp, nofun, rfl⟩
end Threshold.CCode
