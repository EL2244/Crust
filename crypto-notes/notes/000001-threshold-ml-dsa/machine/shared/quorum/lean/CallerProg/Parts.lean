import CallerProg.Code
import CallerProg.NamingSpec
/-! Contracts of the tests on namings, descriptions and stored shares. -/
namespace Threshold.CCode
open Threshold.Lang Threshold.Caller Classical
variable (O : Oracle)

/-- Places and lengths as numbers. -/
theorem places : oPeriod = 448 + PK + EK ∧ oBound = 528 + PK + EK ∧ oBound2 = 664 + PK + EK ∧ oReport = 800 + PK + EK ∧ oText = 1064 + 2 * PK + EK ∧
    oText2 = 33840 + 2 * PK + EK ∧ oDesc = 66616 + 2 * PK + EK ∧ oDesc2 = 66624 + 2 * PK + EK + DESC ∧ SHEET = 66632 + 2 * PK + EK + 2 * DESC := by decide +kernel
macro "sheet" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [places, DESC, EK, SK, FP, FS, PK, ML, fMe, fThere, fLive, fKind, fState,
  fNumber, fNow, fText, fYes, fHead, fName, fPk, fEk, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub] $l)
theorem named_some {d : Nat} {t : Bytes} {n : Naming} : named d t = some n ↔ n.Ok ∧ n.number = d ∧ n.text = t := named_iff
theorem fixed_eq {n n' : Naming} (h : n.Ok) (h' : n'.Ok) : n.fixed.flatMap (· ++ [10]) = n'.fixed.flatMap (· ++ [10]) ↔ n.fixed = n'.fixed :=
  ⟨unlines_inj (fun l m => (h.1 l (List.mem_append_left _ m)).1.line) fun l m => (h'.1 l (List.mem_append_left _ m)).1.line, congrArg _⟩
theorem key_dash {n : Naming} (h : n.Ok) : n.key = str "-" ↔ n.key.length = 1 := by
  refine ⟨fun e => e ▸ rfl, fun e => h.2.2.2.2.2.1.resolve_right fun ⟨k, a, _, b⟩ => ?_⟩
  rw [b, length_hex] at e; omega
theorem c_text.spec (o d : Nat) (p hd th pub : Vec) (sp : p.size = 260) (sh : hd.size = 4) (st : th.size = 64) (hs : pub.size = SHEET)
    (ho : o + 32776 ≤ SHEET) (hd' : d < 2 ^ 64) (bh : Bnd hd 256) (bt : Bnd th 256) (bp : Bnd pub 256) :
    c_text.Does O [o, d] [p, hd, th, pub] fun r out => r ≤ 1 ∧ Bnd (out 1) 256 ∧ Bnd (out 2) 256 ∧
      (r = 0 → (file pub.toList o 32768).bind (named d) = none) ∧
      (r = 1 → ∃ t n, file pub.toList o 32768 = some t ∧ t = (slice pub (o + 8) t.length).toList ∧ t.length ≤ 32768 ∧ named d t = some n ∧
        Laid n t (out 0) (out 1) ∧ (out 2).toList = sha3 t) := by
  sheet at hs ho
  vc_start
  vc
  · obtain ⟨f1, f2⟩ := h_c_file
    obtain ⟨n1, n2, n3, n4⟩ := h_c_named
    have z : (slice pub (o + 8) (n - 1)).toList.length = n - 1 := by rw [length_toList', size_slice (by omega)]
    rw [if_neg hc] at f2
    rw [List.append_nil] at h_c_sha3
    refine ⟨n1, n2, h_c_sha3.2, fun e => f2 ▸ n3 e, fun e => ?_⟩
    obtain ⟨m, m1, m2⟩ := n4 e
    exact ⟨_, m, f2, by rw [z], by omega, m1, m2, h_c_sha3.1⟩
  · exact ⟨by omega, bh, bt, fun _ => by rw [h_c_file.2, if_pos (by omega)]; rfl, nofun⟩
theorem c_described.spec (o d : Nat) (h pub hd th : Vec) (sh : h.size = 64) (hs : pub.size = SHEET) (sd : hd.size = 4) (st : th.size = 64)
    (ho : o + 8 + DESC ≤ SHEET) (hd' : d < 2 ^ 64) (bh : Bnd h 256) (bp : Bnd pub 256) (bd : Bnd hd 256) (bt : Bnd th 256) :
    c_described.Does O [o, d] [h, pub, hd, th] fun r out => r ≤ 1 ∧ Bnd (out 0) 256 ∧
      ∀ t n, named d t = some n → hd.toList = n.own.head → th.toList = sha3 t →
        (r = 0 → (file pub.toList o DESC).bind (described d t) = none) ∧
        (r = 1 → let x := (slice pub (o + 8) (12 + EK * n.own.N)).toList
          file pub.toList o DESC = some x ∧ described d t x = some n ∧ (out 0).toList = word t x) := by
  have e1 : EK * rd hd 2 = EK * rd hd 2 := rfl
  have e2 : DESC = DESC := rfl
  conv at e1 => rhs; simp only [EK]
  conv at e2 => rhs; simp only [DESC, EK, Nat.reduceAdd, Nat.reduceMul]
  have hN : ∀ {n : Naming}, hd.toList = n.own.head → n.own.N = rd hd 2 := fun e => by rw [rd_of_toList e]; rfl
  rw [e2] at ho ⊢
  sheet at hs ho
  vc_start
  vc
  · obtain ⟨c1, c2⟩ := hc
    obtain ⟨-, f⟩ := h_c_file
    rw [hn, ← e1] at c2 h_c_keys h_c_apart h_c_sha3_0
    rw [hn] at c1
    rw [if_neg (by omega), show c_file_r - 1 = 12 + EK * rd hd 2 by omega] at f
    refine ⟨bok, h_c_sha3.2, fun t m h1 h2 h3 => ?_⟩
    rw [hN h2, f]
    have l : (slice pub (o + 8) (12 + EK * rd hd 2)).toList.length = 8 + 4 + EK * rd hd 2 := by rw [length_toList', size_slice (by omega)]
    have k : (slice pub (o + 8) (12 + EK * rd hd 2)).toList.drop 12 = (slice pub (o + 20) (EK * rd hd 2)).toList := by
      rw [drop_toList, slice_slice (by rw [size_slice (by omega)]; omega), size_slice (by omega), Nat.add_sub_cancel_left]
    have q : described d t (slice pub (o + 8) (12 + EK * rd hd 2)).toList = if ok = 1 then some m else none := by
      unfold described
      rw [h1]
      refine guard_bind ?_
      rw [hok, h_c_same, h_c_keys, h_c_apart, band, band, band, bit_eq_one, h_c_num.1, num_iff (size_slice (by omega)) bp.slice hd', vec_eq, hN h2,
        parts_iff length_le (k := 4) rfl l, take_toList, cut_toList, slice_slice (by omega), slice_slice (by omega), k, h2, l]
      simp only [and_assoc, true_and, Nat.add_zero, Nat.reduceAdd, Nat.add_assoc o]
    refine ⟨fun z => q.trans (if_neg (by omega)), fun z => ⟨rfl, q.trans (if_pos z), ?_⟩⟩
    · rw [h_c_sha3.1, List.append_nil, toList_split (n := 64) (m := 64) (by simp), slice_splice_same sz_x' (by simp), slice_splice_out (by omega),
        slice_splice_same st (by simp), h_c_sha3_0.1, List.append_nil, h3]; rfl
  · refine ⟨by omega, bh, fun t m h1 h2 h3 => ⟨fun _ => ?_, nofun⟩⟩
    rw [h_c_file.2]
    split
    · rfl
    · unfold described
      rw [Option.bind_some, h1]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [guard_neg fun y => hc ?_]; rfl
      have := y.2.1
      have := (named_some.1 h1).1.fit.small
      rw [length_toList', size_slice (by omega), hN h2] at *
      omega
  all_goals rw [size_slice (by omega)]; exact Nat.le_refl _
theorem c_mine.spec (n : Nat) (pub ek : Vec) (hs : pub.size = SHEET) (se : ek.size = EK) (hn : n ≤ 128) (bp : Bnd pub 256) (be : Bnd ek 256) :
    c_mine.Does O [n] [pub, ek] fun r _ =>
      r = bit ((keys ((slice pub (oDesc + 8) (12 + EK * n)).toList.drop 12) n)[rd pub fMe]? = some ek.toList) := by
  have k : ∀ j < n, (keys ((slice pub (oDesc + 8) (12 + EK * n)).toList.drop 12) n)[j]? = some (slice pub (oDesc + 20 + EK * j) EK).toList := fun j hj => by
    have : EK * j + EK ≤ EK * n := Nat.mul_le_mul_left EK hj
    simp only [keys, List.getElem?_map, List.getElem?_range hj, Option.map_some]
    rw [cut_drop, cut_toList, slice_slice (by omega)]; congr 3; omega
  have z : ∀ j, n ≤ j → (keys ((slice pub (oDesc + 8) (12 + EK * n)).toList.drop 12) n)[j]? = none := fun j hj => List.getElem?_eq_none (by rw [length_keys]; exact hj)
  generalize keys _ n = K at k z ⊢
  sheet at hs se k ⊢
  vc_start
  vc
  · exact h_c_same.trans (bcongr (by rw [k _ hc, vec_eq, Option.some.injEq]))
  · exact (bit_neg (by rw [z _ (by omega)]; nofun)).symm
theorem stored_eq {f pub : Vec} {x : Args} (name want : Bytes) (hx : x.pub = pub.toList) (hf : f.size = FP + FS + 64)
    (ho : opened (some (mark x)) (FP + FS) f.toList = some (f.toList.take (FP + FS))) : stored x name want f.toList =
    if ((((slice f 0 64).toList = name ∧ slice f (FP - 13) 8 = slice pub 32 8) ∧ (Sizes.read (slice f (FP - 5) 4).toList).Fit) ∧ rd f (FP - 1) = rd pub 40) ∧
      sha3 (slice f 0 (FP - 1)).toList = want then some ((slice f 0 FP).toList, (slice f FP FS).toList) else none := by
  have p : 64 ≤ FP := by decide
  have r : Sizes.read ((slice f 0 FP).toList.drop (FP - 5)) = Sizes.read (slice f (FP - 5) 4).toList := by
    rw [drop_toList, slice_slice (by rw [size_slice (by omega)]; omega), size_slice (by omega)]
    simp only [Sizes.read, getD_toList]
    rw [rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega), rd_slice_lt (by omega),
      rd_slice_lt (by omega), rd_slice_lt (by omega), Nat.zero_add]
  have s : (f.toList.take (FP + FS)).drop FP = (slice f FP FS).toList := by rw [List.drop_take, Nat.add_sub_cancel_left, toList_slice]
  unfold stored Args.at Args.byte
  rw [ho, hx]
  simp only [Option.bind_eq_bind, Option.bind_some, List.take_take, Nat.min_eq_left (Nat.le_add_right FP FS), s]
  rw [take_toList (n := FP)]
  refine guard_bind ?_
  rw [r, cut_toList, cut_toList, slice_slice (by omega), getD_toList, getD_toList, rd_slice_lt (by omega), take_toList, take_toList, Nat.zero_add, Nat.zero_add,
    show min (min 64 FP) (FP + FS) = 64 by omega, show min (min (FP - 1) FP) (FP + FS) = FP - 1 by omega, @vec_eq (slice f (FP - 13) 8)]
  simp only [and_assoc, fNumber, fMe]
theorem c_stored.spec (fp f pub name want : Vec) (x : Args) (hx : x.pub = pub.toList) (sf : fp.size = FP) (hs : pub.size = SHEET) (sn : name.size = 64)
    (bfp : Bnd fp 256) (bf : Bnd f 256) (bp : Bnd pub 256) (bn : Bnd name 256) (bw : Bnd want 256) :
    c_stored.Shows O [] [fp, f, pub, name, want] fun r out ms => ms = (showsStored x f.toList).map .reveal ∧ r ≤ 2 ∧ Bnd (out 0) 256 ∧
      (r = 2 → f.size = FP + FS + 64 ∧ (Sizes.read (slice (out 0) (FP - 5) 4).toList).Fit) ∧
      stored x name.toList want.toList f.toList = if r = 2 then some ((out 0).toList, (slice f FP FS).toList) else none := by
  have e := @stored_eq f pub x name.toList want.toList hx
  have m : mark x = (slice pub 0 ML).toList := by rw [mark, hx, take_toList]
  have no : opened (some (mark x)) (FP + FS) f.toList = none → stored x name.toList want.toList f.toList = none := fun y => by unfold stored; rw [y]; rfl
  have cs := opened_cases (some (mark x)) (FP + FS) f.toList
  have ln : f.size ≠ FP + FS + 64 → opened (some (mark x)) (FP + FS) f.toList = none := fun y => if_neg fun z => y (by simpa using z.1)
  unfold showsStored shows
  rw [m] at e no cs ln ⊢
  rw [length_toList']
  sheet at hs sf e no cs ln ⊢
  vc_start
  vc
  · have y := bit_eq_one.1 (h_c_whole.symm.trans hc)
    rw [if_pos rfl] at y
    rw [e hc_0 y, y, if_neg (by omega), hc]
    rw [h_c_same_0, h_c_same, h_c_fit, band, band, band] at hok_0
    have q := @vec_eq h want
    rw [h_c_sha3.1, List.append_nil] at q
    refine ⟨by simp only [List.map, cut_zero, List.take_take]; rw [take_toList]; rfl, bok, bf.slice, fun z => ⟨hc_0, ?_⟩, ?_⟩
    · have : ok_0 = 1 := by rcases Nat.le_one_iff_eq_zero_or_eq_one.1 bok_0 with w | w <;> simp [w] at hok ⊢; omega
      rw [slice_slice (by omega)]; exact (bit_eq_one.1 (hok_0.symm.trans this)).1.2
    · refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
      rw [← q, ← vec_eq, hok, hok_0, h_c_equal]; unfold bit; split <;> split <;> simp [*, -q]
  · have y := cs.resolve_left fun y => hc (h_c_whole.trans (bit_pos (by rw [if_pos rfl]; exact y)))
    have z : c_whole_r = 0 := by have := h_c_whole ▸ bit_le; omega
    rw [no y, y, if_neg (by omega), z]
    exact ⟨rfl, by omega, bfp, nofun, rfl⟩
  · rw [no (ln hc), if_pos hc]
    exact ⟨rfl, by omega, bfp, nofun, rfl⟩
end Threshold.CCode
