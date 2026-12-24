import MoulinProg.HearL
import MoulinProg.SStartA0
import MoulinProg.SStartH
import MoulinProg.SActs
/-! The entry hear. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {o : Ops} {d : Nat} {fx : File} {ks msg out : Vec}

theorem map_claim (b : Bytes) (g : Claim → Hear) (f : Hear → RAns K) :
    (match (claimRead b).map g with | some y => f y | none => .quiet) = onClaim b fun st => f (g st) := by
  unfold onClaim; cases claimRead b <;> rfl
theorem hear_eq (c : Moulin.Com) (p : Party) {b r : Bytes} {k : Nat} (h1 : b[64]? = some p.2.val) (h2 : b[65]? = some k) (hr : r = b.drop 66) :
    Spec.hear o c p fx b = let H := disputeCall o (cmtOf c p.1) p.1 (oldId p.2) fx; let m := r.length
      let sl := fun l : Place => cut r (m - 32 * c.N + 32 * l.val) 32; let z := m - if r.getD 131 0 = 3 then 32 else 0
      if k = 0 ∧ m = 0 then H .row else if k = 1 ∧ 197 ≤ m then onClaim (r.take z) fun st => H (.accuse st (r.drop z))
      else if k = 2 ∧ m = 98 then H (.witness (Fin.ofNat 256 (r.getD 0 0)) (Fin.ofNat 256 (r.getD 1 0)) (yAt r 2) (r.drop 66))
      else if k = 3 ∧ 32 * c.N ≤ m then onClaim (r.take (m - 32 * c.N)) fun st => H (.show st sl)
      else if k = 4 ∧ m = 65 + 32 * c.N then H (.held (Fin.ofNat 256 (r.getD 0 0)) (yAt r 1) sl) else .quiet := by
  unfold Spec.hear hearRead
  dsimp only
  rw [← hr, if_neg (not_not_intro h1), h2]
  have sh : ∀ n (f : Claim → RAns K), n < 229 → onClaim (r.take n) f = .quiet := fun n f hn => by
    unfold onClaim; rw [claim_short (by rw [List.length_take]; omega)]
  match k with
  | 0 => by_cases e : r = [] <;> simp [e]
  | 1 =>
    refine (map_claim _ _ _).trans ?_
    rw [if_neg (show ¬ (1 = 0 ∧ _) by omega), if_neg (show ¬ (1 = 2 ∧ _) by omega), if_neg (show ¬ (1 = 3 ∧ _) by omega), if_neg (show ¬ (1 = 4 ∧ _) by omega)]
    by_cases e : 197 ≤ r.length
    · rw [if_pos (show 1 = 1 ∧ _ from ⟨rfl, e⟩)]
    · rw [if_neg (show ¬ (1 = 1 ∧ _) from fun z => e z.2), sh _ _ (by omega)]
  | 2 => by_cases e : r.length = 98 <;> simp only [e, if_true, if_false, and_true, and_false, true_and, false_and, reduceCtorEq, Nat.reduceEqDiff]
  | 3 =>
    refine (map_claim _ _ _).trans ?_
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases e : 32 * c.N ≤ r.length
    · rw [if_pos ⟨rfl, e⟩]
    · rw [sh _ _ (by omega), if_neg (by omega), if_neg (by omega)]
  | 4 =>
    rw [if_neg (show ¬ (4 = 0 ∧ _) by omega), if_neg (show ¬ (4 = 1 ∧ _) by omega), if_neg (show ¬ (4 = 2 ∧ _) by omega), if_neg (show ¬ (4 = 3 ∧ _) by omega)]
    by_cases e : r.length = 65 + 32 * c.N
    · rw [if_pos (show 4 = 4 ∧ _ from ⟨rfl, e⟩)]; rw [if_pos e]; rfl
    · rw [if_neg (show ¬ (4 = 4 ∧ _) from fun z => e z.2)]; rw [if_neg e]; rfl
  | k + 5 => 
    rw [if_neg (show ¬ (k + 5 = 0 ∧ _) by omega), if_neg (show ¬ (k + 5 = 1 ∧ _) by omega), if_neg (show ¬ (k + 5 = 2 ∧ _) by omega),
      if_neg (show ¬ (k + 5 = 3 ∧ _) by omega), if_neg (show ¬ (k + 5 = 4 ∧ _) by omega)]
    first | done | rfl
theorem hear_no (c : Moulin.Com) (p : Party) {b : Bytes} (h : b[64]? ≠ some p.2.val ∨ b[65]? = none) : Spec.hear o c p fx b = .quiet := by
  unfold Spec.hear hearRead
  dsimp only
  by_cases e : b[64]? ≠ some p.2.val
  · rw [if_pos e]
  · rw [if_neg e, h.resolve_left e]
set_option maxRecDepth 8000 in
theorem phaseCoord_of {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {dn : Num} {i : Fin 128} {priv : Vec} (hi : i.val < (W dn).N) (hy : FileOk W (dn, i) fx)
    (hm : msg.toList = filePub W (dn, i) fx) (hp : priv.toList = fileSec W (dn, i) fx) : priv.size = 25280 ∧
      FileView (cmtOf (W dn) dn) dn (oldId i) fx (slice priv 17088 8192) msg ∧ rd msg 6632 = (W dn).T ∧ rd msg 6633 = 192 + (W dn).f ∧
      rd msg 6634 = (W dn).N ∧ rd msg 6635 = (W dn).b := by
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := fit_nums (h dn)
  have kb := keyBytes_bytes fx.key
  have kl := kb.2.1 hy.key
  have em : msg.toList = bytesOf fx.name ++ (keyBytes fx.key ++ (Moulin.le 8 dn.val ++ [(W dn).T, 192 + (W dn).f, (W dn).N, (W dn).b, i.val])) := by
    rw [hm, filePub, ofNat_val, head_eq, keyBytes]; simp only [List.append_assoc]; rfl
  have ny : (bytesOf fx.name).length = 64 := by simp [bytesOf]
  have sm : msg.size = 6637 := by rw [← length_toList', em]; simp only [List.length_append, ny, kl, length_le]; rfl
  have bm : Bnd msg 256 := Pf.bnd_of_bytes hm (bytes_app (bytes_app (bytes_app (bytes_app (Pf.bytesOf_lt _)
    fun z hz => kb.1 z (List.mem_append_left _ hz)) (encQ_bytes _)) (head_bytes h _)) fun z hz => by rw [List.mem_singleton.1 hz]; show i.val < 256; omega)
  have all : ∀ a : Vec, Has a 0 a.toList := fun a => ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
  have am := all msg
  rw [em, Has.append, Has.append, Has.append, ny, kl, length_le] at am
  obtain ⟨m1, -, m3, m4⟩ := am
  have fs := fileSec_bytes hy
  have sp : priv.size = 25280 := by rw [← length_toList', hp, fs.2]
  have bp : Bnd priv 256 := Pf.bnd_of_bytes hp fs.1
  have ap := all priv
  rw [hp, fileSec, Has.append, length_body, hy.share.1, hy.share.2] at ap
  refine ⟨sp, ⟨⟨f5, hi, by show (2 * (W dn).f + 1 - 1) / 2 ≤ 63; omega, dn.isLt⟩, ⟨size_slice (by omega), bp.slice⟩, fun l l1 l2 => ?_, ⟨sm, bm⟩,
    by have := m1.slice; rwa [ny] at this, by have := m3.slice; rwa [length_le] at this, m4.get (k := 4) (by simp)⟩,
    m4.get (k := 0) (by simp), m4.get (k := 1) (by simp), m4.get (k := 2) (by simp), m4.get (k := 3) (by simp)⟩
  have l3 : l.val < (W dn).N := l1
  obtain ⟨j, rfl⟩ : ∃ j : Fin 128, l = oldId j := ⟨⟨l.val, by omega⟩, rfl⟩
  have j1 : j.val < (comAt W dn.val).N := by rw [comAt_val]; exact l3
  have j2 : j ≠ i := fun z => l2 (congrArg oldId z)
  have r := Sb.has_rows (n := 64) (fun j _ => by
    show (if j.val < (comAt W dn.val).N ∧ j ≠ i then fx.pk (oldId j) else List.replicate 64 0).length = 64
    split
    · next c => exact (hy.pk j c.1 c.2).1
    · rfl) ap.2 j.val (by simp)
  rw [show (List.finRange 128)[j.val]'(by simp) = j by simp, if_pos ⟨j1, j2⟩] at r
  have s := r.slice
  have := j.isLt
  rw [(hy.pk j j1 j2).1] at s
  rw [slice_slice (by show 64 * j.val + 64 ≤ _; omega)]
  exact s
def Told (a : RAns K) (l : Events) : Prop := Ev.fault ∉ l ∧ reveals l <+: shown .hear a ∧ replies l = [(outOf a, [])] ∧ orderly l
theorem Heard.told {a : RAns K} {l : Nat} {ms : Events} (h : Heard a out l ms) (s : Store) : Told a (ms ++ [.commit s, .reply (slice out 0 l).toList []]) := by
  obtain ⟨⟨rv, rfl, p⟩, -, e⟩ := h
  obtain ⟨a1, a2, a3, a4, -⟩ := trace_facts (s' := s) rv (slice out 0 l).toList []
  exact ⟨a1, a2.symm ▸ p, e ▸ a3, a4⟩
theorem told_quiet (s : Store) : Told .quiet [.commit s, .reply [] []] := by
  obtain ⟨a1, a2, a3, a4, -⟩ := trace_facts (s' := s) [] [] []
  exact ⟨a1, List.nil_prefix, a3, a4⟩
theorem hear_core (T : Tied O o) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {dn : Num} {i : Fin 128} {pub sec inp priv coins : Vec} (hi : i.val < (W dn).N)
    (hy : FileOk W (dn, i) fx) (hm : msg.toList = filePub W (dn, i) fx) (hp : priv.toList = fileSec W (dn, i) fx) (hn : bytesOf fx.name = inp.toList.take 64)
    (bi : Bnd inp 256) : j_hear.Gives O [pub, sec, inp, msg, priv, coins] (Told (Spec.hear o (W dn) (dn, i) fx inp.toList)) := by
  obtain ⟨sp, g, r0, r1, r2, r3⟩ := phaseCoord_of h hi hy hm hp
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fit_nums (h dn)
  have sm := g.m.1
  have bm := g.m.2
  have r4 : rd msg 6636 = i.val := g.at'.2.2
  have at' : ∀ k, k < inp.size → inp.toList[k]? = some (rd inp k) := fun k hk => by
    rw [← getD_toList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_toList']; exact hk)]; rfl
  vc_start
  vc_step 1
  · vc
    rw [hear_no _ _ (.inr (List.getElem?_eq_none (by rw [length_toList']; omega)))]
    exact told_quiet _
  have s66 : 66 ≤ inp.size := by omega
  have en : slice inp 0 64 = slice msg 0 64 := Array.toList_inj.1 (by rw [g.at'.1, hn, toList_slice_zero])
  vc_step 3
  obtain rfl : n = (cmtOf (W dn) dn).N := hn.trans r2
  obtain rfl : me = (oldId i).val := hme.trans r4
  have eN : (cmtOf (W dn) dn).N = (W dn).N := rfl
  have eI : (oldId i).val = i.val := rfl
  vc_call (j_comok.spec O msg 6624 (by omega) (by decide) bm)
  vc_call (same.spec O (slice inp 0 64) (slice msg 0 64) (congrArg _ en) bi.slice bm.slice)
  subst h_j_comok h_same
  vc_step 1
  · vc
    simp only [hear_and, bit_eq_zero, Nat.reduceAdd, r0, r1, r2, r3, en, and_true] at hc
    rw [hear_no _ _ (.inl (by rw [at' 64 (by omega)]; exact fun z => hc (by have : rd inp 64 = i.val := Option.some.inj z; omega)))]
    exact told_quiet _
  simp only [hear_and, bit_eq_zero, Classical.not_not] at hc
  have e64 : rd inp 64 = i.val := hc.1.2
  vc_step 4
  obtain rfl : f = (cmtOf (W dn) dn).f := by show _ = (2 * (W dn).f + 1 - 1) / 2; omega
  obtain ⟨R, hR⟩ : ∃ R, R = slice inp 66 m := ⟨_, rfl⟩
  have sR : R.size = m := hR ▸ size_slice (by omega)
  have bR : Bnd R 256 := hR ▸ bi.slice
  have eR : R.toList = inp.toList.drop 66 := by rw [hR, toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)]
  have cutR : ∀ a z, a + z ≤ m → (slice inp (66 + a) z).toList = (R.toList.drop a).take z := fun a z _ => by rw [← toList_slice, hR, slice_slice (by omega)]
  have byte : ∀ k, rd R k = (Fin.ofNat 256 (rd R k) : Place).val := fun k => (Nat.mod_eq_of_lt (bR k)).symm
  rw [hear_eq (W dn) (dn, i) (by rw [at' 64 (by omega), e64]) (at' 65 (by omega)) eR]
  simp only [length_toList', sR, getD_toList]
  vc_split
  · rw [if_pos hc]
    vc_call (rowed_spec O T g size_zeros)
    have := h_j_rowed.2.1
    vc
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using h_j_rowed.told (pub.toList, sec.toList)
  rw [if_neg hc]
  vc_split
  · rw [if_pos hc]
    have m7 := hc.2
    vc_step 1
    have e131 : rd R 131 = rd inp 197 := by rw [hR, rd_slice_lt (by omega)]
    have ec : (if rd R 131 = 3 then 32 else 0) = c := by rw [hc, e131]; unfold bit; split <;> rfl
    have c3 : c ≤ 32 := by rw [← ec]; split <;> omega
    have t1 : (slice inp 66 (m - c)).toList = R.toList.take (m - c) := cutR 0 _ (by omega)
    have t2 : (slice inp (inp.size - c) c).toList = R.toList.drop (m - c) := by
      rw [show inp.size - c = 66 + (m - c) by omega, cutR _ _ (by omega), List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)]
    rw [ec, ← t1, ← t2]
    vc_call (accuse_spec O T g size_zeros (s := slice inp 66 (m - c)) (tk := slice inp (inp.size - c) c) bi.slice
      ⟨by rw [size_slice (by omega), rd_slice_lt (by omega)]; exact hc, bi.slice⟩)
    have := h_j_accuse.2.1
    vc
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using h_j_accuse.told (pub.toList, sec.toList)
  rw [if_neg hc]
  vc_split
  · rw [if_pos hc]
    have m9 := hc.2
    have A := witness_spec O T g (size_zeros (n := 12192)) (rr := R) _ _ (yAt R.toList 2) (R.toList.drop 66) ⟨by omega, bR⟩ ⟨byte 0, byte 1⟩
      (Sb.bytesOf_yAt bR (by omega)) (by rw [toList_slice, List.take_of_length_le (by rw [List.length_drop, length_toList']; omega)])
    rw [m9] at hR
    subst hR
    vc_call A
    have := h_j_witness.2.1
    vc
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using h_j_witness.told (pub.toList, sec.toList)
  rw [if_neg hc]
  vc_split
  · rw [eN] at hc; rw [if_pos hc]
    have m9 := hc.2
    rw [← show (slice inp 66 (m - 32 * (W dn).N)).toList = R.toList.take (m - 32 * (W dn).N) from cutR 0 _ (by omega)]
    vc_call (show_spec O T g size_zeros (s := slice inp 66 (m - 32 * (cmtOf (W dn) dn).N))
      (xs := slice inp (inp.size - 32 * (cmtOf (W dn) dn).N) (32 * (cmtOf (W dn) dn).N)) (fun l => cut R.toList (m - 32 * (W dn).N + 32 * l.val) 32) bi.slice
      ⟨size_slice (by omega), bi.slice⟩ fun q hq => by
        rw [slice_slice (by omega), cut, ← cutR _ _ (by omega)]; congr 2; omega)
    have := h_j_show.2.1
    vc
    simpa only [List.append_assoc, List.nil_append, List.cons_append, eN] using h_j_show.told (pub.toList, sec.toList)
  rw [eN] at hc; rw [if_neg hc]
  vc_split
  · rw [eN] at hc; rw [if_pos hc]
    have m9 := hc.2
    have A := held_spec O T g (size_zeros (n := 12192)) (rr := R) _ (yAt R.toList 1) (fun l => cut R.toList (m - 32 * (W dn).N + 32 * l.val) 32)
      ⟨by omega, bR⟩ (byte 0) (Sb.bytesOf_yAt bR (by omega)) fun q hq => by rw [slice_slice (by omega), cut, toList_slice]; congr 2; omega
    subst hR
    vc_call A
    have := h_j_held.2.1
    vc
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using h_j_held.told (pub.toList, sec.toList)
  · rw [eN] at hc; rw [if_neg hc]
    vc
    exact told_quiet _
theorem hear_gives (W : Num → Moulin.Com) (o : Ops) (h : ∀ d, (W d).Fit) (T : Tied O o) (d : Num) (i : Fin 128) (x : File) (inp : Bytes) (hi : i.val < (W d).N)
    (hx : FileOk W (d, i) x) (hn : bytesOf x.name = inp.take 64) (bi : IsBytes inp) :
    j_hear.Gives O [#[], #[], inp.toArray, (filePub W (d, i) x).toArray, (fileSec W (d, i) x).toArray, #[]] fun l =>
      Ev.fault ∉ l ∧ reveals l <+: shown .hear (Spec.hear o (W d) (d, i) x inp) ∧ replies l = [(outOf (Spec.hear o (W d) (d, i) x inp), [])] ∧ orderly l :=
  hear_core O T h hi hx rfl rfl hn (Bnd.toArray (by decide) bi)
end Threshold.JPf
