import MoulinProg.SStartQ
import Lang.Keep
/-! The start of a batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
namespace Bat

set_option maxRecDepth 100000 in
theorem batch_core {o : Ops} (T : Tied O o) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {y : File} {x : Bytes × Bytes} (inp msg priv coins : Vec)
    (g : Given W d d' i .batch seed hedge ek ek' (some y) x inp.toList coins.toList) (a b : Nat)
    (hmsg : msg.toList = ek i ++ filePub W (d, i) y) (hpriv : priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ fileSec W (d, i) y) :
    j_batche.Gives O [Lang.zeros a, Lang.zeros b, inp, msg, priv, coins]
      (Started W h o d d' i .batch seed hedge ek ek' (some y) a b inp.toList coins.toList) := by
  obtain ⟨hy, hname⟩ := g.hf y rfl
  obtain ⟨f1, f2, f3, f4, -, f5, f6⟩ := h d
  have lq : (W d).least = max (W d).T (2 * (W d).f + 1) := rfl
  have hi := g.hi
  have oe := g.h1 i hi
  have kb := keyBytes_bytes y.key
  have kl := kb.2.1 hy.key
  have em : msg.toList = ek i ++ (bytesOf y.name ++ (keyBytes y.key ++ (Moulin.le 8 d.val ++ [(W d).T, 192 + (W d).f, (W d).N, (W d).b, i.val]))) := by
    rw [hmsg, filePub, ofNat_val, head_eq, keyBytes]; simp only [List.append_assoc]; rfl
  have ny : (bytesOf y.name).length = 64 := by simp [bytesOf]
  have sm : msg.size = 10381 := by
    rw [← length_toList', em]; simp only [List.length_append, oe.1, ny, kl, length_le]; rfl
  have bmsg : Bnd msg 256 := Pf.bnd_of_bytes hmsg (bytes_app oe.2 (bytes_app (bytes_app (bytes_app (bytes_app (Pf.bytesOf_lt _)
    fun z hz => kb.1 z (List.mem_append_left _ hz)) (encQ_bytes _)) (head_bytes h _)) fun z hz => by rw [List.mem_singleton.1 hz]; omega))
  have all : Has msg 0 msg.toList := ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
  rw [em, Has.append, Has.append, Has.append, Has.append, oe.1, ny, kl, length_le] at all
  obtain ⟨m0, m1, m2, m3, m4⟩ := all
  have r0 : rd msg 10376 = (W d).T := m4.get (k := 0) (by simp)
  have r1 : rd msg 10377 = 192 + (W d).f := m4.get (k := 1) (by simp)
  have r2 : rd msg 10378 = (W d).N := m4.get (k := 2) (by simp)
  have q11 : rd msg (10368 + 11) = (W d).b := m4.get (k := 3) (by simp)
  have r3 : rd msg 10380 = i.val := m4.get (k := 4) (by simp)
  have mh : (slice msg 10368 13).toList = Moulin.head W (Fin.ofNat _ d.val) ++ [i.val] := by
    have := (Has.append.2 ⟨m3, by rw [length_le]; exact m4⟩).slice
    rw [ofNat_val, head_eq, List.append_assoc]
    rwa [List.length_append, length_le] at this
  have md : (slice msg 10368 8).toList = Moulin.le 8 d.val := by have := m3.slice; rwa [length_le] at this
  have mk : (slice msg 1632 8736).toList = keyBytes y.key := by have := m2.slice; rwa [kl] at this
  have mn : (slice msg 1568 64).toList = bytesOf y.name := by have := m1.slice; rwa [ny] at this
  have dk := Kem.length_dk g.hs.1
  have fs := fileSec_bytes hy
  have sv : priv.size = 33056 := by
    rw [← length_toList', hpriv, secretOf]; simp only [List.length_append, List.length_take, List.length_drop, dk, g.hh.1, fs.2]; rfl
  have bv : Bnd priv 256 := Pf.bnd_of_bytes hpriv (bytes_app (bytes_app (bytes_app (Kem.bytes_take (Kem.dk_bytes g.hs.2) _)
    (Kem.bytes_drop (Kem.dk_bytes g.hs.2) _)) g.hh.2) fs.1)
  have bi : Bnd inp 256 := Pf.bnd_of_bytes rfl g.bi
  have bc : Bnd coins 256 := Pf.bnd_of_bytes rfl g.bc
  have gd : ∀ n, inp.toList.getD n 0 = rd inp n := fun _ => getD_toList
  have no : ¬ BatchIs (W d) i inp.toList → Started W h o d d' i .batch seed hedge ek ek' (some y) a b inp.toList coins.toList
      [.commit ((Lang.zeros a).toList, (Lang.zeros b).toList), .reply [] []] := fun c => by
    unfold Started; rw [taskOf_batch, if_neg c]; exact idle_blank ..
  have si := setIs_iff (h d) inp.toList 0
  have es : ∀ m, m = rd inp 67 → (slice inp 68 m).toList = Moulin.setOf inp.toList := fun m e => by rw [toList_slice, Moulin.setOf, gd, e]
  clear em hmsg m1 m2 m3 m4 dk fs kb
  have q8 : rd msg (10368 + 8) = (W d).T := r0
  have q9 : rd msg (10368 + 9) = 192 + (W d).f := r1
  have q10 : rd msg (10368 + 10) = (W d).N := r2
  have qq : max (rd msg (10368 + 8)) (2 * (rd msg (10368 + 9) % 64) + 1) = (W d).least := by omega
  have e6 : (192 + (W d).f) % 2 ^ 6 = (W d).f := by keep_only f1 f2 f3 f4 lq; omega
  by_cases s0 : SetIs inp.toList (W d).least (W d).N 0
  rotate_left
  · vc_start
    vc_step 2
    · exact absurd (h_j_used.trans rd_zeros) hc
    clear hc h_j_used
    vc_step 6
    · omega
    rw [h_j_quorum, qq, r2, bit_neg s0] at h_j_set
    subst h_j_set
    vc_step 1
    · vc
      exact no fun c => s0 (si.2 ⟨c.1, by rw [c.2.2.1]; rfl⟩)
    all_goals exact absurd (Nat.mod_one _) hc
  obtain ⟨so, sd⟩ := si.1 s0
  have t2 := s0.2.1
  rw [length_toList', gd] at t2
  have sl := sorted_len so.1 so.2.1
  have s4 := so.2.2.2
  rw [gd] at s4
  have nd : ∀ m, m = rd inp 67 → ((slice inp 68 m).toList ++ List.map (fun x => 128 + x) (List.range 0)).Nodup := fun m e => by
    rw [es m e, List.range_zero, List.map_nil, List.append_nil]; exact so.1.imp fun h => Nat.ne_of_lt h
  have sn : slice inp 0 64 = slice msg 1568 64 := Array.toList_inj.1 (by rw [toList_slice_zero, mn, hname])
  vc_start
  vc_step 2
  · exact absurd (h_j_used.trans rd_zeros) hc
  clear hc h_j_used
  vc
  · omega
  · rw [h_j_comok, h_j_set, h_j_quorum, qq, r2, bit_pos s0, bit_pos (by omega)] at hc
    exact absurd hc (by decide)
  all_goals try first | exact nd m hm | exact ⟨Nat.le_trans size_slice_le (by omega), by decide⟩
  all_goals
    replace h_j_quorum := h_j_quorum.trans qq
    clear q8 q9 q10 q11 qq h_j_comok h_j_quorum_0
    rw [es m hm, List.range_zero, List.map_nil, List.append_nil, r3] at h_j_partySlot
    obtain ⟨u1, u2, u3, u4, u5⟩ := h_j_partySlot
    have pi : (i.val ∈ Moulin.setOf inp.toList ↔ pos < 256) ∧ (pos < 256 → pos = (Moulin.setOf inp.toList).idxOf i.val) := by
      rw [u5]; split
      · next c => have := List.idxOf_lt_length_of_mem c; exact ⟨⟨fun _ => by omega, fun _ => c⟩, fun _ => rfl⟩
      · next c => exact ⟨⟨fun z => absurd z c, fun z => absurd z (by decide)⟩, fun z => absurd z (by decide)⟩
    have bi' : BatchIs (W d) i inp.toList ↔ (pos < 256 ∧ k = 32) ∧ 1 ≤ kap ∧ 2 * ((W d).f + kap - 1) + 1 ≤ m ∧ (W d).least ≤ w ∧ w ≤ m := by
      unfold BatchIs
      rw [gd, gd, gd, s4, ← hk, ← hkap, ← hw, ← hm, pi.1]
      exact ⟨fun c => ⟨⟨c.2.1, c.2.2.2.1⟩, c.2.2.2.2⟩, fun c => ⟨so, c.1.1, List.eq_nil_of_length_eq_zero (by rw [hm, ← s4]; exact sd), c.1.2, c.2⟩⟩
    have ef : f = (W d).f := by rw [hf, r1, e6]
    have ck : ok = bit (BatchIs (W d) i inp.toList) := by
      rw [hok, hok_0, h_same, bit_pos sn, and_one_bit]
      simp only [band]
      exact bit_congr (by rw [bi', h_j_quorum, ef]; keep_only; omega)
  · exact no fun c => by rw [bit_pos c] at ck; omega
  all_goals obtain ⟨⟨c1, c2⟩, c3⟩ := bi'.1 (Classical.byContradiction fun c => hc (ck.trans (bit_neg c)))
  rotate_left
  repeat first | omega | exact u2
  have c := bi'.2 ⟨⟨c1, c2⟩, c3⟩
  have c4 : w ≤ m ∧ k < 256 := ⟨c3.2.2.2, by omega⟩
  obtain ⟨v1, v2, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, v3⟩ := h_j_params
  have s12 : (slice msg 10368 13).size = 13 := size_slice (by omega)
  have kp : ∀ k, k < 336 → rd (splice hd 336 (slice msg 10368 13)) k = rd hd k := fun k hk => rd_splice_out (by omega)
  have p3 : Has (splice hd 336 (slice msg 10368 13)) 16 (Moulin.setOf inp.toList) :=
    u3.keep (by rw [size_splice, v1, u1]) fun k h1 h2 => (kp k (by omega)).trans (v3 k (by omega))
  have lt : ∀ x ∈ Moulin.setOf inp.toList, x < 128 := fun x hx => Nat.lt_of_lt_of_le (so.2.1 x hx) f4
  have tko := c.task g.bi d hy.key
  have TS := task_spec O (batchHead d y inp.toList) (some y.name) (Lang.zeros 6464) (splice hd 336 (slice msg 10368 13)) (slice msg 10368 8)
    (slice msg 10368 8) (slice inp 0 64) (slice msg 1632 8736) 1 rfl (by rw [size_splice, v1]) (v2.splice bmsg.slice) tko
    (le_of_eq_of_le (List.length_map _) (by omega)) ⟨(kp 5 (by omega)).trans (a5.trans (hk.trans (gd _).symm)), (kp 6 (by omega)).trans (a6.trans (hkap.trans (gd _).symm))⟩
    (by rw [show (batchHead d y inp.toList).S.map (·.val) = Moulin.setOf inp.toList from toFin_val lt]; exact p3) md md
    (size_slice (by omega)) (size_slice (by omega)) (.inr ⟨rfl, y.name, y.key, rfl, by rw [sn, mn], rfl, mk⟩)
  rw [show [kindByte (batchHead d y inp.toList).kind, wByte (batchHead d y inp.toList), (batchHead d y inp.toList).S.length, 1] = [53, w, m, 1] by
    rw [hm, hw, ← s4, ← gd]; exact congrArg (fun n => [53, inp.toList.getD 66 0, n, 1]) (List.length_map _)] at TS
  vc_call TS
  obtain ⟨_, w2, w3⟩ := h_j_task
  rw [task_batch rfl] at w3
  obtain ⟨e4, op⟩ := batch_tail (o := o) (hd := splice hd 336 (slice msg 10368 13)) (tk := slice tk 0 l) h g c bmsg m0 mk bv hpriv
    (by rw [size_splice, v1]) (v2.splice bmsg.slice)
    ⟨(kp 1 (by omega)).trans a1, (kp 2 (by omega)).trans (a2.trans r3), (kp 3 (by omega)).trans (a3.trans ef), (kp 4 (by omega)).trans (a4.trans ef),
      (kp 5 (by omega)).trans (a5.trans hk), (kp 6 (by omega)).trans (a6.trans hkap), (kp 7 (by omega)).trans (a7.trans hw),
      (kp 8 (by omega)).trans (by rw [a8, ← hm, ← hw]), (kp 9 (by omega)).trans a9, (kp 10 (by omega)).trans (a10.trans (pi.2 c1))⟩
    ⟨by rw [kp 11 (by omega), v3 11 (by omega), u4 11 (by omega), rd_zeros], by rw [kp 12 (by omega), v3 12 (by omega), u4 12 (by omega), rd_zeros]⟩
    p3 (mh ▸ Has.splice (by omega)) w3 (Nat.le_trans size_slice_le (by omega)) rfl
  vc_call (open_spec O T W (setup W h) (d, i) (batchHead d y inp.toList) (some y.name) seed hedge (keyAt .batch ek ek') (some y) a b 0 0
    (Lang.zeros a) (Lang.zeros b) (splice hd 336 (slice msg 10368 13)) (slice msg 1632 8736) (slice tk 0 l) msg priv coins _ rfl op rfl rfl bc)
  obtain ⟨z1, z2⟩ := h_j_open.acts (e := .batch) (by simp)
  obtain ⟨y1, y2, y3, -⟩ := h_j_open
  vc_step 1
  have ew : load64_r = word hd 272 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  have bl : load64_r < 1099511627776 := by omega
  rw [← ew] at z1 z2
  vc
  · unfold Started
    rw [taskOf_batch, if_pos c, g.he]
    rw [e4] at z2
    dsimp only at z2 ⊢
    simp only [List.append_assoc, List.nil_append, List.cons_append] at z2 ⊢
    rw [hspot]
    split at z2
    · next z => rw [if_pos (by exact z)]; exact z2
    · next z => rw [if_neg (by exact z)]; exact z2
  all_goals first | omega | exact z1 | (rw [hspot]; exact z1)
end Bat
theorem batch_gives {o : Ops} (T : Tied O o) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {file : Option File} {x : Bytes × Bytes} {inp coins : Bytes} (g : Given W d d' i .batch seed hedge ek ek' file x inp coins)
    (a b : Nat) : j_batche.Gives O [Lang.zeros a, Lang.zeros b, inp.toArray, (ek i ++ x.1).toArray,
      (secretOf (Kem.keyGen seed).2 hedge ++ x.2).toArray, coins.toArray] (Started W h o d d' i .batch seed hedge ek ek' file a b inp coins) := by
  cases file with
  | none => exact absurd g.hg nofun
  | some y =>
    have e : x = (filePub W (d, i) y, fileSec W (d, i) y) := (Option.some.inj g.hg).symm
    subst e
    exact Bat.batch_core O T h inp.toArray _ _ coins.toArray g a b rfl rfl
end Threshold.JPf
