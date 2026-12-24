import SpongeProg.Open
import SpongeProg.StartL0
/-! The start of a resharing at an old party. -/
namespace Threshold.JPf.Ora
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Num Threshold.Code Classical
open Threshold.Moulin hiding encI
open Threshold.Moulin.Spec hiding call hello first
open Threshold.JCode hiding j_makee j_caps j_open j_keygene j_batche j_leavee j_joine j_pairs j_rekey j_firste
open Threshold.Moulin.Ora Threshold.JCode.Ora
variable [Kit] (O : Oracle)

theorem leave_core {o : Ops} (T : Tied O o) (hN : Near O) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {y : File} {x : Bytes × Bytes} (inp msg priv coins : Vec)
    (g : Given W d d' i .leave seed hedge ek ek' (some y) x inp.toList coins.toList) (a b : Nat)
    (hmsg : msg.toList = ek i ++ (filePub W (d, i) y ++ comDescrOf W d' ek')) (hv : priv.toList = secretOf (keyGen seed).2 hedge ++ fileSec W (d, i) y) :
    j_leavee.Gives O [Lang.zeros a, Lang.zeros b, inp, msg, priv, coins]
      (Started W h o d d' i .leave seed hedge ek ek' (some y) a b inp.toList coins.toList) := by
  obtain ⟨hy, hname⟩ := g.hf y rfl
  obtain ⟨f1, f2, f3, f0, f4, f5, f6⟩ := fit_nums (h d)
  obtain ⟨f1', f2', f3', f0', f4', f5', f6'⟩ := fit_nums (h d')
  have hi := g.hi
  have oe := g.h1 i hi
  have kb := keyBytes_bytes y.key
  have kl := kb.2.1 hy.key
  obtain ⟨rl, rb, ra⟩ := comDescr_at h g.h2
  have em : msg.toList = ek i ++ (bytesOf y.name ++ (keyBytes y.key ++ (Moulin.le 8 d.val ++ ([(W d).T, 192 + (W d).f, (W d).N, (W d).b, i.val] ++ comDescrOf W d' ek')))) := by
    rw [hmsg, filePub, ofNat_val, head_eq, keyBytes]; simp only [List.append_assoc]; rfl
  obtain ⟨w, ew0⟩ : ∃ w, w = Moulin.bound o (comDescrOf W d' ek') := ⟨_, rfl⟩
  have wl : w < 2 ^ 512 := ew0 ▸ Sb.bound_lt o _
  have ny : (bytesOf y.name).length = 64 := by simp [bytesOf]
  have sm : msg.size = 10393 + 1568 * (W d').N := by
    rw [← length_toList', em]; simp only [List.length_append, oe.1, ny, kl, length_le, rl, List.length_cons, List.length_nil]; omega
  have bmsg : Bnd msg 256 := Pf.bnd_of_bytes hmsg (bytes_app oe.2 (bytes_app (bytes_app (bytes_app (bytes_app (bytes_app (Pf.bytesOf_lt _)
    fun z hz => kb.1 z (List.mem_append_left _ hz)) (encQ_bytes _)) (head_bytes h _)) fun z hz => by rw [List.mem_singleton.1 hz]; omega) rb))
  have all : Has msg 0 msg.toList := ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
  rw [em, Has.append, Has.append, Has.append, Has.append, Has.append, oe.1, ny, kl, length_le] at all
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := all
  obtain ⟨m6, mr⟩ := ra msg 10381 m5
  have sro : (slice msg 10381 (10393 + 1568 * (W d').N - 10381)).toList = comDescrOf W d' ek' := by
    have := Has.slice (a := msg) (o := 10381) m5
    rwa [rl, show 12 + 1568 * (W d').N = 10393 + 1568 * (W d').N - 10381 by omega] at this
  rw [head_eq, Has.append, length_le] at m6
  have r0 : rd msg 10376 = (W d).T := m4.get (k := 0) (by simp)
  have r1 : rd msg 10377 = 192 + (W d).f := m4.get (k := 1) (by simp)
  have r2 : rd msg 10378 = (W d).N := m4.get (k := 2) (by simp)
  have r3 : rd msg 10380 = i.val := m4.get (k := 4) (by simp)
  have r4 : rd msg 10389 = (W d').T := m6.2.get (k := 0) (by simp)
  have r5 : rd msg 10390 = 192 + (W d').f := m6.2.get (k := 1) (by simp)
  have r6 : rd msg 10391 = (W d').N := m6.2.get (k := 2) (by simp)
  have mh : (slice msg 10368 13).toList = Moulin.head W (Fin.ofNat _ d.val) ++ [i.val] := by
    have := (Has.append.2 ⟨m3, by rw [length_le]; exact m4⟩).slice
    rw [ofNat_val, head_eq, List.append_assoc]
    rwa [List.length_append, length_le] at this
  have md : (slice msg 10368 8).toList = Moulin.le 8 d.val := by have := m3.slice; rwa [length_le] at this
  have md' : (slice msg 10381 8).toList = Moulin.le 8 d'.val := by have := m6.1.slice; rwa [length_le] at this
  have mk : (slice msg 1632 8736).toList = keyBytes y.key := by have := m2.slice; rwa [kl] at this
  have mn : (slice msg 1568 64).toList = bytesOf y.name := by have := m1.slice; rwa [ny] at this
  have le8 : ∀ n : Num, Num.le (Moulin.le 8 n.val) 0 8 = n.val := fun n => by
    have := n.isLt
    simp only [Num.le, Moulin.le, tab]; simp; omega
  have dk := Kem.length_dk g.hs.1
  have fs := fileSec_bytes hy
  have sv : priv.size = 33056 := by
    rw [← length_toList', hv, secretOf]; simp only [List.length_append, List.length_take, List.length_drop, dk, g.hh.1, fs.2]; rfl
  have bv : Bnd priv 256 := Pf.bnd_of_bytes hv (bytes_app (bytes_app (bytes_app (Kem.bytes_take (Kem.dk_bytes g.hs.2) _)
    (Kem.bytes_drop (Kem.dk_bytes g.hs.2) _)) g.hh.2) fs.1)
  have bi : Bnd inp 256 := Pf.bnd_of_bytes rfl g.bi
  have bc : Bnd coins 256 := Pf.bnd_of_bytes rfl g.bc
  have gd : ∀ n, inp.toList.getD n 0 = rd inp n := fun _ => getD_toList
  have no : ¬ LeaveIs (W d) i d d' y inp.toList → Started W h o d d' i .leave seed hedge ek ek' (some y) a b inp.toList coins.toList
      [.commit ((Lang.zeros a).toList, (Lang.zeros b).toList), .reply [] []] := fun c => by
    unfold Started; rw [taskOf_leave, if_neg c]; exact idle_blank ..
  have si := setIs_iff (h d) inp.toList 8736
  have es : ∀ m, m = rd inp 67 → (slice inp 68 m).toList = Moulin.setOf inp.toList := fun m e => by rw [toList_slice, Moulin.setOf, gd, e]
  have q0 : rd msg (10368 + 8) = (W d).T := r0
  have q1 : rd msg (10368 + 9) = 192 + (W d).f := r1
  have q2 : rd msg (10368 + 10) = (W d).N := r2
  have q4 : rd msg (10381 + 8) = (W d').T := r4
  have q5 : rd msg (10381 + 9) = 192 + (W d').f := r5
  have q6 : rd msg (10381 + 10) = (W d').N := r6
  have q3 : rd msg (10368 + 11) = (W d).b := m4.get (k := 3) (by simp)
  have q7 : rd msg (10381 + 11) = (W d').b := m6.2.get (k := 3) (by simp)
  have d1 : Num.le (slice msg 10368 8).toList 0 8 = d.val := by rw [md, le8]
  have d2 : Num.le (slice msg 10381 8).toList 0 8 = d'.val := by rw [md', le8]
  rw [show max (W d).T (2 * (W d).f + 1) = max (rd msg (10368 + 8)) (2 * (rd msg (10368 + 9) % 64) + 1) by omega, ← r2] at si
  vc_start
  vc_step 2
  · exact absurd (h_j_used.trans rd_zeros) hc
  clear hc h_j_used
  vc_step 3
  · omega
  vc_step 5
  · vc
    refine no fun c => ?_
    rw [h_j_comok_0, h_j_comok, h_j_set, h_j_quorum] at hc
    simp only [leave_and, leave_zero] at hc
    exact hc ⟨⟨⟨by omega, by omega⟩, by omega⟩, si.2 ⟨c.1, by rw [c.2.2.2.2.2.2]; exact kl⟩⟩
  rw [h_j_comok_0, h_j_comok, h_j_set, h_j_quorum] at hc
  simp only [leave_and, leave_zero, Classical.not_not] at hc
  obtain ⟨so, sd⟩ := si.1 hc.2
  obtain ⟨t1, t2, -⟩ := hc.2
  rw [length_toList'] at t1
  rw [length_toList', gd] at t2
  have sl := sorted_len so.1 so.2.1
  have s4 := so.2.2.2
  rw [gd] at s4
  vc_step 2
  have nd : ((slice inp 68 m).toList ++ (List.range (rd msg 10391)).map (128 + ·)).Nodup := by
    rw [es m hm]
    refine List.nodup_append.2 ⟨so.1.imp fun h => Nat.ne_of_lt h, List.pairwise_map.2 (List.nodup_range.imp fun h e => h (Nat.add_left_cancel e)), fun x hx z hz => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hz
    have := so.2.1 x hx
    omega
  vc_call (j_partySlot.spec O _ (slice inp 68 m) (rd msg 10391) (rd msg 10380) size_zeros (Bnd.zeros (by decide)) bi.slice
    ⟨Nat.le_trans size_slice_le (by omega), by omega⟩ nd)
  dsimp only at h_j_partySlot
  rw [es m hm, r3, r6] at h_j_partySlot
  obtain ⟨u1, u2, u3, u4, u5⟩ := h_j_partySlot
  have pi : (pos < m ↔ i.val ∈ Moulin.setOf inp.toList) ∧
      (pos < m → pos = (Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·)).idxOf i.val) := by
    rw [u5]
    by_cases c : i.val ∈ Moulin.setOf inp.toList
    · rw [if_pos (List.mem_append_left _ c), List.idxOf_append, if_pos c]
      have := List.idxOf_lt_length_of_mem c
      exact ⟨⟨fun _ => c, fun _ => by omega⟩, fun _ => rfl⟩
    · rw [if_neg fun z => ?_]
      · exact ⟨⟨fun z => by omega, fun z => absurd z c⟩, fun z => by omega⟩
      · obtain ⟨k, _, e⟩ := List.mem_map.1 ((List.mem_append.1 z).resolve_left c)
        have := i.isLt
        omega
  have sn : slice inp 0 64 = slice msg 1568 64 := Array.toList_inj.1 (by rw [toList_slice_zero, mn, hname])
  have sr : (slice inp (68 + m) 8736).toList = inp.toList.drop (68 + (Moulin.setOf inp.toList).length) := by
    rw [toList_slice, List.take_of_length_le (by rw [hm, ← s4]; exact Nat.le_of_eq sd), hm, ← s4]
  have li : LeaveIs (W d) i d d' y inp.toList ↔ (((pos < m ∧ rd inp 64 ||| rd inp 65 ||| rd inp 66 = 0) ∧ d.val < d'.val) ∧
      slice inp 0 64 = slice msg 1568 64) ∧ slice inp (68 + m) 8736 = slice msg 1632 8736 := by
    rw [LeaveIs, gd, gd, gd, ← sr, pi.1, or_eq_zero, or_eq_zero, ← Array.toList_inj (xs := slice inp (68 + m) 8736), mk]
    exact ⟨fun c => ⟨⟨⟨⟨c.2.1, ⟨c.2.2.1, c.2.2.2.1⟩, c.2.2.2.2.1⟩, c.2.2.2.2.2.1⟩, sn⟩, c.2.2.2.2.2.2⟩,
      fun ⟨⟨⟨⟨a, ⟨b, c⟩, e⟩, f⟩, _⟩, k⟩ => ⟨so, a, b, c, e, f, k⟩⟩
  vc_step 6
  · vc
    refine no fun c => ?_
    rw [h_same_0, h_same, h_load64_0.1, h_load64.1, d1, d2] at hc
    simp only [leave_and, leave_zero] at hc
    exact hc (li.1 c)
  rw [h_same_0, h_same, h_load64_0.1, h_load64.1, d1, d2] at hc
  simp only [leave_and, leave_zero, Classical.not_not] at hc
  have c := li.2 hc
  have pm := hc.1.1.1.1
  vc
  obtain ⟨v1, v2, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, v3⟩ := h_j_params
  have s12 : (slice msg 10368 13).size = 13 := size_slice (by omega)
  have kp : ∀ k, k < 336 → rd (splice hd 336 (slice msg 10368 13)) k = rd hd k := fun k hk => rd_splice_out (by omega)
  have ll : (Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·)).length ≤ 256 := by
    rw [List.length_append, List.length_map, List.length_range]; omega
  have p3 : Has (splice hd 336 (slice msg 10368 13)) 16 (Moulin.setOf inp.toList ++ (List.range (W d').N).map (128 + ·)) :=
    u3.keep (by rw [size_splice, v1, u1]) fun k h1 h2 => (kp k (by omega)).trans (v3 k (by omega))
  have lt : ∀ x ∈ Moulin.setOf inp.toList, x < 128 := fun x hx => Nat.lt_of_lt_of_le (so.2.1 x hx) f4
  have TS := task_spec O (leaveHead w d d' y inp.toList) (some y.name) (Lang.zeros 6464) (splice hd 336 (slice msg 10368 13)) (slice msg 10368 8)
    (slice msg 10381 8) (slice inp 0 64) (slice msg 1632 8736) 1 rfl (by rw [size_splice, v1]) (v2.splice bmsg.slice) (leave_ok d d' wl hy.key (by omega))
    (le_of_eq_of_le (List.length_map _) (by omega)) ⟨(kp 5 (by omega)).trans a5, (kp 6 (by omega)).trans a6⟩
    (by rw [show (leaveHead w d d' y inp.toList).S.map (·.val) = Moulin.setOf inp.toList from toFin_val lt]; exact (Has.append.1 p3).1) md md'
    (size_slice (by omega)) (size_slice (by omega)) (.inr ⟨rfl, y.name, y.key, rfl, by rw [sn, mn], rfl, mk⟩)
  rw [show [kindByte (leaveHead w d d' y inp.toList).kind, wByte (leaveHead w d d' y inp.toList), (leaveHead w d d' y inp.toList).S.length, 1] = [54, 0, m, 1] by
    rw [hm, ← s4]; exact congrArg (fun n => [54, 0, n, 1]) (List.length_map _)] at TS
  vc_call TS
  obtain ⟨w1, w2, w3⟩ := h_j_task
  vc_call (Sb.bound_spec O T (leaveHead w d d' y inp.toList) (some y.name) (comDescrOf W d' ek') _ (slice msg 10381 (10393 + 1568 * (W d').N - 10381)) _ nofun ew0 sro
    (by rw [size_slice (by omega)]; omega) w1 w2 w3)
  obtain ⟨_, w2, w3⟩ := h_j_bound
  obtain ⟨e4, op⟩ := leave_tail (o := o) (hd := splice hd 336 (slice msg 10368 13)) (tk := slice tk 0 l) h wl g c bmsg m0 mk mr bv hv
    (by rw [size_splice, v1]) (v2.splice bmsg.slice)
    ⟨(kp 1 (by omega)).trans a1, (kp 2 (by omega)).trans (a2.trans r3), (kp 3 (by omega)).trans (a3.trans (by omega)), (kp 4 (by omega)).trans (a4.trans (by omega)),
      (kp 5 (by omega)).trans a5, (kp 6 (by omega)).trans a6, (kp 7 (by omega)).trans (by omega), (kp 8 (by omega)).trans (a8.trans r6),
      (kp 9 (by omega)).trans a9, (kp 10 (by omega)).trans (a10.trans (pi.2 pm))⟩
    ⟨by rw [kp 11 (by omega), v3 11 (by omega), u4 11 (by omega), rd_zeros], by rw [kp 12 (by omega), v3 12 (by omega), u4 12 (by omega), rd_zeros]⟩
    p3 (mh ▸ Has.splice (by omega)) w3 (Nat.le_trans size_slice_le w2) rfl
  vc_call (open_spec O T hN W (setup W h) (d, i) (leaveHead w d d' y inp.toList) (some y.name) seed hedge (keyAt .leave ek ek') (some y) a b 0 10393
    (Lang.zeros a) (Lang.zeros b) (splice hd 336 (slice msg 10368 13)) (slice msg 1632 8736) (slice tk 0 l) msg priv coins _ rfl op rfl rfl bc)
  obtain ⟨z1, z2⟩ := h_j_open.acts (e := .leave) (by simp)
  obtain ⟨y1, y2, y3, -⟩ := h_j_open
  vc_step 1
  have ew : load64_r_3 = word hd 272 := h_load64.1.trans (le_slice_zero (Nat.le_refl _))
  have bl : load64_r_3 < 1099511627776 := by omega
  rw [← ew] at z1 z2
  vc
  · unfold Started
    rw [taskOf_leave, if_pos c, g.he, if_pos rfl, ← ew0]
    rw [e4] at z2
    dsimp only at z2 ⊢
    simp only [List.append_assoc, List.nil_append, List.cons_append] at z2 ⊢
    rw [hspot]
    split at z2
    · next z => rw [if_pos (by exact z)]; exact z2
    · next z => rw [if_neg (by exact z)]; exact z2
  all_goals first | omega | exact z1 | (rw [hspot]; exact z1)
theorem leave_gives {o : Ops} (T : Tied O o) (hN : Near O) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {file : Option File} {x : Bytes × Bytes} {inp coins : Bytes} (g : Given W d d' i .leave seed hedge ek ek' file x inp coins)
    (a b : Nat) : j_leavee.Gives O [Lang.zeros a, Lang.zeros b, inp.toArray, (ek i ++ x.1).toArray,
      (secretOf (keyGen seed).2 hedge ++ x.2).toArray, coins.toArray] (Started W h o d d' i .leave seed hedge ek ek' file a b inp coins) := by
  cases file with
  | none => exact absurd g.hg nofun
  | some y =>
    obtain rfl := Option.some.inj g.hg
    exact leave_core O T hN h inp.toArray _ _ coins.toArray g a b rfl rfl
end Threshold.JPf.Ora
