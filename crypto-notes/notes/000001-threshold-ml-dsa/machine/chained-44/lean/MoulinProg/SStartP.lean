import MoulinProg.SOpen
import MoulinProg.SAdm
/-! The start of a batch. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)
namespace Bat

theorem band {p q : Prop} [Decidable p] [Decidable q] : bit p &&& bit q = bit (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [bit, *]
theorem and_one_bit {p : Prop} [Decidable p] : bit p &&& 1 = bit p := by by_cases p <;> simp [bit, *]
/-- The tests of a batch task. -/
def BatchIs (c : Moulin.Com) (me : Nat) (l : Bytes) : Prop :=
  SetOk c l ∧ me ∈ setOf l ∧ l.drop (68 + (setOf l).length) = [] ∧ l.getD 64 0 = 32 ∧
    2 ≤ l.getD 65 0 ∧ 2 * (c.f + l.getD 65 0 - 1) + 1 ≤ (setOf l).length ∧ c.T ≤ l.getD 66 0 ∧ l.getD 66 0 ≤ (setOf l).length
def batchHead (d : Nat) (y : File) (l : Bytes) : E2E.Head := ⟨.batch, l.getD 64 0, d, toFin (setOf l), d, some y.key, l.getD 65 0, l.getD 66 0⟩
theorem taskOf_batch (me d d' : Nat) (c c' : Moulin.Com) (y : File) (l : Bytes) (w : Nat) : taskOf .batch me d d' c c' (some y) l w =
    if BatchIs c me l then some (batchHead d y l, some y.name) else none := by
  by_cases e : BatchIs c me l
  · rw [if_pos e]; exact if_pos e
  · rw [if_neg e]; exact if_neg e

/-- The process of an admitted batch. -/
theorem batch_opening {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d : Num} {i : Fin 128} {y : File} {l : Bytes} (bl : IsBytes l) (hi : i.val < (W d).N)
    (hy : FileOk W (d, i) y) (c : BatchIs (W d) i l) {P : SP} (hp : P.p = (d.val, i)) (ht : P.hd = batchHead d y l) (hn : P.name = some y.name)
    (he : P.i = oldId i) (hs : P.i ∈ ((setup W h).par P.hd).S → P.share = y.share) :
    Adm W (setup W h) P ∧ ((setup W h).par P.hd).places.map (·.val) = setOf l ∧ ((setup W h).par P.hd).f = (W d).f ∧
    ((setup W h).par P.hd).f' = (W d).f ∧ ((setup W h).par P.hd).S.length = l.getD 66 0 ∧
    ((setup W h).par P.hd).N.length = l.getD 67 0 - ((setup W h).par P.hd).S.length ∧
    ∀ j ∈ ((setup W h).par P.hd).places, j ≠ P.i → ∃ j' : Fin 128, j = oldId j' ∧ j'.val < (W d).N ∧ j' ≠ i := by
  obtain ⟨⟨s1, s2, s3, s4⟩, me, _, k, c⟩ := c
  obtain ⟨f1, f2, f3, f4, _⟩ := h d
  obtain ⟨g1, g2, g3⟩ := setup_f h d
  have lt : ∀ x ∈ setOf l, x < 128 := fun x hx => Nat.lt_of_lt_of_le (s2 x hx) f4
  have ln : (toFin (setOf l)).length = (setOf l).length := List.length_map _
  have by' : ∀ n, l.getD n 0 < 256 := fun n => by rw [← rd_toArray]; exact Bnd.toArray (by decide) bl n
  have sl := sorted_len s1 s2
  have H : PA.HeadOk (setup W h) P.hd := by
    rw [ht]
    refine ⟨toFin_sorted s1 lt, fun j hj => g2 ▸ s2 _ ((mem_toFin lt).1 hj), ?_, nofun, fun _ => ⟨k, show l.getD 65 0 ≠ 0 by omega, fun _ => ?_⟩, nofun⟩
    · show ((setup W h).com d).T ≤ (toFin (setOf l)).length; omega
    · show 2 ≤ l.getD 65 0 ∧ 2 * (((setup W h).com d).f + l.getD 65 0 - 1) + 1 ≤ (toFin (setOf l)).length ∧ ((setup W h).com d).T ≤ l.getD 66 0 ∧
        l.getD 66 0 ≤ (toFin (setOf l)).length
      omega
  have nr : P.hd.kind ≠ .reshare := by rw [ht]; exact nofun
  have pl := PA.places_old (setup W h) nr
  have lS := length_S (setup W h) P.hd
  have lW : P.hd.W.length = l.getD 66 0 := by
    rw [ht, show (batchHead d y l).W = (toFin (setOf l)).take (l.getD 66 0) from if_pos ⟨rfl, show l.getD 65 0 ≠ 0 by omega⟩, List.length_take]; omega
  refine ⟨adm_of h hp hi H ?_ (.inl ⟨nr, by rw [ht]; rfl, by rw [ht]; rfl, by rw [ht]; exact (mem_toFin lt).2 me, he⟩)
    (fun _ => ⟨by rw [hn]; rfl, by rw [ht]; rfl⟩) (fun e => by rw [ht] at e; cases e) fun _ m => hs m ▸ hy.share, ?_, ?_, ?_, lS.1.trans lW, ?_, fun j hj ne => ?_⟩
  · rw [ht]
    exact ⟨by' _, by' _, by' _, d.isLt, d.isLt, by show (toFin (setOf l)).length < 256; omega, fun k e => by cases e; exact hy.key⟩
  · rw [places_val, if_neg nr, List.append_nil, ht]; exact toFin_val lt
  · rw [ht]; exact g1
  · rw [ht]; exact g1
  · rw [lS.2, if_neg nr, lS.1, ← s4, ← ln, ht]; rfl
  · rw [pl, ht] at hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hj
    exact ⟨a, rfl, s2 _ ((mem_toFin lt).1 ha), fun e => ne (by rw [e, he])⟩

theorem batch_tail {o : Ops} {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {y : File} {x : Bytes × Bytes} {inp msg priv coins hd tk : Vec}
    (g : Given W d d' i .batch seed hedge ek ek' (some y) x inp.toList coins.toList) (c : BatchIs (W d) i inp.toList) (bm : Bnd msg 256)
    (m0 : Has msg 0 (ek i)) (mk : (slice msg 1248 4384).toList = keyBytes y.key) (bv : Bnd priv 256)
    (hv : priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ fileSec W (d, i) y) (sh : hd.size = 608) (bh : Bnd hd 256)
    (p1 : rd hd 1 = 4 ∧ rd hd 2 = i.val ∧ rd hd 3 = (W d).f ∧ rd hd 4 = (W d).f ∧ rd hd 5 = rd inp 64 ∧ rd hd 6 = rd inp 65 ∧
      rd hd 7 = rd inp 66 ∧ rd hd 8 = rd inp 67 - rd inp 66 ∧
      rd hd 9 = 1 ∧ rd hd 10 = (setOf inp.toList).idxOf i.val)
    (p2 : rd hd 11 = 0 ∧ rd hd 12 = 0) (p3 : Has hd 16 (setOf inp.toList)) (p4 : Has hd 336 (Moulin.head W (Fin.ofNat _ d.val) ++ [i.val]))
    (tk1 : tk.toList = encTask (batchHead d y inp.toList) (some y.name)) (tk2 : tk.size ≤ 3392) {r : RAns K × SP}
    (hr : r = hello o (setup W h) (d, i) (batchHead d y inp.toList) (some y.name) (num (coins.toList.drop 64)) (yAt coins.toList 0)
      (Kem.keyGen seed).1 (Kem.keyGen seed).2 hedge (keyAt .batch ek ek') (some y)) :
    r.2.i = oldId i ∧ Opening W (setup W h) r.2 seed hedge (keyAt .batch ek ek') (some y) hd (slice msg 1248 4384) tk msg priv 0 0 := by
  have hy := (g.hf y rfl).1
  have gd : ∀ n, inp.toList.getD n 0 = rd inp n := fun _ => getD_toList
  have e1 : r.2.p = (d.val, i) := by rw [hr]; rfl
  have e2 : r.2.hd = batchHead d y inp.toList := by rw [hr]; rfl
  have e3 : r.2.name = some y.name := by rw [hr]; rfl
  have nw : decide ((batchHead d y inp.toList).kind = .reshare ∧ (d.val, i).1 = (batchHead d y inp.toList).newDesc) = false :=
    decide_eq_false fun z => nomatch z.1
  have e4 : r.2.i = oldId i := by rw [hr]; simp only [hello, nw]; rfl
  have e5 : r.2.i ∈ ((setup W h).par r.2.hd).S → r.2.share = y.share := fun m => by
    rw [e4, e2] at m; rw [hr]; simp only [hello, nw]; exact if_pos m
  obtain ⟨ad, q1, q2, q3, q4, q5, q6⟩ := batch_opening h g.bi g.hi hy c e1 e2 e3 e4 e5
  have kp : keyPlaces ((setup W h).par r.2.hd) r.2.i = [] := by rw [e2]; rfl
  have kl := (keyBytes_bytes y.key).2.1 hy.key
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := p1
  rw [gd] at q4
  rw [q4, gd] at q5
  refine ⟨e4, ad, ⟨ad.me, sh, bh, ⟨?_, by rw [a2, e4]; rfl, a3.trans q2.symm, a4.trans q3.symm, by rw [a5, e2, ← gd]; rfl, by rw [a6, e2, ← gd]; rfl,
    a7.trans q4.symm, a8.trans q5.symm, by rw [a10, idxOf_val, q1, e4]; rfl⟩, q1.symm ▸ p3⟩, ⟨a9, p2⟩, by rw [e1]; exact p4,
    ⟨by rw [← length_toList', mk, kl], bm.slice, fun k e => by rw [e2] at e; cases e; exact mk⟩,
    ⟨by rw [e2, e3]; exact tk1, tk2, Pf.bnd_of_bytes tk1 (encTask_bytes (e2 ▸ ad.task) _)⟩, ⟨g.hs, g.hh⟩,
    ⟨bm, g.he ▸ m0, by decide, by decide, by rw [kp]; exact nofun⟩, ⟨bv, some y, by rw [e1]; exact hv, .inl rfl⟩,
    fun z e => by cases e; rw [e1]; exact hy, fun j hj ne _ => ⟨rfl, ?_⟩, fun _ _ => rfl⟩
  · rw [a1, e2]
    show _ = if inp.toList.getD 65 0 = 0 then 2 else 4
    have := c.2.2.2.2.1
    rw [if_neg (by omega)]
  · obtain ⟨j', b1, b2, b3⟩ := q6 j hj ne
    exact ⟨j', b1, by rw [e1, show (d.val, i).1 = d.val from rfl, comAt_val]; exact b2, by rw [e1]; exact b3⟩

set_option maxRecDepth 100000 in
theorem batch_core {o : Ops} (T : Tied O o) {W : Num → Moulin.Com} (h : ∀ d, (W d).Fit) {d d' : Num} {i : Fin 128} {seed hedge : Bytes}
    {ek ek' : Nat → Bytes} {y : File} {x : Bytes × Bytes} (inp msg priv coins : Vec)
    (g : Given W d d' i .batch seed hedge ek ek' (some y) x inp.toList coins.toList) (a b : Nat)
    (hmsg : msg.toList = ek i ++ filePub W (d, i) y) (hpriv : priv.toList = secretOf (Kem.keyGen seed).2 hedge ++ fileSec W (d, i) y) :
    j_batche.Gives O [Lang.zeros a, Lang.zeros b, inp, msg, priv, coins]
      (Started W h o d d' i .batch seed hedge ek ek' (some y) a b inp.toList coins.toList) := by
  obtain ⟨hy, hname⟩ := g.hf y rfl
  obtain ⟨f1, f2, f3, f4, _⟩ := h d
  have hi := g.hi
  have oe := g.h1 i hi
  have kb := keyBytes_bytes y.key
  have kl := kb.2.1 hy.key
  have em : msg.toList = ek i ++ (bytesOf y.name ++ (keyBytes y.key ++ (Moulin.le 8 d.val ++ [(W d).T, (W d).f, (W d).N, i.val]))) := by
    rw [hmsg, filePub, ofNat_val, head_eq, keyBytes]; simp only [List.append_assoc]; rfl
  have ny : (bytesOf y.name).length = 64 := by simp [bytesOf]
  have sm : msg.size = 5644 := by
    rw [← length_toList', em]; simp only [List.length_append, oe.1, ny, kl, length_le]; rfl
  have bmsg : Bnd msg 256 := Pf.bnd_of_bytes hmsg (bytes_app oe.2 (bytes_app (bytes_app (bytes_app (bytes_app (Pf.bytesOf_lt _)
    fun z hz => kb.1 z (List.mem_append_left _ hz)) (encQ_bytes _)) (head_bytes h _)) fun z hz => by rw [List.mem_singleton.1 hz]; omega))
  have all : Has msg 0 msg.toList := ⟨by simp, by rw [cut, List.drop_zero, List.take_length]⟩
  rw [em, Has.append, Has.append, Has.append, Has.append, oe.1, ny, kl, length_le] at all
  obtain ⟨m0, m1, m2, m3, m4⟩ := all
  have r0 : rd msg 5640 = (W d).T := m4.get (k := 0) (by simp)
  have r1 : rd msg 5641 = (W d).f := m4.get (k := 1) (by simp)
  have r2 : rd msg 5642 = (W d).N := m4.get (k := 2) (by simp)
  have r3 : rd msg 5643 = i.val := m4.get (k := 3) (by simp)
  have mh : (slice msg 5632 12).toList = Moulin.head W (Fin.ofNat _ d.val) ++ [i.val] := by
    have := (Has.append.2 ⟨m3, by rw [length_le]; exact m4⟩).slice
    rw [ofNat_val, head_eq, List.append_assoc]
    rwa [List.length_append, length_le] at this
  have md : (slice msg 5632 8).toList = Moulin.le 8 d.val := by have := m3.slice; rwa [length_le] at this
  have mk : (slice msg 1248 4384).toList = keyBytes y.key := by have := m2.slice; rwa [kl] at this
  have mn : (slice msg 1184 64).toList = bytesOf y.name := by have := m1.slice; rwa [ny] at this
  have dk := Kem.length_dk g.hs.1
  have fs := fileSec_bytes hy
  have sv : priv.size = 22304 := by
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
  have q8 : rd msg (5632 + 8) = (W d).T := r0
  have q9 : rd msg (5632 + 9) = (W d).f := r1
  have q10 : rd msg (5632 + 10) = (W d).N := r2
  by_cases s0 : SetIs inp.toList (W d).T (W d).N 0
  rotate_left
  · have z : ∀ u v, v = bit (SetIs inp.toList (rd msg 5640) (rd msg 5642) 0) → u &&& v = 0 := fun u v e => by
      rw [e, r0, r2, bit_neg s0, Nat.and_zero]
    vc_start
    vc
    · omega
    · exact no fun c => s0 (si.2 ⟨c.1, by rw [c.2.2.1]; rfl⟩)
    all_goals first | exact absurd (z _ _ h_j_set) hc | exact absurd (z _ _ h_j_set) hc_1
  obtain ⟨so, sd⟩ := si.1 s0
  have t2 := s0.2.1
  rw [length_toList', gd] at t2
  have sl := sorted_len so.1 so.2.1
  have s4 := so.2.2.2
  rw [gd] at s4
  have nd : ∀ m, m = rd inp 67 → ((slice inp 68 m).toList ++ List.map (fun x => 128 + x) (List.range 0)).Nodup := fun m e => by
    rw [es m e, List.range_zero, List.map_nil, List.append_nil]; exact so.1.imp fun h => Nat.ne_of_lt h
  have sn : slice inp 0 64 = slice msg 1184 64 := Array.toList_inj.1 (by rw [toList_slice_zero, mn, hname])
  vc_start
  vc
  · omega
  · rw [h_j_comok, h_j_set, r0, r2, bit_pos s0, bit_pos (by omega)] at hc
    exact absurd hc (by decide)
  all_goals try exact nd m hm
  all_goals
    rw [es m hm, List.range_zero, List.map_nil, List.append_nil, r3] at h_j_partySlot
    obtain ⟨u1, u2, u3, u4, u5⟩ := h_j_partySlot
    have pi : (i.val ∈ Moulin.setOf inp.toList ↔ pos < 256) ∧ (pos < 256 → pos = (Moulin.setOf inp.toList).idxOf i.val) := by
      rw [u5]; split
      · next c => have := List.idxOf_lt_length_of_mem c; exact ⟨⟨fun _ => by omega, fun _ => c⟩, fun _ => rfl⟩
      · next c => exact ⟨⟨fun z => absurd z c, fun z => absurd z (by decide)⟩, fun z => absurd z (by decide)⟩
    have bi' : BatchIs (W d) i inp.toList ↔ (pos < 256 ∧ k = 32) ∧ 2 ≤ kap ∧ 2 * ((W d).f + kap - 1) + 1 ≤ m ∧ (W d).T ≤ w ∧ w ≤ m := by
      unfold BatchIs
      rw [gd, gd, gd, s4, ← hk, ← hkap, ← hw, ← hm, pi.1]
      exact ⟨fun c => ⟨⟨c.2.1, c.2.2.2.1⟩, c.2.2.2.2⟩, fun c => ⟨so, c.1.1, List.eq_nil_of_length_eq_zero (by rw [hm, ← s4]; exact sd), c.1.2, c.2⟩⟩
    have ck : ok = bit (BatchIs (W d) i inp.toList) := by
      rw [hok, hok_0, h_same, bit_pos sn, and_one_bit]
      simp only [band]
      exact bit_congr (by rw [bi', r0, r1]; omega)
  · exact no fun c => by rw [bit_pos c] at ck; omega
  all_goals obtain ⟨⟨c1, c2⟩, c3⟩ := bi'.1 (Classical.byContradiction fun c => hc (ck.trans (bit_neg c)))
  rotate_left
  · exact c3.2.2.2
  · exact u2
  · omega
  have c := bi'.2 ⟨⟨c1, c2⟩, c3⟩
  have c4 : w ≤ m ∧ k < 256 := ⟨c3.2.2.2, by omega⟩
  obtain ⟨v1, v2, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, v3⟩ := h_j_params
  have s12 : (slice msg 5632 12).size = 12 := size_slice (by omega)
  have kp : ∀ k, k < 336 → rd (splice hd 336 (slice msg 5632 12)) k = rd hd k := fun k hk => rd_splice_out (by omega)
  have p3 : Has (splice hd 336 (slice msg 5632 12)) 16 (Moulin.setOf inp.toList) :=
    u3.keep (by rw [size_splice, v1, u1]) fun k h1 h2 => (kp k (by omega)).trans (v3 k (by omega))
  have lt : ∀ x ∈ Moulin.setOf inp.toList, x < 128 := fun x hx => Nat.lt_of_lt_of_le (so.2.1 x hx) f4
  have tko : TaskOk (batchHead d y inp.toList) :=
    ⟨by show inp.toList.getD 64 0 < 256; rw [gd]; omega, by show inp.toList.getD 65 0 < 256; rw [gd]; omega,
      by show inp.toList.getD 66 0 < 256; rw [gd]; omega, d.isLt, d.isLt, lt_of_eq_of_lt (List.length_map _) (by omega), fun k e => by cases e; exact hy.key⟩
  have TS := task_spec O (batchHead d y inp.toList) (some y.name) (Lang.zeros 3392) (splice hd 336 (slice msg 5632 12)) (slice msg 5632 8)
    (slice msg 5632 8) (slice inp 0 64) (slice msg 1248 4384) 1 rfl (by rw [size_splice, v1]) (v2.splice bmsg.slice) tko
    (le_of_eq_of_le (List.length_map _) (by omega)) ⟨(kp 5 (by omega)).trans (a5.trans (hk.trans (gd _).symm)), (kp 6 (by omega)).trans (a6.trans (hkap.trans (gd _).symm))⟩
    (by rw [show (batchHead d y inp.toList).S.map (·.val) = Moulin.setOf inp.toList from toFin_val lt]; exact p3) md md
    (size_slice (by omega)) (size_slice (by omega)) (.inr ⟨rfl, y.name, y.key, rfl, by rw [sn, mn], rfl, mk⟩)
  rw [show [kindByte (batchHead d y inp.toList).kind, wByte (batchHead d y inp.toList), (batchHead d y inp.toList).S.length, 1] = [16, w, m, 1] by
    rw [hm, hw, ← s4, ← gd]; exact congrArg (fun n => [16, inp.toList.getD 66 0, n, 1]) (List.length_map _)] at TS
  vc_call TS
  obtain ⟨_, w2, w3⟩ := h_j_task
  rw [task_batch rfl] at w3
  obtain ⟨e4, op⟩ := batch_tail (o := o) (hd := splice hd 336 (slice msg 5632 12)) (tk := slice tk 0 l) h g c bmsg m0 mk bv hpriv
    (by rw [size_splice, v1]) (v2.splice bmsg.slice)
    ⟨(kp 1 (by omega)).trans a1, (kp 2 (by omega)).trans (a2.trans r3), (kp 3 (by omega)).trans (a3.trans r1), (kp 4 (by omega)).trans (a4.trans r1),
      (kp 5 (by omega)).trans (a5.trans hk), (kp 6 (by omega)).trans (a6.trans hkap), (kp 7 (by omega)).trans (a7.trans hw),
      (kp 8 (by omega)).trans (by rw [a8, ← hm, ← hw]), (kp 9 (by omega)).trans a9, (kp 10 (by omega)).trans (a10.trans (pi.2 c1))⟩
    ⟨by rw [kp 11 (by omega), v3 11 (by omega), u4 11 (by omega), rd_zeros], by rw [kp 12 (by omega), v3 12 (by omega), u4 12 (by omega), rd_zeros]⟩
    p3 (mh ▸ Has.splice (by omega)) w3 (Nat.le_trans size_slice_le (by omega)) rfl
  vc_call (open_spec O T W (setup W h) (d, i) (batchHead d y inp.toList) (some y.name) seed hedge (keyAt .batch ek ek') (some y) a b 0 0
    (Lang.zeros a) (Lang.zeros b) (splice hd 336 (slice msg 5632 12)) (slice msg 1248 4384) (slice tk 0 l) msg priv coins _ rfl op rfl rfl bc)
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
