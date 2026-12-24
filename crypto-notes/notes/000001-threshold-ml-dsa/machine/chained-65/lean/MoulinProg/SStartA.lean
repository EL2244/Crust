import MoulinProg.SStartA0
/-! The task as bytes, the room, and the keys of a start. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle)

theorem grow {a b : Vec} {l : Bytes} {o : Nat} (h : Has a 0 l) (e : l.length = o) (s : o + b.size ≤ a.size) : Has (splice a o b) 0 (l ++ b.toList) :=
  has_append.2 ⟨h.keep size_splice fun k _ hk => rd_splice_out (by omega), by rw [Nat.zero_add, e]; exact Has.splice s⟩
theorem growZ {a : Vec} {l : Bytes} {o v : Nat} (h : Has a 0 l) (e : l.length = o) (s : o < a.size) (z : rd a o = v) : Has a 0 (l ++ [v]) :=
  has_append.2 ⟨h, has_iff.2 ⟨by simp; omega, fun k hk => by
    obtain rfl : k = 0 := by simpa using hk
    rw [Nat.zero_add, Nat.add_zero, e]; exact z⟩⟩
theorem growW {a : Vec} {l : Bytes} {o v : Nat} (h : Has a 0 l) (e : l.length = o) (s : o < a.size) : Has (wr a o v) 0 (l ++ [v]) :=
  growZ (h.keep size_wr fun k _ hk => rd_wr_ne (by omega)) e (by rw [size_wr]; exact s) (rd_wr_same s)
theorem has_nil (a : Vec) : Has a 0 [] := has_iff.2 ⟨Nat.zero_le _, nofun⟩
theorem keyBytes_pk (k : Key) : k.pk.length = 1952 ∧ k.pk = rhoBytes k.ρ ++ k.pk.drop 32 := by
  have lp : (rhoBytes k.ρ).length = 32 := by simp [rhoBytes, tab]
  refine ⟨(keyBytes_bytes k).2.2, ?_⟩
  rw [Key.pk_eq, List.drop_left' lp]
theorem word_put8 {a s : Vec} {o x : Nat} (h : s.toList = Moulin.le 8 x) (hx : x < 2 ^ 64) (ho : o + 8 ≤ a.size) : word (splice a o s) o = x := by
  have ss : s.size = 8 := (size_of_toList h).trans (length_le _ _)
  rw [word, ← le_slice_zero (n := 8) (Nat.le_refl _), slice_splice_same ss ho, h]
  simp only [Num.le, Moulin.le, tab]
  simp
  omega
theorem word_same8 {a b : Vec} {o : Nat} (h : ∀ k, o ≤ k → k < o + 8 → rd a k = rd b k) : word a o = word b o :=
  le_same fun k hk => by rw [getD_toList, getD_toList]; exact h _ (by omega) (by omega)
theorem sorted_le {l : List Place} (h : l.Pairwise (· < ·)) (lo hi : Nat) (b : ∀ j ∈ l, lo ≤ j.val ∧ j.val < hi) : l.length ≤ hi - lo := by
  induction l generalizing lo with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have := b a List.mem_cons_self
    have := ih h.of_cons (a.val + 1) fun j hj => ⟨List.rel_of_pairwise_cons h hj, (b j (List.mem_cons_of_mem _ hj)).2⟩
    rw [List.length_cons]; omega
theorem small_places {R : Par} (ok : R.Ok) : R.places.length ≤ 256 := by
  have s := sorted_le ok.S_sorted 0 128 fun j hj => ⟨Nat.zero_le _, ok.S_old j hj⟩
  rw [Par.places, List.length_append]
  by_cases k : R.kind = .reshare
  · have := sorted_le (ok.N_ok k).2.1 128 256 fun j hj => ⟨(ok.N_ok k).2.2.1 j hj, j.isLt⟩; omega
  · by_cases p : R.pk
    · have := sorted_le (ok.P_ok p).2.2.1 0 256 fun j _ => ⟨Nat.zero_le _, j.isLt⟩
      rwa [Par.places, List.length_append] at this
    · rw [ok.N_nil k p]; simp; omega
def wByte (t : E2E.Head) : Nat := if t.kind = .batch then t.w else 0
/-- The task without the hash of the description. -/
def front (hd : E2E.Head) (name : Option Y) : Bytes :=
  [kindByte hd.kind, hd.K, hd.kap, wByte hd] ++ Moulin.le 8 hd.desc ++ Moulin.le 8 hd.newDesc ++ hd.S.length :: hd.S.map (·.val) ++
    (name.map (1 :: bytesOf ·)).getD [0] ++ (hd.kh.map (1 :: encKey ·)).getD [0]
theorem task_batch {t : E2E.Head} (h : t.kind = .batch) (nm : Option Y) : front t nm = encTask t nm := by
  rw [encTask, if_pos h, if_pos h, List.append_nil, front, wByte, if_pos h]
theorem task_run {t : E2E.Head} (h : t.kind ≠ .batch) (nm : Option Y) : front t nm ++ Moulin.le 64 t.w = encTask t nm := by
  rw [encTask, if_neg h, if_neg h, front, wByte, if_neg h]
theorem task_spec (t : E2E.Head) (nm : Option Y) (tk hd d e name kt : Vec) (named : Nat) (hz : tk = Lang.zeros 4928) (hs : hd.size = 608)
    (b : Bnd hd 256) (ok : TaskOk t) (hm : t.S.length ≤ 128) (h5 : rd hd 5 = t.K ∧ rd hd 6 = t.kap) (hp : Has hd 16 (t.S.map (·.val)))
    (hd1 : d.toList = Moulin.le 8 t.desc) (hd2 : e.toList = Moulin.le 8 t.newDesc) (sn : name.size = 64) (sk : kt.size = 6560)
    (hn : (named = 0 ∧ nm = none ∧ t.kh = none) ∨ (named = 1 ∧ ∃ y k, nm = some y ∧ name.toList = bytesOf y ∧ t.kh = some k ∧ kt.toList = keyBytes k)) :
    j_task.Does O [kindByte t.kind, wByte t, t.S.length, named] [tk, hd, d, e, name, kt] fun r out => (out 0).size = 4928 ∧ r ≤ 4864 ∧
      (slice (out 0) 0 r).toList = front t nm := by
  have st : tk.size = 4928 := by rw [hz, size_zeros]
  have sd : d.size = 8 := (size_of_toList hd1).trans (length_le _ _)
  have se : e.size = 8 := (size_of_toList hd2).trans (length_le _ _)
  have kb : kindByte t.kind < 256 := by cases t.kind <;> decide
  have tw : wByte t < 256 := by
    have c := ok.2.2.1
    unfold wByte
    by_cases q : t.kind = .batch
    · rw [if_pos q] at c ⊢; exact c
    · rw [if_neg q]; decide
  have sp : (slice hd 16 t.S.length).toList = t.S.map (·.val) := by have := hp.slice; rwa [List.length_map] at this
  have ss : (slice hd 16 t.S.length).size = t.S.length := size_slice (by omega)
  have base := grow (b := slice hd 16 t.S.length) (o := 21) (growW (o := 20) (v := t.S.length) (grow (b := e) (o := 12) (grow (b := d) (o := 4)
    (growW (o := 3) (v := wByte t) (growW (o := 2) (v := rd hd 6) (growW (o := 1) (v := rd hd 5) (growW (o := 0) (v := kindByte t.kind) (has_nil tk) rfl (by omega))
    rfl (by simp [st])) rfl (by simp [st])) rfl (by simp [st])) rfl (by simp [st, sd])) (by simp [sd]) (by simp [st, se])) (by simp [sd, se]) (by simp [st]))
    (by simp [sd, se]) (by simp only [size_wr, size_splice, st, ss]; omega)
  generalize hB : splice (wr (splice (splice (wr (wr (wr (wr tk 0 (kindByte t.kind)) 1 (rd hd 5)) 2 (rd hd 6)) 3 (wByte t)) 4 d) 12 e) 20 t.S.length) 21
    (slice hd 16 t.S.length) = B at base
  have sB : B.size = 4928 := by rw [← hB]; simp only [size_wr, size_splice, st]
  have zB : ∀ k, 21 + t.S.length ≤ k → rd B k = 0 := fun k hk => by
    rw [← hB, rd_splice_out (by omega), rd_wr_ne (by omega), rd_splice_out (by omega), rd_splice_out (by omega), rd_wr_ne (by omega),
      rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), hz, rd_zeros]
  rw [sp, hd1, hd2, h5.1, h5.2] at base
  generalize hL : [] ++ [kindByte t.kind] ++ [t.K] ++ [t.kap] ++ [wByte t] ++ Moulin.le 8 t.desc ++ Moulin.le 8 t.newDesc ++ [t.S.length] ++ t.S.map (·.val) = L at base
  have lL : L.length = 21 + t.S.length := by rw [← hL]; simp [length_le]; omega
  have eL : front t nm = L ++ (nm.map (1 :: bytesOf ·)).getD [0] ++ (t.kh.map (1 :: encKey ·)).getD [0] := by rw [← hL]; simp [front]
  have fin : ∀ {A : Vec} {l : Nat} {X : Bytes}, Has A 0 X → X.length = l → X = front t nm → (slice A 0 l).toList = front t nm :=
    fun h e e' => by rw [← e, h.slice, e']
  vc_start
  vc
  vc_split
  · vc
    rw [hB]
    obtain ⟨c, _⟩ | ⟨_, y, k, rfl, hy, hk, hb⟩ := hn
    · omega
    have lk := ok.2.2.2.2.2.2 k hk
    have lp : (rhoBytes k.ρ).length = 32 := by simp [rhoBytes, tab]
    have l2 := (keyBytes_pk k).1
    have e1 : (slice kt 0 32).toList = rhoBytes k.ρ := by
      rw [toList_slice_zero, hb, keyBytes, (keyBytes_pk k).2, List.append_assoc, List.take_left' lp]
    have e2 : (slice kt 1952 4608).toList = encQ k.t := by
      rw [toList_slice, hb, keyBytes, List.drop_left' l2, List.take_of_length_le (by rw [length_encQ]; omega)]
    have ly : (bytesOf y).length = 64 := by simp [bytesOf]
    have s1 : (slice kt 0 32).size = 32 := size_slice (by omega)
    have s2 : (slice kt 1952 4608).size = 4608 := size_slice (by omega)
    have X := grow (b := slice kt 1952 4608) (o := 119 + t.S.length) (grow (b := slice kt 0 32) (o := 87 + t.S.length)
      (growW (o := 86 + t.S.length) (v := 1) (grow (b := name) (o := 22 + t.S.length) (growW (o := 21 + t.S.length) (v := 1) base lL (by omega))
      (by simp [lL]; omega) (by rw [size_wr]; omega)) (by simp [lL, sn]; omega) (by simp only [size_wr, size_splice]; omega))
      (by simp [lL, sn]; omega) (by simp only [size_wr, size_splice]; omega)) (by simp [lL, sn, s1]; omega) (by simp only [size_wr, size_splice]; omega)
    refine ⟨by simp only [size_wr, size_splice, sB], by omega, fin X (by simp [lL, sn, s1, s2]; omega) ?_⟩
    rw [eL, hk, e1, e2, hy]; simp [encKey]
  · vc
    rw [hB]
    obtain ⟨_, rfl, hk⟩ | ⟨c, _⟩ := hn
    · have X := growZ (o := 22 + t.S.length) (growZ base lL (by omega) (zB _ (by omega))) (by simp [lL]; omega) (by omega) (zB _ (by omega))
      exact ⟨sB, by omega, fin X (by simp [lL]; omega) (by rw [eL, hk]; rfl)⟩
    · omega
theorem outEnd_eq {R : Par} (ok : R.Ok) : (kindOf R = 1 → outEnd R = 55996) ∧ (kindOf R = 3 → outEnd R = 36864) ∧
    (kindOf R ≠ 1 → kindOf R ≠ 3 → outEnd R = 272000 + 38976 * R.K + 11520 * R.S.length) := by
  rcases e : R.kind with _ | _ | _
  · have a : outEnd R = 55996 := by simp [outEnd, kitAt, outP, outQ, e]
    have b : kindOf R = 1 := by simp [kindOf, e]
    exact ⟨fun _ => a, fun c => by omega, fun c => absurd b c⟩
  · have k := ok.K_ok e
    have b : kindOf R = 2 ∨ kindOf R = 4 := by simp only [kindOf, e]; split <;> simp
    have p : outP R = 2816 + 3464 * R.K := by simp only [outP, e]
    have q : outQ R = 2816 * R.K := by simp only [outQ, e]
    refine ⟨fun c => by omega, fun c => by omega, fun _ _ => ?_⟩
    rw [outEnd, if_pos e, extAt, kitAt, p, q, nExt, Par.T, nKit, nPh]
    omega
  · have a : outEnd R = 36864 := by simp [outEnd, kitAt, outP, outQ, e]
    have b : kindOf R = 3 := by simp [kindOf, e]
    exact ⟨fun c => by omega, fun _ => a, fun _ c => absurd b c⟩
theorem room_spec (U : Setup) (t : E2E.Head) (i : Place) (hd : Vec) (a b : Nat) (h : Params (U.par t) i hd) (ok : (U.par t).Ok) :
    j_room.Does O [a, b] [hd] fun r out => let R := U.par t
      Params R i (out 0) ∧ word (out 0) 272 = 219168 + eng.ep R ∧ word (out 0) 280 = outEnd R ∧
      word (out 0) 288 = word (out 0) 280 + eng.es R ∧ (∀ k, k < 272 ∨ 296 ≤ k → rd (out 0) k = rd hd k) ∧ r = bit (room eng U t a b) := by
  have sm := eng.small _ trivial ok
  have hs := h.size
  have bh := h.bnd
  have kd := h.par.1
  have kk := h.par.2.2.2.2.1
  have b5 := bh 5
  have b7 := bh 7
  have k7 := h.par.2.2.2.2.2.2.1
  have f : (rd hd 1 = 1 → outEnd (U.par t) = 55996) ∧ (rd hd 1 = 3 → outEnd (U.par t) = 36864) ∧
      (rd hd 1 ≠ 1 → rd hd 1 ≠ 3 → outEnd (U.par t) = 272000 + 38976 * rd hd 5 + 11520 * rd hd 7) := by
    rw [kd, kk, k7]
    exact outEnd_eq ok
  vc_start; vc
  vc_call (fun (res : Vec) (hr : res.size = 4) => eng.size_spec O (U.par t) i res hd trivial ok hr h)
  obtain ⟨_, r0, r1, r2⟩ := h_j_size
  vc
  vc_cut z = outEnd (U.par t) ∧ z < 2 ^ 30
  · vc_split
    · vc; have := f.1 hc; omega
    · vc_split
      · vc; have := f.2.2 (by omega) (by omega); omega
      · vc; have := f.2.1 (by omega); omega
  vc_call (fun (s : Vec) (x : Nat) => j_put64.spec O s x)
  vc_call (fun (s : Vec) (x : Nat) => j_put64.spec O s x)
  vc_call (fun (s : Vec) (x : Nat) => j_put64.spec O s x)
  vc
  have bb : ∀ {s : Vec} {x : Nat}, s.toList = Moulin.le 8 x → Bnd s 256 := fun e => Pf.bnd_of_bytes e (le_bytes 8 _)
  have keep : ∀ k, k < 272 ∨ 296 ≤ k → rd (splice (splice (splice hd 272 hd'_0) 280 hd'_1) 288 hd') k = rd hd k := fun k hk => by
    rw [rd_splice_out (by omega), rd_splice_out (by omega), rd_splice_out (by omega)]
  have w2 : word (splice (splice (splice hd 272 hd'_0) 280 hd'_1) 288 hd') 280 = z :=
    (word_same8 fun k _ _ => rd_splice_out (by omega)).trans (word_put8 h_j_put64_1 (by omega) (by rw [size_splice]; omega))
  have p := h.par
  refine ⟨⟨h.me, by simp only [size_splice, hs], ((bh.splice (bb h_j_put64_0)).splice (bb h_j_put64_1)).splice (bb h_j_put64), ?_,
    h.places.keep (by simp only [size_splice]) fun k _ hk => keep k ?_⟩, ?_, w2.trans hcut.1, ?_, keep, bit_congr ?_⟩
  · rw [keep 1 (by omega), keep 2 (by omega), keep 3 (by omega), keep 4 (by omega), keep 5 (by omega), keep 6 (by omega), keep 7 (by omega),
      keep 8 (by omega), keep 10 (by omega)]
    exact p
  · have : (U.par t).places.length = rd hd 7 + rd hd 8 := by rw [p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, Par.places, List.length_append]
    have := small_places ok
    rw [List.length_map] at hk
    omega
  · rw [← r0]
    exact (word_same8 fun k _ _ => by rw [rd_splice_out (by omega), rd_splice_out (by omega)]).trans (word_put8 h_j_put64_0 (by omega) (by omega))
  · rw [w2, ← r1]
    exact word_put8 h_j_put64 (by omega) (by simp only [size_splice]; omega)
  · unfold room
    dsimp only
    omega
def ekOff (lo hi j : Nat) : Nat := if 128 ≤ j then hi + 1184 * (j - 128) else lo + 1184 * j
theorem _root_.Threshold.JCode.j_ekat.spec (j lo hi : Nat) (h : j < 256 ∧ lo < 2 ^ 32 ∧ hi < 2 ^ 32) : j_ekat.Does O [j, lo, hi] [] fun r _ => r = ekOff lo hi j := by
  obtain ⟨h1, h2, h3⟩ := h
  vc_start; vc
  vc_split
  · vc; rw [ekOff, if_pos hc]; assumption
  · vc; rw [ekOff, if_neg hc]; assumption
/-- The keys of the places G stand in msg. -/
def EksAt (msg : Vec) (lo hi : Nat) (G : List Place) (eks : Place → Bytes) : Prop :=
  lo < 2 ^ 32 ∧ hi < 2 ^ 32 ∧ ∀ j ∈ G, (eks j).length = 1184 ∧ Has msg (ekOff lo hi j) (eks j)
theorem span_next {R : Par} {a k : Nat} (h : a + k < R.places.length) : span R a (k + 1) = span R a k ++ [R.places[a + k]] := by
  rw [span, span, List.take_succ, List.getElem?_drop, List.getElem?_eq_getElem h]; rfl
theorem span_mono {R : Par} {a k n : Nat} (h : k ≤ n) {j : Place} (m : j ∈ span R a k) : j ∈ span R a n :=
  (List.take_prefix_take_left h).subset m
theorem eks_spec {R : Par} {i : Place} (eks : Place → Bytes) (msg hd ft : Vec) (lo hi : Nat) (h : Params R i hd) (b : Bnd msg 256) (ht : ft.size = 2)
    (ha : rd ft 0 + rd ft 1 ≤ R.places.length ∧ R.places.length ≤ 256) (he : EksAt msg lo hi ((span R (rd ft 0) (rd ft 1)).filter (· ≠ i)) eks) :
    j_eks.Does O [lo, hi] [msg, hd, ft] fun r _ => r = bit (∀ j ∈ (span R (rd ft 0) (rd ft 1)).filter (· ≠ i), keyTaken (eks j) = true) := by
  obtain ⟨e1, e2, e3⟩ := he
  have hs := h.size
  have bh := h.bnd
  have me := h.par.2.1
  vc_start; vc
  vc_for ok = bit (∀ j ∈ (span R (rd ft 0) k).filter (· ≠ i), keyTaken (eks j) = true)
  · rw [bit_pos (by simp [span])]
  · have lt : rd ft 0 + k < R.places.length := by omega
    have pj := Params.at h lt
    rw [← Nat.add_assoc] at pj
    have sp := span_next lt
    generalize R.places[rd ft 0 + k] = J at pj sp
    have := bit_le (p := ∀ j ∈ (span R (rd ft 0) k).filter (· ≠ i), keyTaken (eks j) = true)
    vc_step 1
    vc_split
    · have ne : J ≠ i := fun c => hc (by rw [hj, pj, me, c])
      have m := e3 J (List.mem_filter.2 ⟨span_mono (show k + 1 ≤ _ by omega) (by rw [sp]; simp), by simpa using ne⟩)
      have jj : j = J.val := hj.trans pj
      have := J.isLt
      have m1 := m.2.1
      have m2 := m.2.slice
      rw [m.1, ← jj] at m1 m2
      vc
      have z : (slice msg e 1152 = Lang.zeros 1152) ↔ blankKey (eks J) = true := by
        rw [blankKey, decide_eq_true_iff, ← m2, ← h_j_ekat, ← toList_zeros, ← Array.toList_inj, toList_slice, toList_slice, List.take_take]; rfl
      have y : ok = bit ((∀ j ∈ (span R (rd ft 0) k).filter (· ≠ i), keyTaken (eks j) = true) ∧ keyTaken (eks J) = true) := by
        rw [hok, inv, h_kem_ok, h_same, bit_congr z, h_j_ekat, m2, ← bit_and', keyTaken, Nat.and_assoc]
        cases Kem.checkKey (eks J) <;> cases blankKey (eks J) <;> rfl
      rw [y, sp, List.filter_append, List.filter_cons_of_pos (by simpa using ne), List.filter_nil]
      exact bit_congr (by simp only [List.forall_mem_append, List.forall_mem_singleton])
    · vc
      have eq : J = i := Fin.ext (by omega)
      rw [sp, List.filter_append, List.filter_cons_of_neg (by simpa using eq), List.filter_nil, List.append_nil]
      assumption
  · vc
    assumption
end Threshold.JPf
