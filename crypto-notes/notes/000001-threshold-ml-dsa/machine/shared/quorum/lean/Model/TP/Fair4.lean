import Model.TP.Fair3
namespace E2E.SK.P
open MM Classical Skel E2E.RO
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {U : Setup} {h : BH K} {s : RWorld K} {P : RProc K} {cap : Caps} {E : Env}

def Up (m : Prop) (U : Setup) (P : RProc K) (h : BH K) (u : Option (Y × Y × (Id → Nat) × List (Id × Nat))) : Prop :=
  ∀ rid th pk rk, u = some (rid, th, pk, rk) → (∀ j ∈ (U.par P.hd).places, j ≠ P.i → Kd m h (pk j) .pair) ∧ rk.length ≤ 255 ∧
    ∀ x ∈ rk, Kd m h x.2 .run
theorem fb_keysUp (p : PInv m U h P) {ns cts rc L} (hL : P.cts.length ≤ L) (hl : L ≤ 255) :
    FB cd U m md (Up m U P) (keysUp U cap s P ns cts rc) h L 0 1300 := by
  have sh := p.shape
  unfold keysUp
  refine FB.bind (FB.each' (L := 256) (e := 0) (c := 0) (g := 1) (by rw [List.length_map]; exact sh.places_len)
    fun _ _ y _ => fb_note y) fun h1 _ e1 _ => (fb_ro _).bind fun h2' z e2' _ =>
    fb_ite (fun _ _ _ _ _ e => nomatch e) fun _ => (fb_hashP _).bind fun h2 rid e2 _ =>
    fb_ite (fun _ => FB.fail) fun _ => (fb_hashP _).bind fun h3 th e3 _ => (fb_hashP _).bind fun h4 tk e4 _ => ?_
  have x4 : Ext h h4 := (((e1.trans e2').trans e2).trans e3).trans e4
  refine FB.bind (FB.each (Q := fun (x : Id × K.CT × Nat) h' (y : Id × Nat) => y.1 = x.1 ∧ Kd m h' y.2 .pair) (L := L)
    (e := 1) (c := 0) (g := 3) (fun _ _ _ _ a e => ⟨a.1, a.2.ext e⟩) hL fun h5 e5 x hx => ?_) fun h5 new e5 N => ?_
  · refine FB.bind (e := 0) (c := 0) (g := 1) (fb_getH (q := .dec P.p (cts x.1)) fun _ => trivial) fun h6 b e6 B => ?_
    refine FB.mono (e := 1) (c := 0) (g := 2) (FB.map (fb_getH (q := .pair _ _ _ _ _ _ _) fun hm => ?_)
      fun _ _ _ z => ⟨rfl, z.1.kd rfl⟩) fun _ => by omega
    have x6 := (x4.trans e5).trans e6
    obtain ⟨q, hq⟩ := (p.own x hx).2
    refine ⟨(p.cts.2.1 x hx).symm, (p.own x hx).1.ext x6 hm, B.1.kd rfl hm, ⟨q, ?_⟩, P.p, ?_⟩
    · split <;> exact x6.mem hq
    · split <;> exact B.2
  have x5 := x4.trans e5
  have pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i →
      Kd m h5 (((new.find? fun x => x.1 = j).map (·.2)).getD (P.pk j)) .pair := fun j hj ne => by
    cases e : new.find? fun x => x.1 = j with
    | some y => obtain ⟨_, _, z⟩ := N.2.1 y (List.mem_of_find?_eq_some e); exact z.2
    | none =>
      refine (p.pk j hj ne (.inr fun c => ?_)).ext x5
      obtain ⟨x, hx, ex⟩ := p.cts.2.2 j c
      obtain ⟨y, hy, z⟩ := N.2.2 x hx
      exact List.find?_eq_none.1 e y hy (decide_eq_true (z.1.trans ex))
  refine (FB.map (FB.each (Q := fun (_ : Id) h' (y : Id × Nat) => Kd m h' y.2 .run) (L := 255) (e := 0) (c := 0) (g := 1)
    (fun _ _ _ _ a e => a.ext e) sh.partners.1 fun h6 e6 j hj => ?_) fun h6 rk e6 R => ?_).mono fun _ => by omega
  · exact FB.map (fb_derive ((pk j (sh.partners.2 j hj).1 (sh.partners.2 j hj).2).ext e6) rfl) fun _ _ _ z => z
  · intro _ _ _ _ e; cases e
    exact ⟨fun j hj ne => (pk j hj ne).ext e6, R.1 ▸ sh.partners.1, fun x hx => let ⟨_, _, z⟩ := R.2.1 x hx; z⟩
theorem fb_binds (p : PInv m U h P) {rid th} {rk : List (Id × Nat)} (rl : rk.length ≤ 255) (rr : ∀ x ∈ rk, Kd m h x.2 .run) :
    FB cd U m md (fun h' b => b.1.length ≤ 64 ∧ (∀ x ∈ b.1, Kd m h' x .seed) ∧
      (P.hd.kind = .batch → P.i ∈ (U.par P.hd).D → b.1.length = nPairs (U.par P.hd))) (binds U P rid th rk) h 0 0 383 := by
  have k := (pairs_le (R := U.par P.hd) p.shape.K).2
  unfold binds
  generalize e : (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []) = l
  have l1 : l.length ≤ 64 := by rw [← e]; split <;> simp <;> omega
  refine FB.bind (FB.each (Q := fun (_ : Nat) h' (y : Nat) => Kd m h' y .seed) (L := 64) (e := 0) (c := 0) (g := 1)
    (fun _ _ _ _ a e => a.ext e) l1 fun h1 e1 c _ => fb_derive (p.sv.ext e1) rfl) fun h1 seeds e1 S => ?_
  have sd : ∀ x ∈ seeds, Kd m h1 x .seed := fun x hx => let ⟨_, _, z⟩ := S.2.1 x hx; z
  refine FB.bind (FB.each' (L := 64) (e := 0) (c := 0) (g := 1) (by rw [List.length_zipIdx, S.1]; exact l1) fun h2 e2 c hc =>
    (fb_eval ((sd c.1 (List.fst_mem_of_mem_zipIdx hc)).ext e2) rfl).map fun _ _ _ _ => trivial) fun h2 _ e2 _ => ?_
  refine FB.map (FB.each' (L := 255) (e := 0) (c := 0) (g := 1) (by split; exact rl; exact Nat.zero_le _) fun h3 e3 x hx =>
    (fb_eval ((rr x (by split at hx; exact hx; cases hx)).ext ((e1.trans e2).trans e3)) rfl).map fun _ _ _ _ => trivial)
    fun h3 _ e3 _ => ⟨S.1 ▸ l1, fun x hx => (sd x hx).ext (e2.trans e3), fun a b => ?_⟩
  show seeds.length = _
  rw [S.1, ← e, if_pos ⟨a, b⟩, List.length_range]
attribute [local irreducible] Par.step Par.send keysUp binds fetch in
theorem ok_first (w : WInv m U h s) (p : PInv m U h P) {n ns cts rc L} (hL : P.cts.length ≤ L) (hl : L ≤ 255) :
    OK cd U m md (rfirst U cap s n P ns cts rc) h L 0 30000 := by
  have sh := p.shape
  unfold rfirst
  refine (fb_keysUp p hL hl).bind fun h1 u e1 Z => ?_
  match u, Z with
  | none, _ => exact ok_refuse (w.ext e1) (p.ext e1)
  | some (rid, th, pk, rk), Z =>
    obtain ⟨kp, rl, rr⟩ := Z _ _ _ _ rfl
    refine (fb_binds (p.ext e1) rl rr).bind fun h2 b e2 B =>
      (fb_fetch rl sh.S_len (fun x hx => (rr x hx).ext e2) fun j hj ne => (kp j (S_sub _ hj) ne).ext e2).bind fun h3 known e3 _ => ?_
    have x3 := (e1.trans e2).trans e3
    have q := p.ext x3
    dsimp only
    split
    · refine (w.ext x3).put ?_ rfl rfl rfl
      exact ⟨sh, q.cts, q.own, q.sv, fun j hj ne _ => (kp j hj ne).ext (e2.trans e3), fun _ => rfl, fun _ z => absurd rfl z, .inl rfl,
        ⟨rl, fun x hx => (rr x hx).ext (e2.trans e3)⟩, ⟨B.1, fun x hx => (B.2.1 x hx).ext e3, fun _ => B.2.2⟩, ⟨q.psk.1, q.psk.2.1, fun _ => rfl⟩, q.bat⟩
    · exact FB.fail

theorem fb_newOm (p : PInv m U h P) {rid th r wd} : FB cd U m md (fun _ _ => True) (newOm P rid th r wd) h 0 0 64 := by
  unfold newOm
  refine fb_ite (fun _ => ?_) fun _ => ?_
  · exact (fb_derive p.sv rfl).bind fun _ wk _ z => ((fb_eval z rfl).map fun _ _ _ _ => trivial).mono fun _ => by omega
  · split
    · exact fb_ite (fun _ => FB.map (FB.each' (L := 64) (e := 0) (c := 0) (g := 1) (by rw [List.length_zipIdx]; exact p.seeds.1)
        fun _ e c hc => fb_eval ((p.seeds.2.1 c.1 (List.fst_mem_of_mem_zipIdx hc)).ext e) rfl) fun _ _ _ _ => trivial) fun _ => trivial
    · trivial
theorem fb_innerWord {R rid r wd} : FB cd U m md (fun _ _ => True) (innerWord R P rid r wd) h 0 0 1 := by
  unfold innerWord
  split
  · exact fb_ite (fun _ => (fb_ro _).map fun _ _ _ _ => trivial) fun _ => trivial
  · trivial
theorem audited_spec (a : Live m U h s P) (v key tr tr') :
    (audited (U.par P.hd) P ((alone (U.par P.hd) P.i).send v key P.i tr) tr').length ≤ 400 ∧
    ∀ k ∈ audited (U.par P.hd) P ((alone (U.par P.hd) P.i).send v key P.i tr) tr', Kd m h k .seed := by
  unfold audited
  split
  · exact ⟨Nat.zero_le _, fun _ x => nomatch x⟩
  · next ne =>
    have c := send_seeds _ _ _ _ _ ne
    have d := aud_spec (U.par P.hd) (tr'.map Reply.com)
    have l := a.p.seeds.2.2 a.r c.1 c.2
    have k := (pairs_le (R := U.par P.hd) a.p.shape.K).1
    refine ⟨by rw [List.length_map]; omega, fun x hx => ?_⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have lt : u < P.seeds.length := l ▸ d.2 u hu
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    exact a.p.seeds.2.1 _ (List.getElem_mem lt)
theorem fb_runChecks (a : Live m U h s P) {r x} : FB cd U m md (fun _ _ => True) (runChecks (U.par P.hd) P r x) h 0 255 255 := by
  unfold runChecks
  split
  · next nm snd rcv len e =>
    refine fb_ite (fun _ => ?_) fun _ => trivial
    rcases (lst_cases e).1 with c | c <;> rw [c]
    · exact fb_checks a.p.shape.others_len fun j hj ne => a.pk hj ne
    · exact fb_checks (Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans a.p.shape.S_len (by omega)))
        fun j hj ne => a.pk (S_sub _ hj) ne
  · trivial

attribute [local irreducible] Par.step Par.send Par.newTags audited in
theorem ok_run (a : Live m U h s P) {n rid x sum rc} : OK cd U m md (rrun U cap E s n P rid x sum rc) h 0 255 3003 := by
  unfold rrun
  refine fb_ite (fun _ => a.w) fun _ => ok_receive (c := 255) (g := 3000) a fun h0 e0 c th =>
    fb_ite (fun _ => ok_refuse (a.w.ext e0) (a.p.ext e0)) fun _ =>
    (fb_newOm (a.p.ext e0)).bind fun h1 ω e1 _ => fb_innerWord.bind fun h1' wd e1' _ =>
    (fb_runChecks (a.ext ((e0.trans e1).trans e1'))).bind fun h2 ok e2 _ => ?_
  have b := a.ext (((e0.trans e1).trans e1').trans e2)
  dsimp only
  split
  · next y e =>
    obtain ⟨J, v, key, tr, ne, z1, z2⟩ := (step_reply _ _ _ _ _).1 y e
    have t := newTags_spec (alone (U.par P.hd) P.i) J P.i tr y
    have l : msz y ≤ 2600000 := z1 ▸ send_le (b.p.shape.small.alone P.i) v key P.i ne
    rw [z2, List.length_append, Nat.add_sub_cancel, List.take_left' rfl]
    refine FB.bind (fb_mkTags (L := 256) ?_ fun g hg => ?_) fun h5 tg e5 T => ?_
    · rw [List.length_map]; exact Nat.le_trans t.1 b.p.shape.places_len
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
      exact b.pk (t.2 g' hg').1 (t.2 g' hg').2
    · refine FB.mono (e := 0) (c := 0) (g := 1423) (ok_emit ?_ (inner_le (y := { y with seeds := [] }) l T) ?_ ?_ (Nat.le_refl _)) fun _ => by omega
      · exact (b.ext e5).same sameP
      · rw [z1]; exact (audited_spec (b.ext e5) _ _ _ _).1
      · rw [z1]; exact (audited_spec (b.ext e5) _ _ _ _).2
  · next o cs f e =>
    have k := (step_reply _ _ _ _ _).2 o cs f e
    exact ok_passed (b.same sameP) (by exact k.1) k.2
  · exact wputP b
  · exact wputP b

theorem mem_parties {c : Cmt} {i : Fin 128} (h : i.val < c.N) : i ∈ c.parties :=
  List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true h⟩
theorem new_not_old {hd : Head} (j : Fin 128) : newId j ∉ (U.par hd).S := fun c => by
  obtain ⟨a, _, e⟩ := List.mem_map.1 (S_old U hd c)
  have : (oldId a).val = (newId j).val := by rw [e]
  simp only [newId, oldId] at this; omega
abbrev placeOf (p : Party) (hd : Head) : Id := if decide (hd.kind = .reshare ∧ p.1 = hd.newDesc) then newId p.2 else oldId p.2
theorem place_new {p : Party} {hd : Head} (c : hd.kind = .reshare ∧ p.1 = hd.newDesc) : placeOf p hd = newId p.2 :=
  if_pos (decide_eq_true c)
theorem place_old {p : Party} {hd : Head} (c : ¬ (hd.kind = .reshare ∧ p.1 = hd.newDesc)) : placeOf p hd = oldId p.2 :=
  if_neg fun x => c (of_decide_eq_true x)
theorem loads_spec {p hd name} (l : (rloads s p hd name).isSome) :
    p.1 = hd.desc ∧ p.2 ∈ hd.S ∧ ∃ d ∈ s.disk p, rloads s p hd name = some d := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 l
  have e' := e
  unfold rloads at e'
  split at e'
  · next c => exact ⟨c.1, c.2, d, List.mem_of_find?_eq_some e', e⟩
  · cases e'
theorem admit_spec (w : WInv m U h s) {p hd name} (hp : p.2.val < (U.com p.1).N) (A : RAdmit U s p hd name) :
    Shape U p hd (placeOf p hd) ∧ ∀ j ∈ (U.par hd).places, j ≠ placeOf p hd → j ∉ keyPlaces (U.par hd) (placeOf p hd) →
      Kd m h ((((if hd.kind = .keygen then none else rloads s p hd name).map (·.pk)).getD fun _ => 0) j) .pair := by
  obtain ⟨a1, a2, ⟨a3, -, -⟩, a4⟩ := A
  have load : (rloads s p hd name).isSome → hd.kind ≠ .keygen → placeOf p hd = oldId p.2 → ∀ j ∈ hd.S.map oldId, j ≠ placeOf p hd →
      Kd m h ((((if hd.kind = .keygen then none else rloads s p hd name).map (·.pk)).getD fun _ => 0) j) .pair := by
    intro l nk e j hj ne
    obtain ⟨l1, _, d, l2, l3⟩ := loads_spec l
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    rw [e] at ne
    rw [if_neg nk, l3]
    exact w.disk p d l2 j' (mem_parties (l1 ▸ a2 j' hj')) fun x => ne (x ▸ rfl)
  have inS : (rloads s p hd name).isSome → oldId p.2 ∈ hd.S.map oldId := fun l => List.mem_map_of_mem (loads_spec l).2.1
  have ks : hd.kind = .keygen ∨ hd.kind = .batch ∨ hd.kind = .reshare := by cases hd.kind <;> simp
  rcases ks with k | k | k <;> rw [k] at a4
  · have e : placeOf p hd = oldId p.2 := place_old fun x => by rw [k] at x; cases x.1
    have nb : hd.kind ≠ .batch := by rw [k]; exact fun x => nomatch x
    have nr : hd.kind ≠ .reshare := by rw [k]; exact fun x => nomatch x
    refine ⟨⟨sorted_len a1, W_eq nb ▸ a3, a1, by have := a4.2.2.1; omega, fun x => absurd x nb,
      e ▸ places_old U nr ▸ List.mem_map_of_mem ?_, fun _ => ⟨a4.1, a4.2.1, e⟩, fun x => absurd x nr⟩, fun j hj ne c => absurd ?_ c⟩
    · rw [a4.2.1, ← a4.1]; exact mem_parties hp
    · unfold keyPlaces; rw [show (U.par hd).kind = .keygen from k]
      rw [places_old U nr, ← S_eq U nb] at hj
      exact List.mem_filter.2 ⟨hj, decide_eq_true ne⟩
  · have e : placeOf p hd = oldId p.2 := place_old fun x => by rw [k] at x; cases x.1
    have nr : hd.kind ≠ .reshare := by rw [k]; exact fun x => nomatch x
    refine ⟨⟨sorted_len a1, ?_, a1, ?_, fun _ => a4.2.1, e ▸ places_old U nr ▸ inS a4.1, fun x => (by rw [k] at x; cases x),
      fun x => absurd x nr⟩, fun j hj ne _ => ?_⟩
    · unfold Head.W; split
      · next c => have := (a4.2.2.2 c.2).2.2; rw [List.length_take]; omega
      · exact a3
    · have := a4.2.1; omega
    · exact load a4.1 (by rw [k]; exact fun x => nomatch x) e j (places_old U nr ▸ hj) ne
  · have nb : hd.kind ≠ .batch := by rw [k]; exact fun x => nomatch x
    by_cases c : p.1 = hd.newDesc
    · have e : placeOf p hd = newId p.2 := place_new ⟨k, c⟩
      refine ⟨⟨sorted_len a1, W_eq nb ▸ a3, a1, by have := a4.1; omega, fun x => absurd x nb, e ▸ N_sub _ ?_,
        fun x => (by rw [k] at x; cases x), fun _ _ => ⟨c, e⟩⟩, fun j hj ne z => absurd ?_ z⟩
      · rw [show (U.par hd).N = _ from if_pos k, ← c]; exact List.mem_map_of_mem (mem_parties hp)
      · unfold keyPlaces; rw [show (U.par hd).kind = .reshare from k]
        show j ∈ (ite _ _ _ : List Id)
        rw [if_neg (e ▸ new_not_old p.2)]
        exact List.mem_filter.2 ⟨hj, decide_eq_true ne⟩
    · have e : placeOf p hd = oldId p.2 := place_old fun x => c x.2
      have l : (rloads s p hd name).isSome := a4.2.2.resolve_right fun x => c x.1
      have iS : oldId p.2 ∈ (U.par hd).S := S_eq U nb ▸ inS l
      refine ⟨⟨sorted_len a1, W_eq nb ▸ a3, a1, by have := a4.1; omega, fun x => absurd x nb, e ▸ S_sub _ iS,
        fun x => (by rw [k] at x; cases x), fun _ x => absurd (e ▸ iS) x⟩, fun j hj ne z => ?_⟩
      refine load l (by rw [k]; exact fun x => nomatch x) e j (S_old U hd ((List.mem_append.1 hj).resolve_right fun x => z ?_)) ne
      unfold keyPlaces; rw [show (U.par hd).kind = .reshare from k]
      show j ∈ (ite _ _ _ : List Id)
      rw [if_pos (e ▸ iS)]; exact x

theorem ok_hello (w : WInv m U h s) {p hd name per seed} (hp : p.2.val < (U.com p.1).N) (A : RAdmit U s p hd name) :
    OK cd U m md (rhello U s p hd name per seed) h 0 0 1000 := by
  obtain ⟨sh, pk⟩ := admit_spec w hp A
  unfold rhello
  refine (fb_getEk p).bind fun h1 ek e1 _ => FB.bind (e := 0) (c := 0) (g := 1) (fb_getH (q := .hedge p) fun _ => trivial)
    fun h2 h0 e2 H => (fb_derive (H.1.kd rfl) rfl).bind fun h4 dr e4 D => (fb_derive D rfl).bind fun h6 sv e6 V => ?_
  refine FB.bind (FB.each (Q := fun (j : Id) h' (y : Id × K.CT × Nat) => y.1 = j ∧ Kd m h' y.2.2 .out ∧ ∃ q : BQ K, (q, BA.ct y.2.1 y.2.2) ∈ h')
    (L := 255) (e := 0) (c := 0) (g := 1) (fun _ _ _ _ a e => ⟨a.1, a.2.1.ext e, a.2.2.imp fun _ z => e.mem z⟩)
    sh.keyPlaces.1 fun h7 e7 j hj => ?_) fun h7 cts e7 T => ?_
  · have kc := V.ext e7
    refine FB.map (p := fun (h' : BH K) (r : K.CT × Nat) => Kd m h' r.2 .out ∧ ∃ q : BQ K, (q, BA.ct r.1 r.2) ∈ h') (fb_ite (fun c => ?_) fun c => ?_)
      fun _ _ _ z => ⟨rfl, z⟩
    · split
      · next e he =>
        exact (fb_getCt (q := .encTo sv (hd, name) _ j e) fun hm => ⟨kc hm, w.eks _ e he, c⟩).imp fun _ _ _ z => ⟨z.1.kd rfl, _, z.2⟩
      · exact FB.fail
    · exact (fb_getCt (q := .enc sv (hd, name) _ j _) fun hm => ⟨kc hm, Bool.eq_false_iff.2 c, rfl⟩).imp fun _ _ _ z => ⟨z.1.kd rfl, _, z.2⟩
  refine (FB.map (fb_eval ((D.ext e6).ext e7) rfl) fun h8 _ e8 _ => ?_).mono fun _ => by omega
  have x := ((((e1.trans e2).trans e4).trans e6).trans e7).trans e8
  refine ⟨fun X hX => ?_, (w.ext x).disk, w.eks⟩
  rcases List.mem_append.1 hX with y | y
  · exact (w.ext x).procs X y
  · rw [List.mem_singleton.1 y]
    refine ⟨sh, ⟨T.1 ▸ sh.keyPlaces.1, fun c hc => ?_, fun j hj => ?_⟩, fun c hc => ?_, (V.ext e7).ext e8,
      fun j hj ne z => (pk j hj ne (z.resolve_left Bool.false_ne_true)).ext x, fun z => (nomatch z), fun z => (nomatch z), .inr rfl,
      ⟨Nat.zero_le _, fun _ z => nomatch z⟩, ⟨Nat.zero_le _, fun _ z => (nomatch z), fun z => nomatch z⟩, 
      ⟨rfl, fun _ z => (nomatch z), fun z => absurd rfl z⟩, fun _ z => nomatch z⟩
    · obtain ⟨j, hj, z⟩ := T.2.1 c hc; exact z.1 ▸ sh.keyPlaces.2 j hj
    · obtain ⟨c, hc, z⟩ := T.2.2 j hj; exact ⟨c, hc, z.1⟩
    · obtain ⟨j, _, z⟩ := T.2.1 c hc; exact ⟨z.2.1.ext e8, let ⟨q, y⟩ := z.2.2; ⟨q, e8.mem y⟩⟩

end E2E.SK.P
