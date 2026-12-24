import Model.AX.Fair3
namespace E2E.AX.F
open MM Classical Skel E2E.RO E2E.AK E2E.SK E2E.SK.F
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {X : Cx} {U : Setup} {h : BH K} {s : RWorld K} {P : RProc K} {cap : Caps} {E : Env}

theorem fb_keysUp (p : PInv m U h P) (u : P.p ∉ X.gone) {ns cts rc} :
    FB cd X m md (SK.F.Up m U P) (keysUp U cap s P ns cts rc) h 510 0 1300 := by
  have sh := p.shape
  unfold keysUp
  refine FB.bind (FB.each' (L := 256) (e := 0) (c := 0) (g := 1) (by rw [List.length_map]; exact sh.places_len)
    fun _ _ y _ => fb_note y) fun h1 _ e1 _ => (fb_ro _).bind fun h2' z e2' _ =>
    fb_ite (fun _ _ _ _ _ e => nomatch e) fun _ => (fb_hashP _).bind fun h2 rid e2 _ =>
    fb_ite (fun _ => FB.fail) fun _ => (fb_hashP _).bind fun h3 th e3 _ => (fb_hashM _).bind fun h4 tk e4 tz => ?_
  have x4 : Ext h h4 := (((e1.trans e2').trans e2).trans e3).trans e4
  refine FB.bind (FB.each (Q := fun (x : Id × K.CT × Nat) h' (y : Id × Nat) => y.1 = x.1 ∧ Kd m h' y.2 .pair) (L := 255)
    (e := 2) (c := 0) (g := 3) (fun _ _ _ _ a e => ⟨a.1, a.2.ext e⟩) p.cts.1 fun h5 e5 x hx => ?_) fun h5 new e5 N => ?_
  · refine FB.bind (e := if md then 1 else 2) (c := 0) (g := 1) (fb_getH (q := .dec P.p (cts x.1)) fun _ => u) (fun h6 b e6 B => ?_)
      fun _ => by split <;> omega
    refine FB.mono (e := if md then 1 else 0) (c := 0) (g := 2) (FB.map (fb_getH (q := .pair _ _ _ _ _ _ _) fun hm => ?_)
      fun _ _ _ z => ⟨rfl, z.1.kd rfl⟩) fun _ => by split <;> omega
    have x6 := (x4.trans e5).trans e6
    obtain ⟨q, hq⟩ := (p.own x hx).2
    have t := p.tie.ext x6
    refine ⟨⟨(p.cts.2.1 x hx).symm, (p.own x hx).1.ext x6 hm, B.1.kd rfl hm, ⟨q, ?_⟩, P.p, ?_⟩, P.sv, (P.hd, P.name), ?_, (t.2.2 x hx).1, ?_, ?_,
      t.1 ▸ t.2.1.root hm⟩
    · split <;> exact x6.mem hq
    · split <;> exact B.2
    · unfold CxOf; dsimp only; split
      · rfl
      · obtain ⟨z, y, e⟩ := tz; exact ⟨z, (e5.trans e6).mem y, e ▸ rfl⟩
    · split <;> exact (t.2.2 x hx).2
    · rw [← t.1]; split <;> exact B.2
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
theorem fb_binds (p : PInv m U h P) (u : P.p ∉ X.gone) {rid th} {rk : List (Id × Nat)} (rl : rk.length ≤ 255) (rr : ∀ x ∈ rk, Kd m h x.2 .run) :
    FB cd X m md (fun h' b => b.1.length ≤ 64 ∧ (∀ x ∈ b.1, Kd m h' x .seed) ∧
      (P.hd.kind = .batch → P.i ∈ (U.par P.hd).D → b.1.length = nPairs (U.par P.hd))) (binds U P rid th rk) h 0 0 383 := by
  have k := (pairs_le (R := U.par P.hd) p.shape.K).2
  unfold binds
  generalize e : (if P.hd.kind = .batch ∧ P.i ∈ (U.par P.hd).D then List.range (nPairs (U.par P.hd)) else []) = l
  have l1 : l.length ≤ 64 := by rw [← e]; split <;> simp <;> omega
  refine FB.bind (FB.each (Q := fun (_ : Nat) h' (y : Nat) => Kd m h' y .seed) (L := 64) (e := 0) (c := 0) (g := 1)
    (fun _ _ _ _ a e => a.ext e) l1 fun h1 e1 c _ =>
      (fb_tree (p.sv.ext e1) rfl (p.tie.2.1.ext e1) u).imp fun _ _ _ z => z.1) fun h1 seeds e1 S => ?_
  have sd : ∀ x ∈ seeds, Kd m h1 x .seed := fun x hx => let ⟨_, _, z⟩ := S.2.1 x hx; z
  refine FB.bind (FB.each' (L := 64) (e := 0) (c := 0) (g := 1) (by rw [List.length_zipIdx, S.1]; exact l1) fun h2 e2 c hc =>
    (fb_eval ((sd c.1 (List.fst_mem_of_mem_zipIdx hc)).ext e2) rfl).map fun _ _ _ _ => trivial) fun h2 _ e2 _ => ?_
  refine FB.map (FB.each' (L := 255) (e := 0) (c := 0) (g := 1) (by split; exact rl; exact Nat.zero_le _) fun h3 e3 x hx =>
    (fb_eval ((rr x (by split at hx; exact hx; cases hx)).ext ((e1.trans e2).trans e3)) rfl).map fun _ _ _ _ => trivial)
    fun h3 _ e3 _ => ⟨S.1 ▸ l1, fun x hx => (sd x hx).ext (e2.trans e3), fun a b => ?_⟩
  show seeds.length = _
  rw [S.1, ← e, if_pos ⟨a, b⟩, List.length_range]
attribute [local irreducible] Par.step Par.send keysUp binds fetch in
theorem ok_first (w : WInv m U h s) (p : PInv m U h P) (up : P.p ∉ X.gone) {n ns cts rc} :
    OK cd X U m md (rfirst U cap s n P ns cts rc) h 510 0 30000 := by
  have sh := p.shape
  unfold rfirst
  refine (fb_keysUp p up).bind fun h1 u e1 Z => ?_
  match u, Z with
  | none, _ => exact ok_refuse (w.ext e1) (p.ext e1)
  | some (rid, th, pk, rk), Z =>
    obtain ⟨kp, rl, rr⟩ := Z _ _ _ _ rfl
    refine (fb_binds (p.ext e1) up rl rr).bind fun h2 b e2 B =>
      (fb_fetch rl sh.S_len (fun x hx => (rr x hx).ext e2) fun j hj ne => (kp j (S_sub _ hj) ne).ext e2).bind fun h3 known e3 _ => ?_
    have x3 := (e1.trans e2).trans e3
    have q := p.ext x3
    dsimp only
    split
    · refine (w.ext x3).put ?_ rfl rfl rfl
      exact ⟨sh, q.cts, q.own, q.sv, fun j hj ne _ => (kp j hj ne).ext (e2.trans e3), fun _ => rfl, fun _ z => absurd rfl z, .inl rfl,
        ⟨rl, fun x hx => (rr x hx).ext (e2.trans e3)⟩, ⟨B.1, fun x hx => (B.2.1 x hx).ext e3, fun _ => B.2.2⟩, 
        ⟨q.psk.1, q.psk.2.1, fun _ => rfl⟩, q.bat, q.tie⟩
    · exact FB.fail

theorem fb_newOm (p : PInv m U h P) (u : P.p ∉ X.gone) {rid th r wd} : FB cd X m md (fun _ _ => True) (newOm P rid th r wd) h 0 0 64 := by
  unfold newOm
  refine fb_ite (fun _ => ?_) fun _ => ?_
  · exact (fb_tree p.sv rfl p.tie.2.1 u).bind fun _ wk _ z => ((fb_eval z.1 rfl).map fun _ _ _ _ => trivial).mono fun _ => by omega
  · split
    · exact fb_ite (fun _ => FB.map (FB.each' (L := 64) (e := 0) (c := 0) (g := 1) (by rw [List.length_zipIdx]; exact p.seeds.1)
        fun _ e c hc => fb_eval ((p.seeds.2.1 c.1 (List.fst_mem_of_mem_zipIdx hc)).ext e) rfl) fun _ _ _ _ => trivial) fun _ => trivial
    · trivial
theorem fb_innerWord {R rid r wd} : FB cd X m md (fun _ _ => True) (innerWord R P rid r wd) h 0 0 1 := by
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
theorem fb_runChecks (a : Live m U h s P) {r x} : FB cd X m md (fun _ _ => True) (runChecks (U.par P.hd) P r x) h 0 255 255 := by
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
theorem ok_run (a : Live m U h s P) (u : P.p ∉ X.gone) {n rid x sum rc} : OK cd X U m md (rrun U cap E s n P rid x sum rc) h 0 255 3003 := by
  unfold rrun
  refine fb_ite (fun _ => a.w) fun _ => ok_receive (c := 255) (g := 3000) a fun h0 e0 c th =>
    fb_ite (fun _ => ok_refuse (a.w.ext e0) (a.p.ext e0)) fun _ =>
    (fb_newOm (a.p.ext e0) u).bind fun h1 ω e1 _ => fb_innerWord.bind fun h1' wd e1' _ =>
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
      · exact (b.ext e5).same same
      · rw [z1]; exact (audited_spec (b.ext e5) _ _ _ _).1
      · rw [z1]; exact (audited_spec (b.ext e5) _ _ _ _).2
  · next o cs f e =>
    have k := (step_reply _ _ _ _ _).2 o cs f e
    exact ok_passed (b.same same) (by exact k.1) k.2
  · exact Live.put b same rfl rfl rfl
  · exact Live.put b same rfl rfl rfl

end E2E.AX.F
