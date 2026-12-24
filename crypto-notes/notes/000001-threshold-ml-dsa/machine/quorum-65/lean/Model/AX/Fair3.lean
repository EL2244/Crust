import Model.AX.Fair2
namespace E2E.AX.F
open MM Classical Skel E2E.RO E2E.AK E2E.SK E2E.SK.F
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {X : Cx} {U : Setup} {h : BH K} {s : RWorld K} {P : RProc K}

theorem ok_fin (a : Live m U h s P) {n rid} : OK cd X U m md (rfin U s n P rid) h 0 0 1423 := by
  unfold rfin
  refine fb_ite (fun _ => a.w) fun _ => (fb_tagHashes a a.p.shape.ring).bind fun h1 _ e1 _ =>
    (fb_wrap (a.ext e1) a.p.shape.ring (inner0_le) ?_ fun k hk => ?_).map
      fun h2 _ e2 _ => Live.put (a.ext (e1.trans e2)) same rfl rfl rfl
  · have := a.p.rk.1; have := a.p.seeds.1
    rw [List.length_append, List.length_map]; omega
  · rcases List.mem_append.1 hk with z | z
    · exact .inl ((a.p.seeds.2.1 k z).ext e1)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 z; exact .inr ((a.p.rk.2 u hu).ext e1)
theorem ok_handed (w : WInv m U h s) (p : PInv m U h P) {n tags} : OK cd X U m md (rhanded U s n P tags) h 0 255 255 := by
  unfold rhanded
  refine fb_ite (fun _ => w) fun c => ?_
  have c := Classical.not_not.1 c
  have a : Live m U h s P := ⟨w, p, p.round.resolve_right fun e => by have := c.2.1; omega⟩
  have r := p.shape.peers P.round
  exact FB.bind (FB.each' (L := 255) (e := 0) (c := 1) (g := 1) r.len fun _ e1 j hj =>
    fb_getBit (q := .check (P.pk j) (.vtag j P.i P.th false) 64 (tags j)) fun hm =>
      ⟨(a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1 hm, rfl⟩) fun _ _ e _ => ok_refuse (w.ext e) (p.ext e)
theorem ok_echo (a : Live m U h s P) {n th nm sent len x g} {k : (Id → Vec) → RP K}
    (hk : ∀ h', Ext h h' → ∀ y, OK cd X U m md (k y) h' 0 0 g) : OK cd X U m md (echoIn U s n P th nm sent len x k) h 0 128 (g + 128) := by
  have z := at_G U P a.p.shape
  unfold echoIn
  exact (fb_checks (L := 128) (Nat.le_trans (List.length_filter_le _ _) z.1) fun j hj ne => a.pk (z.2 hj) ne).bind
    fun h1 ok e1 _ => fb_ite (fun _ => ok_refuse (a.w.ext e1) (a.p.ext e1)) fun _ =>
      ok_onOk (a.ext e1) fun _ => (hk h1 e1 _).mono fun _ => by omega
theorem ok_spread (a : Live m U h s P) {n th nm sent x g} {k : (Id → Vec) → RP K}
    (hk : ∀ h', Ext h h' → ∀ y, OK cd X U m md (k y) h' 0 0 g) : OK cd X U m md (spreadIn U s n P th nm sent x k) h 0 128 (g + 128) := by
  have z := at_G U P a.p.shape
  unfold spreadIn
  exact (fb_checks (L := 128) (Nat.le_trans (List.length_filter_le _ _) z.1) fun j hj ne => a.pk (z.2 hj) ne).bind
    fun h1 ok e1 _ => fb_ite (fun _ => ok_refuse (a.w.ext e1) (a.p.ext e1)) fun _ =>
      ok_onOk (a.ext e1) fun _ => (hk h1 e1 _).mono fun _ => by omega

theorem disk_write (a : Live m U h s P) (hw : P.hd.kind = .keygen ∨ (P.hd.kind = .reshare ∧ P.i ∉ (U.par P.hd).S)) {nm o k v} :
    ∀ p, ∀ d ∈ upd s.disk P.p ((⟨nm, o, k, v, fun j => if P.hd.kind = .reshare then P.pk (j + 128) else P.pk j⟩ : RDisk) :: s.disk P.p) p,
      DInv m U h p d := fun p d' x j hj ne => by
  by_cases e : p = P.p
  · subst e
    unfold upd at x
    rw [if_pos rfl] at x
    rcases List.mem_cons.1 x with x | x
    · subst x
      rcases hw with hw | ⟨hw, hn⟩
      · obtain ⟨e1, e2, e3⟩ := a.p.shape.kg hw
        show Kd m h (if P.hd.kind = .reshare then _ else _) _
        rw [if_neg (by rw [hw]; exact fun e => nomatch e)]
        refine a.pk (places_old U (hd := P.hd) (by rw [hw]; exact fun e => nomatch e) ▸ List.mem_map_of_mem ?_) (e3 ▸ oldId_ne ne)
        rw [e2, ← e1]; exact hj
      · obtain ⟨e1, e2⟩ := a.p.shape.new hw hn
        show Kd m h (if P.hd.kind = .reshare then _ else _) _
        rw [if_pos hw, old_add]
        refine a.pk (N_sub _ ?_) fun e => ne (Fin.ext ?_)
        · show _ ∈ (ite _ _ _ : List Id)
          rw [if_pos hw, ← e1]; exact List.mem_map_of_mem hj
        · have : (newId j).val = (newId P.p.2).val := by rw [e, e2]
          simp only [newId] at this; omega
    · exact a.w.disk _ d' x j hj ne
  · unfold upd at x
    rw [if_neg e] at x
    exact a.w.disk p d' x j hj ne
theorem ok_write (a : Live m U h s P) (hw : P.hd.kind = .keygen ∨ (P.hd.kind = .reshare ∧ P.i ∉ (U.par P.hd).S))
    {n rid k d e c g} (hg : 1551 ≤ g := by omega) : OK cd X U m md (rwrite U s n P rid k d) h e c g := by
  unfold rwrite
  refine (fb_tagsFor a).bind fun h1 tg e1 T => ok_emit0 ?_ (ent_le (v := .nil) (Nat.zero_le _) T) (by omega)
  have b := a.ext e1
  exact ⟨⟨b.w.procs, disk_write b hw, b.w.eks⟩, b.p.same same (.inl rfl), b.r⟩
variable {cap : Caps} {E : Env}
attribute [local irreducible] form in
theorem ok_passed (a : Live m U h s P) (hk : (U.par P.hd).keeps P.i) {n rid cs first e c g} (hf : vl first ≤ 5804)
    (hg : 1551 ≤ g := by omega) : OK cd X U m md (rpassed U cap E s n P rid cs first) h e c g := by
  unfold rpassed
  split
  · refine fb_ite (fun _ => FB.fail) fun _ => ?_
    have z : vl Vec.nil = 0 := rfl
    refine ok_emit0 ?_ (inner_le (mk_le (by omega)) (Nat.zero_le _)) (by omega)
    exact Live.keep (s := s) (a.same same) rfl rfl rfl
  · refine fb_ite (fun _ => FB.fail) fun _ => (fb_tagsFor a).bind fun h1 tg e1 T => ?_
    refine ok_emit0 ?_ (ent_le ?_ T) (by omega)
    · exact Live.keep (s := s) ((a.ext e1).same same) rfl rfl rfl
    · have := a.p.shape.K
      rw [load_len]; omega
  · next e =>
    split
    · exact ok_write a (.inr ⟨e, hk.1.resolve_left fun x => x e⟩)
    · exact FB.fail
theorem ok_last (a : Live m U h s P) {n x sum rc} : OK cd X U m md (rlast U s n P x sum rc) h 0 128 131 := by
  unfold rlast
  refine ok_receive (c := 128) (g := 128) a fun _ e _ _ => ok_echo (g := 0) (a.ext e) fun _ e' _ => ?_
  split
  · exact Live.put (a.ext (e.trans e')) same rfl rfl rfl
  · exact FB.fail
theorem ok_go (a : Live m U h s P) {P' : RProc K} (e : Same P P') {n th nm v y rid c g} (hv : vl v ≤ 60000)
    (hg : 1551 ≤ g := by omega) :
    OK cd X U m md ((tagsFor U P' th nm y).bind fun tg => emit U s n P' rid ({ ent := v }, tg)) h 0 c g :=
  (fb_tagsFor (a.same e)).bind fun _ _ e1 T => ok_emit0 ((a.same e).ext e1) (ent_le hv T)
attribute [local irreducible] form valV readLong in
theorem ok_keygen (a : Live m U h s P) (hk : P.hd.kind = .keygen) {n rid cs x sum rc} :
    OK cd X U m md (rkeygen U E s n P rid cs x sum rc) h 0 128 2003 := by
  unfold rkeygen
  refine fb_ite (fun _ => (ok_last a).mono fun _ => by omega) fun _ => ok_receive (c := 128) (g := 2000) a fun h1 e1 c th => ?_
  have a := a.ext e1
  refine fb_ite (fun _ => fb_ite (fun _ => ok_refuse a.w a.p) fun _ => ?_) fun _ => fb_ite (fun _ => ?_) fun _ =>
    fb_ite (fun _ => ?_) fun _ => ?_
  · exact ok_go a same (by rw [seed_len]; omega)
  · refine ok_echo (g := 1872) a fun _ e _ => FB.bind (FB.each' (L := 86) (e := 0) (c := 0) (g := 1) (by simp)
      fun _ _ l _ => fb_ro _) fun _ _ e' _ => ?_
    exact ok_go (a.ext (e.trans e')) same (by rw [tz_len]; omega)
  · refine ok_spread (g := 1872) a fun _ e y => ok_go (a.ext e) same ?_
    have b1 := valV_len (P.at U).G y 0 (MM.Share.groups (P.at U).f 1536)
    have b2 := tee_len E P.out P.share.sec (tieOf (cs.getD 23 .nil).word)
    have b3 := groups_le (P.at U).f 1536
    unfold vl at *; simp only [List.length_append]; omega
  · exact ok_echo (g := 1872) a fun _ e _ => fb_ite (fun _ => ok_refuse (a.ext e).w (a.ext e).p) fun _ =>
      by refine ok_write ?_ (.inl ?_) (by omega); exact (a.ext e).same same; exact hk
attribute [local irreducible] form valV readLong in
theorem ok_batch (a : Live m U h s P) {n rid cs x sum rc} : OK cd X U m md (rbatch U s n P rid cs x sum rc) h 0 128 2003 := by
  unfold rbatch
  refine fb_ite (fun _ => a.w) fun _ => ok_receive (c := 128) (g := 2000) a fun _ e _ _ => fb_ite (fun _ => ?_) fun _ =>
    ok_echo (g := 1872) (a.ext e) fun _ e' _ => ?_
  · refine ok_spread (g := 1872) (a.ext e) fun _ e' y => ok_go (a.ext (e.trans e')) same ?_
    have := groups_le (P.at U).f 2816; have := groups_le (P.at U).f (1536 * P.hd.K); have := a.p.shape.K
    rw [valV_len]; omega
  · have b := a.ext (e.trans e')
    have q := b.p.setPsk b.r (ph := []) (l := []) rfl (fun _ x => nomatch x) fun _ z => nomatch z
    exact b.w.put (q.same same (.inr b.r)) rfl rfl rfl
theorem fb_vtags (a : Live m U h s P) {y o G} (r : Ring U P.hd P.i G) : FB cd X m md (fun _ _ => True) (vtags P y o G) h 0 0 255 :=
  FB.each' (L := 255) (e := 0) (c := 0) (g := 1) r.len fun _ e1 j hj =>
    (fb_eval ((a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1) (by cases o <;> rfl)).map fun _ _ _ _ => trivial
attribute [local irreducible] form vtags tagsFor in
theorem ok_begin (a : Live m U h s P) {n rid cs k ms I M} : OK cd X U m md (rbegin U E s n P rid cs k ms I M) h 0 0 1044 := by
  unfold rbegin
  refine fb_ite (fun _ => a.w) fun c => (fb_liftB _).bind fun _ μ e0 _ => (fb_hashP _).bind fun _ th e1 _ =>
    (fb_hashP _).bind fun _ th' e2 _ => ?_
  have x1 := (e0.trans e1).trans e2
  have c := Classical.not_not.1 c
  have r := a.p.shape.bound ms
  refine (fb_tagsFor (a.ext x1)).bind fun _ tg e3 T => (fb_vtags (a.ext (x1.trans e3)) a.p.shape.mates).bind fun _ vt e4 _ => ?_
  have x2 := (x1.trans e3).trans e4
  refine FB.bind (e := 0) (c := 0) (g := 256) ((fb_getH (q := .vkey _ _ _ _) fun hm => ⟨?_, fun u hy => ?_⟩).mono fun _ =>
    ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩) fun h2 sk e5 S => ?_
  · rw [List.map_map]; exact (List.map_id' _).symm ▸ r.nd
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact (a.pk (r.mem j hj).1 (r.mem j hj).2).ext x2 hm
  · show (List.map _ _).length + 1 ≤ _
    have := r.len
    rw [List.length_map]; omega
  refine FB.mono (FB.map (fb_getBytes (q := .seal _ _ _ _ _ _) fun hm => ⟨⟨_, S.1 hm⟩, fun _ z => absurd z List.not_mem_nil,
    enc_le cd (ent_le (by rw [psi_len]; omega) T) (Nat.zero_le _)⟩) fun h3 _ e6 _ => ?_) fun _ => ⟨Nat.le_refl _, Nat.le_refl _, show 0 + 2 ≤ _ by omega⟩
  have b := a.ext ((x2.trans e5).trans e6)
  refine b.w.put ((b.p.setPsk b.r (ph := P.phases ++ [{ I := I, ms := ms, M := M, μ := μ, th1 := th, th := th' }]) (l := P.psk ++ [sk])
    (by simp [b.p.psk.1]) (fun x hx => ?_) fun ψ z => (List.mem_append.1 z).elim (b.p.bat ψ) fun z =>
      ⟨c.1, List.mem_singleton.1 z ▸ c.2.2.1.2.2.1⟩).same same (.inr b.r)) rfl rfl rfl
  rcases List.mem_append.1 hx with z | z
  · exact b.p.psk.2.1 x z
  · exact List.mem_singleton.1 z ▸ (S.1.kd rfl).ext e6
theorem Live.over (a : Live m U h s P) {n t : Nat} {φ ψ : RPhase} {u} (hφ : P.phases[t]? = some φ) (e : ψ.I = φ.I) :
    WInv m U h (s.put n { P with phases := P.phases.set t ψ, unused := u }) :=
  a.w.put ((a.p.setPsk a.r (ph := P.phases.set t ψ) (l := P.psk) (by simp [a.p.psk.1]) a.p.psk.2.1 fun χ z =>
    (List.mem_or_eq_of_mem_set z).elim (a.p.bat χ) fun z => by
      rw [z, e]; exact a.p.bat φ (List.mem_of_getElem? hφ)).same same (.inr a.r)) rfl rfl rfl
attribute [local irreducible] vtags in
theorem ok_unseal (a : Live m U h s P) {φ tags} : OK cd X U m md (runseal U s P φ tags) h 0 255 510 := by
  have r := a.p.shape.mates
  unfold runseal
  exact fb_ite (fun _ => a.w) fun _ => FB.bind (FB.each' (L := 255) (e := 0) (c := 1) (g := 1) r.len fun _ e1 j hj =>
    fb_getBit (q := .check (P.pk j) (.vtag j P.i φ.th1 none) 64 (tags j)) fun hm =>
      ⟨(a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1 hm, rfl⟩) fun _ _ e _ => fb_ite (fun _ => a.w.ext e) fun _ =>
    (fb_vtags (a.ext e) (a.p.shape.bound _)).map fun _ _ e' _ => a.w.ext (e.trans e')
theorem FB.fin {α β : Type} {p : BH K → α → Prop} {p' : BH K → β → Prop} {T : BP K α} {f : α → β} {e c g E C G}
    (H : FB cd X m md p T h e c g) (hf : ∀ h' x, Ext h h' → p' h' (f x)) (le : ¬ m → e ≤ E ∧ c ≤ C ∧ g ≤ G := by omega) :
    FB cd X m md p' (T.map f) h E C G := (H.map fun h' x y _ => hf h' x y).mono le
theorem fb_free {γ δ : Type} {f : γ → BP K δ} {l : List γ} (H : ∀ h' x, FB cd X m md (fun _ _ => True) (f x) h' 0 0 0) :
    FB cd X m md (fun _ _ => True) (RO.each f l) h 0 0 0 :=
  (FB.each' (L := l.length) (e := 0) (c := 0) (g := 0) (Nat.le_refl _) fun _ _ _ _ => H _ _).mono fun _ => by omega
attribute [local irreducible] form valV readLong picksOf shut shuts tagsFor checks in
theorem ok_online (a : Live m U h s P) {n cs k t φ x sum lk} (hφ : P.phases[t]? = some φ) :
    OK cd X U m md (ronline U E s n P cs k t φ x sum lk) h 0 255 916 := by
  have lt : t < P.psk.length := a.p.psk.1 ▸ (List.getElem?_eq_some_iff.1 hφ).1
  have sk : Kd m h (P.psk.getD t 0) .sk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; exact a.p.psk.2.1 _ (List.getElem_mem lt)
  have ck : ∀ {h'}, Ext h h' → ∀ {nm}, FB cd X m md (fun _ _ => True) (checks P.pk P.i φ.th nm (U.par P.hd).S x.x.com.ents x.tags) h' 0 255 255 :=
    fun e _ => fb_checks a.p.shape.ringS.len fun j hj ne => (a.pk (S_sub _ hj) ne).ext e
  unfold ronline
  refine fb_ite (fun _ => FB.bind (e := 0) (c := 0) (g := 1) (fb_getBit (q := .sum _ _) fun hm => sk hm) fun _ _ e0 _ =>
      fb_ite (fun _ => a.w.ext e0) fun _ => (ck e0).bind fun _ _ e1 _ => fb_ite (fun _ => a.w.ext (e0.trans e1)) fun _ =>
      (fb_liftB _).bind fun _ o e2 _ => ?_) fun _ => fb_ite (fun _ => (ck (.refl h)).bind fun _ _ e1 _ =>
      fb_ite (fun _ => a.w.ext e1) fun _ => ?_) fun _ => a.w
  · have e3 := (e0.trans e1).trans e2
    cases o with
    | none => exact a.w.ext e3
    | some L =>
      refine (fb_hashP _).bind fun _ _ e4 _ => FB.fin (fb_tagsFor (a.ext (e3.trans e4))) fun _ _ e5 => ?_
      exact (a.ext ((e3.trans e4).trans e5)).over hφ (by rfl)
  · refine FB.fin (fb_free fun _ _ => (fb_liftB _).map fun _ _ _ _ => trivial) fun _ _ e2 => ?_
    exact (a.ext (e1.trans e2)).over hφ (by rfl)
theorem ok_check (a : Live m U h s P) {rid φ j ys} : OK cd X U m md (rcheck U s P rid φ j ys) h 0 0 255 := by
  have r := a.p.shape.mates
  unfold rcheck
  refine fb_ite (fun _ => a.w) fun _ => FB.fin (FB.each' (L := 255) (e := 0) (c := 0) (g := 1) (by rw [List.length_zipIdx]; exact r.len)
    fun _ e1 y hy => ?_) fun _ _ e => a.w.ext e
  refine fb_ite (fun _ => trivial) fun _ => ?_
  have z := r.mem y.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy))
  exact (fb_eval ((a.pk z.1 z.2).ext e1) rfl).map fun _ _ _ _ => trivial
attribute [local irreducible] shut in
theorem ok_free (a : Live m U h s P) {n t φ j b x e c g} (hφ : P.phases[t]? = some φ) : OK cd X U m md (rfree s n P t φ j b x) h e c g := by
  unfold rfree
  refine fb_ite (fun _ => a.over hφ (by rfl)) fun _ => fb_ite (fun _ => a.w) fun _ => fb_ite (fun _ =>
    FB.fin (fb_free fun _ _ => fb_liftB _) fun _ _ e1 => ?_) fun _ => ok_refuse a.w a.p
  exact (a.ext e1).over hφ (by rfl)
theorem ok_inPhase (w : WInv m U h s) {n t e c g} {f : RProc K → Y → List Common → Key → RPhase → RP K}
    (H : ∀ P rid cs k φ, Live m U h s P → P.phases[t]? = some φ → OK cd X U m md (f P rid cs k φ) h e c g) :
    OK cd X U m md (inPhase s n t f) h e c g := by
  unfold inPhase; split
  · next P z =>
    split
    · next r _ _ hφ => exact fb_ite (fun _ => w) fun _ => H _ _ _ _ _ ⟨w, w.procs _ (List.mem_of_getElem? z), by rw [r]; rfl⟩ hφ
    · exact w
  · exact w

end E2E.AX.F
