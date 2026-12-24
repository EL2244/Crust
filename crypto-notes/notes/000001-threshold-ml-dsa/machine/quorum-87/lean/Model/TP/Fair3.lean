import Model.TP.Fair2
namespace E2E.SK.P
open MM Classical Skel E2E.RO
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {U : Setup} {h : BH K} {s : RWorld K} {P : RProc K}

theorem fb_eval {k : Nat} {c : KCall K} {x : HK} (hk : Kd m h k x) (hc : c.kind = some x) :
    FB cd U m md (fun _ _ => True) (getBig (.eval k c)) h 0 0 1 :=
  fb_getBig (q := .eval k c) fun hm => ⟨hc ▸ hk hm, by rw [hc]; exact Option.some_ne_none _⟩
theorem fb_derive {k : Nat} {c : KCall K} {x o : HK} (hk : Kd m h k x) (hc : c.makes = some (x, o)) :
    FB cd U m md (fun h' n => Kd m h' n o) (getH (.derive k c)) h 0 0 1 :=
  (fb_getH (q := .derive k c) fun hm => ⟨x, o, hc, hk hm⟩).imp fun _ _ _ z => z.1.kd (show c.makes.map (·.2) = _ by rw [hc]; rfl)
def tsz (tg : List (Id × Bytes)) : Nat := (tg.map (·.2.length)).sum
theorem tsz_le {tg : List (Id × Bytes)} (H : ∀ x ∈ tg, x.2.length = 32) : tsz tg = 32 * tg.length := by
  induction tg with
  | nil => rfl
  | cons a l ih =>
    have := H a List.mem_cons_self; have := ih fun x hx => H x (List.mem_cons_of_mem _ hx)
    simp only [tsz, List.map_cons, List.sum_cons, List.length_cons] at *; omega
theorem fb_mkTags {pk : Id → Nat} {i th} {l : List (Tn × Id × Vec)} {L : Nat} (hl : l.length ≤ L)
    (H : ∀ x ∈ l, Kd m h (pk x.2.1) .pair) : FB cd U m md (fun _ tg => tsz tg ≤ 32 * L) (mkTags pk i th l) h 0 0 L :=
  ((FB.each (Q := fun _ _ (y : Id × Bytes) => y.2.length = 32) (e := 0) (c := 0) (g := 1) (fun _ _ _ _ a _ => a) hl
    fun _ e x hx => (fb_eval ((H x hx).ext e) rfl).map fun _ _ _ _ => take_length _ _).imp fun _ tg _ z => by
      rw [tsz_le fun x hx => let ⟨_, _, y⟩ := z.2.1 x hx; y, z.1]; omega).mono fun _ => by omega
theorem fb_checks {pk : Id → Nat} {i th nm} {snd : List Id} {e tags} {L : Nat} (hl : (snd.filter (· ≠ i)).length ≤ L)
    (H : ∀ j ∈ snd, j ≠ i → Kd m h (pk j) .pair) : FB cd U m md (fun _ _ => True) (checks pk i th nm snd e tags) h 0 L L :=
  ((FB.each' (e := 0) (c := 1) (g := 1) hl fun _ x j hj => fb_getBit (q := .check (pk j) (.echo nm j i th (e j)) 32 (tags j))
    fun hm => ⟨(H j (List.mem_filter.1 hj).1 (of_decide_eq_true (List.mem_filter.1 hj).2)).ext x hm, rfl⟩).map
      fun _ _ _ _ => trivial).mono fun _ => by omega

theorem show_ne_late (r : Nat) : Lab.show r ≠ Lab.late := fun e => by
  have : r % 32 = 33 := congrArg (fun x : Lab => match x with | .inr y => y.val | .inl _ => 0) e
  omega
theorem fb_fetch {R : Par} {i rid} {pk : Id → Nat} {rk : List (Id × Nat)} (h1 : rk.length ≤ 255) (h2 : R.S.length ≤ 128)
    (H1 : ∀ x ∈ rk, Kd m h x.2 .run) (H2 : ∀ j ∈ R.S, j ≠ i → Kd m h (pk j) .pair) :
    FB cd U m md (fun _ _ => True) (fetch R i rid pk rk) h 0 0 21166 := by
  unfold fetch
  generalize e : (rk.flatMap _ ++ _ : List (Nat × Lab × Id × Id)) = calls
  have len : calls.length ≤ 10583 := by
    rw [← e, List.length_append, flat_len (n := 41) fun x => by simp [laneLabels, padLabels, tab]]
    have : (if i ∈ R.S then (R.S.filter (· ≠ i)).map fun j => (pk j, Lab.late, lo i j, hi i j) else []).length
        ≤ 128 := by
      split
      · rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) h2
      · exact Nat.zero_le _
    omega
  have kind : ∀ c ∈ calls, if c.2.1 = .late then Kd m h c.1 .pair else Kd m h c.1 .run := fun c hc => by
    rcases List.mem_append.1 (e ▸ hc) with a | a
    · obtain ⟨x, hx, a⟩ := List.mem_flatMap.1 a
      have : c.1 = x.2 ∧ c.2.1 ≠ .late := by
        rcases List.mem_append.1 a with a | a
        · obtain ⟨l, hl, a⟩ := List.mem_flatMap.1 a
          have nl : l ≠ .late := by
            simp only [laneLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with r | r | r | r <;> rw [r] <;> exact fun e => nomatch e
          simp only [List.mem_cons, List.not_mem_nil, or_false] at a
          rcases a with r | r <;> rw [r] <;> exact ⟨rfl, nl⟩
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 a
          refine ⟨rfl, ?_⟩
          rcases List.mem_cons.1 hl with r | r
          · rw [r]; exact fun e => nomatch e
          · obtain ⟨n, _, rfl⟩ := List.mem_map.1 r; exact show_ne_late n
      rw [if_neg this.2, this.1]; exact H1 x hx
    · split at a
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 a
        rw [if_pos rfl]; exact H2 j (List.mem_filter.1 hj).1 (of_decide_eq_true (List.mem_filter.1 hj).2)
      · cases a
  have one : ∀ (b : Bool) h', Ext h h' → FB cd U m md (fun _ _ => True) (RO.each (fun c : Nat × Lab × Id × Id => getBig (K := K)
      (.eval c.1 (if c.2.1 = .late then .late rid c.2.2.1 c.2.2.2 b else .strm c.2.1 c.2.2.1 c.2.2.2 b))) calls) h' 0 0 10583 :=
    fun b h' x => (FB.each' (e := 0) (c := 0) (g := 1) len fun h2 y c hc => by
      have := kind c hc
      split
      · next z => rw [if_pos z] at this; exact fb_eval (this.ext (x.trans y)) rfl
      · next z => rw [if_neg z] at this; exact fb_eval (this.ext (x.trans y)) rfl).mono fun _ => by omega
  exact (one false h (.refl h)).bind fun h' _ x _ => ((one true h' x).map fun _ _ _ _ => trivial).mono fun _ => by omega

abbrev OK (cd : Codec) (U : Setup) (m : Prop) (md : Bool) (T : RP K) (h : BH K) (e c g : Nat) : Prop :=
  FB cd U m md (fun h' r => WInv m U h' r.2) T h e c g
structure Live (m : Prop) (U : Setup) (h : BH K) (s : RWorld K) (P : RProc K) : Prop where
  w : WInv m U h s
  p : PInv m U h P
  r : P.rid.isSome
theorem Live.ext {h' : BH K} (a : Live m U h s P) (e : Ext h h') : Live m U h' s P := ⟨a.w.ext e, a.p.ext e, a.r⟩
theorem Live.same {P' : RProc K} (a : Live m U h s P) (e : Same P P') : Live m U h s P' :=
  ⟨a.w, a.p.same e (.inr a.r), e.2.2.2.2.2.2.1 ▸ a.r⟩
theorem Live.keep {t : RWorld K} (a : Live m U h s P) (e1 : t.procs = s.procs) (e2 : t.disk = s.disk) (e3 : t.eks = s.eks) :
    Live m U h t P := ⟨a.w.keep e1 e2 e3, a.p, a.r⟩
theorem Live.pk (a : Live m U h s P) {j : Id} (hj : j ∈ (U.par P.hd).places) (ne : j ≠ P.i) : Kd m h (P.pk j) .pair :=
  a.p.pk j hj ne (.inl a.r)
macro "sameP" : term => `(by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by first | rfl | exact List.length_set⟩)
macro "wputP " a:term:max : term => `(by exact WInv.put (Live.w $a) (PInv.same (Live.p $a) sameP (.inr (Live.r $a))) rfl rfl rfl)

theorem ok_refuse (w : WInv m U h s) (p : PInv m U h P) {n j e c g} : OK cd U m md (rrefuse s n P j) h e c g := by
  refine w.put ?_ rfl rfl rfl; exact p.same sameP (.inl rfl)
theorem ok_onOk (a : Live m U h s P) {n v e c g} {k : (Id → Vec) → RP K} (hk : ∀ y, OK cd U m md (k y) h e c g) :
    OK cd U m md (ronOk s n P v k) h e c g := by
  cases v with
  | drop => exact wputP a
  | complain j => exact wputP a
  | ok y => exact hk y
theorem fb_tagsFor (a : Live m U h s P) {th nm x} : FB cd U m md (fun _ tg => tsz tg ≤ 4096) (tagsFor U P th nm x) h 0 0 128 := by
  have g := at_G U P a.p.shape
  refine fb_mkTags (L := 128) ?_ fun y hy => ?_
  · rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) g.1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact a.pk (g.2 (List.mem_filter.1 hj).1) (of_decide_eq_true (List.mem_filter.1 hj).2)
theorem fb_tagHashes (a : Live m U h s P) {y w G} (r : Ring U P.hd P.i G) :
    FB cd U m md (fun _ _ => True) (tagHashes P y w G) h 0 0 510 :=
  FB.each' (L := 255) (e := 0) (c := 0) (g := 2) r.len fun _ e1 j hj =>
    (fb_derive ((a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1) rfl).bind fun _ _ _ z => (fb_eval z rfl).map fun _ _ _ _ => trivial
theorem fb_wrap (a : Live m U h s P) {y w G} (r : Ring U P.hd P.i G) {x : Inner} {hs : List Nat} (hx : msz x.1 + tsz x.2 ≤ 3000000)
    (hl : hs.length ≤ 400) (hh : ∀ k ∈ hs, Kd m h k .seed ∨ Kd m h k .run) :
    FB cd U m md (fun h' u => Kd m h' u.2.1 .sk) (wrap P y w G x hs) h 0 0 913 := by
  have pk : ∀ j ∈ G, Kd m h (P.pk j) .pair := fun j hj => a.pk (r.mem j hj).1 (r.mem j hj).2
  unfold wrap
  refine FB.bind (FB.each' (L := 255) (e := 0) (c := 0) (g := 1) r.len fun h1 e1 j hj =>
    (fb_eval ((pk j hj).ext e1) rfl).map fun _ _ _ _ => trivial) fun h1 vt e1 _ => ?_
  refine FB.bind (e := 0) (c := 0) (g := 256) ((fb_getH (q := .vkey _ _ _ _) fun hm => ⟨?_, fun u hy => ?_⟩).mono fun _ =>
    ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩) fun h2 sk e2 S => ?_
  · rw [List.map_map]; exact (List.map_id' G).symm ▸ r.nd
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact (pk j hj).ext e1 hm
  · show (List.map _ _).length + 1 ≤ _
    have := r.len
    rw [List.length_map]; omega
  refine FB.mono (FB.map (fb_getBytes (q := .seal _ _ _ _ _ _) fun hm => ⟨⟨_, S.1 hm⟩, fun k hk =>
    (hh k hk).imp (fun z => z.ext (e1.trans e2) hm) fun z => z.ext (e1.trans e2) hm, enc_le cd hx hl⟩)
    fun h3 _ e3 _ => (S.1.kd rfl).ext e3) fun _ => ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
  show hs.length + 2 ≤ _
  omega
theorem ok_emit (a : Live m U h s P) {n rid} {x : Inner} {hs : List Nat} (hx : msz x.1 + tsz x.2 ≤ 3000000)
    (hl : hs.length ≤ 400) (hh : ∀ k ∈ hs, Kd m h k .seed) {e c g} (hg : 1423 ≤ g := by omega) :
    OK cd U m md (emit U s n P rid x hs) h e c g := by
  refine FB.mono (e := 0) (c := 0) (g := 1423) ?_ fun _ => by omega
  unfold emit
  refine (fb_tagHashes a (by split; exact a.p.shape.peers _; exact Ring.nil)).bind fun h1 hh' e1 _ =>
    (fb_wrap (a.ext e1) (a.p.shape.peers _) hx hl fun k hk => .inl ((hh k hk).ext e1)).map fun h2 u e2 S => ?_
  have q := a.p.ext (e1.trans e2)
  refine (a.w.ext (e1.trans e2)).put ?_ rfl rfl rfl
  exact ⟨q.shape, q.cts, q.own, q.sv, q.pk, q.cs, fun _ _ => S, .inl a.r, q.rk, q.seeds, q.psk, q.bat⟩
theorem ok_emit0 (a : Live m U h s P) {n rid} {x : Inner} (hx : msz x.1 + tsz x.2 ≤ 3000000) {e c g} (hg : 1423 ≤ g := by omega) :
    OK cd U m md (emit U s n P rid x) h e c g := ok_emit (hs := []) a hx (Nat.zero_le _) (fun _ z => absurd z List.not_mem_nil) hg
theorem ok_receive (a : Live m U h s P) {n x sum rc c g} {k : Common → Y → RP K}
    (hk : ∀ h', Ext h h' → ∀ y z, OK cd U m md (k y z) h' 0 c g) : OK cd U m md (receive U s n P x sum rc k) h 0 c (g + 3) := by
  unfold receive
  refine (fb_ro _).bind fun h0 _ e0 _ => FB.bind (p := fun _ _ => True) (e := 0) (c := 0) (g := 1)
    (fb_ite (fun _ => trivial) fun ne => fb_getBit (q := .sum _ _) fun hm => (a.p.sk a.r ne).ext e0 hm)
    fun h1 ok e1 _ => fb_ite (fun _ => ok_refuse (a.w.ext (e0.trans e1)) (a.p.ext (e0.trans e1))) fun _ => ?_
  exact (fb_hashP _).bind fun h2 y e2 _ => (hk h2 ((e0.trans e1).trans e2) _ y).mono fun _ => by omega
theorem inner0_le : msz (({}, []) : Inner).1 + tsz (({}, []) : Inner).2 ≤ 3000000 := by
  have a : msz ({} : Msg) ≤ 0 := mk_le (Nat.le_refl 0)
  have b : tsz [] = 0 := rfl
  dsimp only; omega
theorem ok_fin (a : Live m U h s P) {n rid} : OK cd U m md (rfin U s n P rid) h 0 0 1423 := by
  unfold rfin
  refine fb_ite (fun _ => a.w) fun _ => (fb_tagHashes a a.p.shape.ring).bind fun h1 _ e1 _ =>
    (fb_wrap (a.ext e1) a.p.shape.ring (inner0_le) ?_ fun k hk => ?_).map
      fun h2 _ e2 _ => wputP (a.ext (e1.trans e2))
  · have := a.p.rk.1; have := a.p.seeds.1
    rw [List.length_append, List.length_map]; omega
  · rcases List.mem_append.1 hk with z | z
    · exact .inl ((a.p.seeds.2.1 k z).ext e1)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 z; exact .inr ((a.p.rk.2 u hu).ext e1)
theorem ok_handed (w : WInv m U h s) (p : PInv m U h P) {n tags} : OK cd U m md (rhanded U s n P tags) h 0 255 255 := by
  unfold rhanded
  refine fb_ite (fun _ => w) fun c => ?_
  have c := Classical.not_not.1 c
  have a : Live m U h s P := ⟨w, p, p.round.resolve_right fun e => by have := c.2.1; omega⟩
  have r := p.shape.peers P.round
  exact FB.bind (FB.each' (L := 255) (e := 0) (c := 1) (g := 1) r.len fun _ e1 j hj =>
    fb_getBit (q := .check (P.pk j) (.vtag j P.i P.th false) 64 (tags j)) fun hm =>
      ⟨(a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1 hm, rfl⟩) fun _ _ e _ => ok_refuse (w.ext e) (p.ext e)
theorem ok_echo (a : Live m U h s P) {n th nm sent len x g} {k : (Id → Vec) → RP K}
    (hk : ∀ h', Ext h h' → ∀ y, OK cd U m md (k y) h' 0 0 g) : OK cd U m md (echoIn U s n P th nm sent len x k) h 0 128 (g + 128) := by
  have z := at_G U P a.p.shape
  unfold echoIn
  exact (fb_checks (L := 128) (Nat.le_trans (List.length_filter_le _ _) z.1) fun j hj ne => a.pk (z.2 hj) ne).bind
    fun h1 ok e1 _ => fb_ite (fun _ => ok_refuse (a.w.ext e1) (a.p.ext e1)) fun _ =>
      ok_onOk (a.ext e1) fun _ => (hk h1 e1 _).mono fun _ => by omega
theorem ok_spread (a : Live m U h s P) {n th nm sent x g} {k : (Id → Vec) → RP K}
    (hk : ∀ h', Ext h h' → ∀ y, OK cd U m md (k y) h' 0 0 g) : OK cd U m md (spreadIn U s n P th nm sent x k) h 0 128 (g + 128) := by
  have z := at_G U P a.p.shape
  unfold spreadIn
  exact (fb_checks (L := 128) (Nat.le_trans (List.length_filter_le _ _) z.1) fun j hj ne => a.pk (z.2 hj) ne).bind
    fun h1 ok e1 _ => fb_ite (fun _ => ok_refuse (a.w.ext e1) (a.p.ext e1)) fun _ =>
      ok_onOk (a.ext e1) fun _ => (hk h1 e1 _).mono fun _ => by omega

theorem oldId_ne {i j : Fin 128} (h : i ≠ j) : oldId i ≠ oldId j := fun e => h (Fin.ext (congrArg (·.val) e :))
theorem old_add (j : Fin 128) : oldId j + 128 = newId j := Fin.ext (by
  have := j.isLt
  show (j.val + 128 % 256) % 256 = 128 + j.val
  omega)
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
theorem ent_le {v : Vec} {tg : List (Id × Bytes)} (h1 : vl v ≤ 80000) (h2 : tsz tg ≤ 4096) :
    msz (({ ent := v }, tg) : Inner).1 + tsz (({ ent := v }, tg) : Inner).2 ≤ 3000000 := by
  have := msz_mk .nil v .nil []; have z : vl Vec.nil = 0 := rfl
  show msz ⟨.nil, v, fun _ => .nil, fun _ => .nil, .nil, [], .nil, []⟩ + tsz tg ≤ _
  omega
theorem inner_le {y : Msg} {tg : List (Id × Bytes)} (h1 : msz y ≤ 2600000) (h2 : tsz tg ≤ 8192) :
    msz ((y, tg) : Inner).1 + tsz ((y, tg) : Inner).2 ≤ 3000000 := by dsimp only; omega
theorem ok_write (a : Live m U h s P) (hw : P.hd.kind = .keygen ∨ (P.hd.kind = .reshare ∧ P.i ∉ (U.par P.hd).S))
    {n rid k d e c g} (hg : 1551 ≤ g := by omega) : OK cd U m md (rwrite U s n P rid k d) h e c g := by
  unfold rwrite
  refine (fb_tagsFor a).bind fun h1 tg e1 T => ok_emit0 ?_ (ent_le (v := .nil) (Nat.zero_le _) T) (by omega)
  have b := a.ext e1
  exact ⟨⟨b.w.procs, disk_write b hw, b.w.eks⟩, b.p.same sameP (.inl rfl), b.r⟩
variable {cap : Caps} {E : Env}
attribute [local irreducible] form in
theorem ok_passed (a : Live m U h s P) (hk : (U.par P.hd).keeps P.i) {n rid cs first e c g} (hf : vl first ≤ 7852)
    (hg : 1551 ≤ g := by omega) : OK cd U m md (rpassed U cap E s n P rid cs first) h e c g := by
  unfold rpassed
  split
  · refine fb_ite (fun _ => FB.fail) fun _ => ?_
    have z : vl Vec.nil = 0 := rfl
    refine ok_emit0 ?_ (inner_le (mk_le (by omega)) (Nat.zero_le _)) (by omega)
    exact Live.keep (s := s) (a.same sameP) rfl rfl rfl
  · refine fb_ite (fun _ => FB.fail) fun _ => (fb_tagsFor a).bind fun h1 tg e1 T => ?_
    refine ok_emit0 ?_ (ent_le ?_ T) (by omega)
    · exact Live.keep (s := s) ((a.ext e1).same sameP) rfl rfl rfl
    · have := a.p.shape.K
      rw [load_len]; omega
  · next e =>
    split
    · exact ok_write a (.inr ⟨e, hk.1.resolve_left fun x => x e⟩)
    · exact FB.fail
theorem ok_last (a : Live m U h s P) {n x sum rc} : OK cd U m md (rlast U s n P x sum rc) h 0 128 131 := by
  unfold rlast
  refine ok_receive (c := 128) (g := 128) a fun _ e _ _ => ok_echo (g := 0) (a.ext e) fun _ e' _ => ?_
  split
  · exact wputP (a.ext (e.trans e'))
  · exact FB.fail
theorem ok_go (a : Live m U h s P) {P' : RProc K} (e : Same P P') {n th nm v y rid c g} (hv : vl v ≤ 80000)
    (hg : 1551 ≤ g := by omega) :
    OK cd U m md ((tagsFor U P' th nm y).bind fun tg => emit U s n P' rid ({ ent := v }, tg)) h 0 c g :=
  (fb_tagsFor (a.same e)).bind fun _ _ e1 T => ok_emit0 ((a.same e).ext e1) (ent_le hv T)
attribute [local irreducible] form valV readLong in
theorem ok_keygen (a : Live m U h s P) (hk : P.hd.kind = .keygen) {n rid cs x sum rc} :
    OK cd U m md (rkeygen U E s n P rid cs x sum rc) h 0 128 2003 := by
  unfold rkeygen
  refine fb_ite (fun _ => (ok_last a).mono fun _ => by omega) fun _ => ok_receive (c := 128) (g := 2000) a fun h1 e1 c th => ?_
  have a := a.ext e1
  refine fb_ite (fun _ => fb_ite (fun _ => ok_refuse a.w a.p) fun _ => ?_) fun _ => fb_ite (fun _ => ?_) fun _ =>
    fb_ite (fun _ => ?_) fun _ => ?_
  · exact ok_go a sameP (by rw [seed_len]; omega)
  · refine ok_echo (g := 1872) a fun _ e _ => FB.bind (FB.each' (L := 86) (e := 0) (c := 0) (g := 1) (by simp)
      fun _ _ l _ => fb_ro _) fun _ _ e' _ => ?_
    exact ok_go (a.ext (e.trans e')) sameP (by rw [tz_len]; omega)
  · refine ok_spread (g := 1872) a fun _ e y => ok_go (a.ext e) sameP ?_
    have b1 := valV_len (P.at U).G y 0 (MM.Share.groups (P.at U).f 2048)
    have b2 := tee_len E P.out P.share.sec (tieOf (cs.getD 23 .nil).word)
    have b3 := groups_le (P.at U).f 2048
    unfold vl at *; simp only [List.length_append]; omega
  · exact ok_echo (g := 1872) a fun _ e _ => fb_ite (fun _ => ok_refuse (a.ext e).w (a.ext e).p) fun _ =>
      by refine ok_write ?_ (.inl ?_) (by omega); exact (a.ext e).same sameP; exact hk
attribute [local irreducible] form valV readLong in
theorem ok_batch (a : Live m U h s P) {n rid cs x sum rc} : OK cd U m md (rbatch U s n P rid cs x sum rc) h 0 128 2003 := by
  unfold rbatch
  refine fb_ite (fun _ => a.w) fun _ => ok_receive (c := 128) (g := 2000) a fun _ e _ _ => fb_ite (fun _ => ?_) fun _ =>
    ok_echo (g := 1872) (a.ext e) fun _ e' _ => ?_
  · refine ok_spread (g := 1872) (a.ext e) fun _ e' y => ok_go (a.ext (e.trans e')) sameP ?_
    have := groups_le (P.at U).f 3840; have := groups_le (P.at U).f (2048 * P.hd.K); have := a.p.shape.K
    rw [valV_len]; omega
  · have b := a.ext (e.trans e')
    have q := b.p.setPsk b.r (ph := []) (l := []) rfl (fun _ x => nomatch x) fun _ z => nomatch z
    exact b.w.put (q.same sameP (.inr b.r)) rfl rfl rfl
theorem fb_vtags (a : Live m U h s P) {y o G} (r : Ring U P.hd P.i G) : FB cd U m md (fun _ _ => True) (vtags P y o G) h 0 0 255 :=
  FB.each' (L := 255) (e := 0) (c := 0) (g := 1) r.len fun _ e1 j hj =>
    (fb_eval ((a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1) (by cases o <;> rfl)).map fun _ _ _ _ => trivial
attribute [local irreducible] form vtags tagsFor in
theorem ok_begin (a : Live m U h s P) {n rid cs k ms I M} : OK cd U m md (rbegin U E s n P rid cs k ms I M) h 0 0 1044 := by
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
      ⟨c.1, List.mem_singleton.1 z ▸ c.2.2.1.2.2.1⟩).same sameP (.inr b.r)) rfl rfl rfl
  rcases List.mem_append.1 hx with z | z
  · exact b.p.psk.2.1 x z
  · exact List.mem_singleton.1 z ▸ (S.1.kd rfl).ext e6
theorem Live.over (a : Live m U h s P) {n t : Nat} {φ ψ : RPhase} {u} (hφ : P.phases[t]? = some φ) (e : ψ.I = φ.I) :
    WInv m U h (s.put n { P with phases := P.phases.set t ψ, unused := u }) :=
  a.w.put ((a.p.setPsk a.r (ph := P.phases.set t ψ) (l := P.psk) (by simp [a.p.psk.1]) a.p.psk.2.1 fun χ z =>
    (List.mem_or_eq_of_mem_set z).elim (a.p.bat χ) fun z => by
      rw [z, e]; exact a.p.bat φ (List.mem_of_getElem? hφ)).same sameP (.inr a.r)) rfl rfl rfl
attribute [local irreducible] vtags in
theorem ok_unseal (a : Live m U h s P) {φ tags} : OK cd U m md (runseal U s P φ tags) h 0 255 510 := by
  have r := a.p.shape.mates
  unfold runseal
  exact fb_ite (fun _ => a.w) fun _ => FB.bind (FB.each' (L := 255) (e := 0) (c := 1) (g := 1) r.len fun _ e1 j hj =>
    fb_getBit (q := .check (P.pk j) (.vtag j P.i φ.th1 none) 64 (tags j)) fun hm =>
      ⟨(a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1 hm, rfl⟩) fun _ _ e _ => fb_ite (fun _ => a.w.ext e) fun _ =>
    (fb_vtags (a.ext e) (a.p.shape.bound _)).map fun _ _ e' _ => a.w.ext (e.trans e')
theorem FB.fin {α β : Type} {p : BH K → α → Prop} {p' : BH K → β → Prop} {T : BP K α} {f : α → β} {e c g E C G}
    (H : FB cd U m md p T h e c g) (hf : ∀ h' x, Ext h h' → p' h' (f x)) (le : ¬ m → e ≤ E ∧ c ≤ C ∧ g ≤ G := by omega) :
    FB cd U m md p' (T.map f) h E C G := (H.map fun h' x y _ => hf h' x y).mono le
theorem fb_free {γ δ : Type} {f : γ → BP K δ} {l : List γ} (H : ∀ h' x, FB cd U m md (fun _ _ => True) (f x) h' 0 0 0) :
    FB cd U m md (fun _ _ => True) (RO.each f l) h 0 0 0 :=
  (FB.each' (L := l.length) (e := 0) (c := 0) (g := 0) (Nat.le_refl _) fun _ _ _ _ => H _ _).mono fun _ => by omega
attribute [local irreducible] form valV readLong picksOf shut shuts tagsFor checks in
theorem ok_online (a : Live m U h s P) {n cs k t φ x sum lk} (hφ : P.phases[t]? = some φ) :
    OK cd U m md (ronline U E s n P cs k t φ x sum lk) h 0 255 916 := by
  have lt : t < P.psk.length := a.p.psk.1 ▸ (List.getElem?_eq_some_iff.1 hφ).1
  have sk : Kd m h (P.psk.getD t 0) .sk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]; exact a.p.psk.2.1 _ (List.getElem_mem lt)
  have ck : ∀ {h'}, Ext h h' → ∀ {nm}, FB cd U m md (fun _ _ => True) (checks P.pk P.i φ.th nm (U.par P.hd).S x.x.com.ents x.tags) h' 0 255 255 :=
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
theorem ok_check (a : Live m U h s P) {rid φ j ys} : OK cd U m md (rcheck U s P rid φ j ys) h 0 0 255 := by
  have r := a.p.shape.mates
  unfold rcheck
  refine fb_ite (fun _ => a.w) fun _ => FB.fin (FB.each' (L := 255) (e := 0) (c := 0) (g := 1) (by rw [List.length_zipIdx]; exact r.len)
    fun _ e1 y hy => ?_) fun _ _ e => a.w.ext e
  refine fb_ite (fun _ => trivial) fun _ => ?_
  have z := r.mem y.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy))
  exact (fb_eval ((a.pk z.1 z.2).ext e1) rfl).map fun _ _ _ _ => trivial
attribute [local irreducible] shut in
theorem ok_free (a : Live m U h s P) {n t φ j b x e c g} (hφ : P.phases[t]? = some φ) : OK cd U m md (rfree s n P t φ j b x) h e c g := by
  unfold rfree
  refine fb_ite (fun _ => a.over hφ (by rfl)) fun _ => fb_ite (fun _ => a.w) fun _ => fb_ite (fun _ =>
    FB.fin (fb_free fun _ _ => fb_liftB _) fun _ _ e1 => ?_) fun _ => ok_refuse a.w a.p
  exact (a.ext e1).over hφ (by rfl)
theorem ok_inPhase (w : WInv m U h s) {n t e c g} {f : RProc K → Y → List Common → Key → RPhase → RP K}
    (H : ∀ P rid cs k φ, Live m U h s P → P.phases[t]? = some φ → OK cd U m md (f P rid cs k φ) h e c g) :
    OK cd U m md (inPhase s n t f) h e c g := by
  unfold inPhase; split
  · next P z =>
    split
    · next r _ _ hφ => exact fb_ite (fun _ => w) fun _ => H _ _ _ _ _ ⟨w, w.procs _ (List.mem_of_getElem? z), by rw [r]; rfl⟩ hφ
    · exact w
  · exact w

theorem fb_tag {k nm a b th x t} (hk : Kd m h k .pair) : FB cd U m md (fun _ _ => True) (getBit (.check k (.echo nm a b th x) 32 t)) h 0 1 1 :=
  fb_getBit (q := .check k (.echo nm a b th x) 32 t) fun hm => ⟨hk hm, rfl⟩
theorem fb_runHash {k rid a b} (hk : Kd m h k .pair) : FB cd U m md (fun _ _ => True) (runHash k rid a b) h 0 0 2 :=
  (fb_derive hk rfl).bind fun _ _ _ z => fb_eval z rfl
theorem fb_printed {k st} (hk : Kd m h k .pair) : FB cd U m md (fun _ _ => True) (printed k st) h 0 0 2 :=
  (fb_runHash hk).map fun _ _ _ _ => trivial
theorem fb_agrees {k st} (hk : Kd m h k .pair) : FB cd U m md (fun _ _ => True) (agrees k st) h 0 1 2 := by
  unfold agrees; split
  · exact (fb_derive hk rfl).bind fun _ _ _ z => ((fb_eval z rfl).map fun _ _ _ _ => trivial).mono fun _ => by omega
  · exact (fb_tag hk).mono fun _ => by omega
  · exact ((fb_runHash hk).map fun _ _ _ _ => trivial).mono fun _ => by omega
  · exact ((fb_eval hk rfl).map fun _ _ _ _ => trivial).mono fun _ => by omega
theorem fb_ticketed {k st tk} (hk : Kd m h k .pair) : FB cd U m md (fun _ _ => True) (ticketed k st tk) h 0 1 1 := by
  unfold ticketed; split
  · exact fb_tag hk
  · trivial
theorem fb_told {k} (hk : Kd m h k .pair) : FB cd U m md (fun _ _ => True) (told k) h 0 0 1 :=
  ⟨hk, fun _ => ⟨Nat.le_refl _, Nat.le_refl _, gc_le _⟩, fun a _ => by cases a <;> trivial⟩
section
variable {pk : Id → Nat} {G : List Id} (hl : G.length ≤ 128) (H : ∀ l ∈ G, Kd m h (pk l) .pair)
include hl H
theorem fb_notes {cx me who} : FB cd U m md (fun _ _ => True) (notes pk cx me who G) h 0 0 128 :=
  FB.each' (L := 128) (e := 0) (c := 0) (g := 1) hl fun _ e l x => (fb_eval ((H l x).ext e) rfl).map fun _ _ _ _ => trivial
theorem fb_vouched {f cx me i slots} : FB cd U m md (fun _ _ => True) (vouched pk f cx me i G slots) h 0 128 128 :=
  (FB.each' (L := 128) (e := 0) (c := 1) (g := 1) hl fun _ e l x => fb_tag ((H l x).ext e)).map fun _ _ _ _ => trivial
end
attribute [local irreducible] notes vouched agrees printed ticketed told runHash in
theorem fb_hearOn {c d me name pk x} (H : ∀ l ∈ fellows c me, Kd m h (pk l) .pair) :
    FB cd U m md (fun _ _ => True) (hearOn agrees c d me name pk x) h 0 200 500 := by
  have hl : (fellows c me).length ≤ 128 := Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_map]; exact parties_len c)
  have X : ∀ {h'}, Ext h h' → ∀ l ∈ fellows c me, Kd m h' (pk l) .pair := fun e l y => (H l y).ext e
  cases x with
  | row =>
    exact FB.bind (FB.each' (L := 128) (e := 0) (c := 0) (g := 2) hl fun _ e l y => (fb_runHash (X e l y)).map fun _ _ _ _ => trivial)
      fun _ _ e _ => (fb_hashP _).bind fun _ _ e1 _ => (fb_hashP _).bind fun _ _ e2 _ =>
        ((fb_notes hl (X ((e.trans e1).trans e2))).map fun _ _ _ _ => trivial).mono fun _ => by omega
  | accuse st tk =>
    refine fb_ite (fun _ => trivial) fun z => ?_
    have k := H _ (Classical.not_not.1 z).2.2.1
    exact (fb_ticketed k).bind fun _ _ e _ => fb_ite (fun _ => trivial) fun _ => (fb_agrees (k.ext e)).bind fun _ _ e1 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_printed (k.ext (e.trans e1))).bind fun _ _ e2 _ => fb_ite (fun _ => trivial) fun _ =>
      (fb_hashP _).bind fun _ _ e3 _ => (fb_hashP _).bind fun _ _ e4 _ =>
        ((fb_notes hl (X ((((e.trans e1).trans e2).trans e3).trans e4))).map fun _ _ _ _ => trivial).mono fun _ => by omega
  | witness i j dg t =>
    refine fb_ite (fun _ => trivial) fun z => ?_
    have z := Classical.not_not.1 z
    refine (fb_hashP _).bind fun _ _ e _ => (fb_tag (X e _ z.1)).bind fun _ _ e1 _ => fb_ite (fun _ => trivial) fun _ =>
      ((fb_notes (by split <;> simp) fun l y => ?_).map fun _ _ _ _ => trivial).mono fun _ => by omega
    split at y
    · cases y
    · next ne => exact List.mem_singleton.1 y ▸ X (e.trans e1) _ (z.2.2.resolve_left ne)
  | «show» st slots =>
    refine fb_ite (fun _ => trivial) fun z => ?_
    have k := H _ (Classical.not_not.1 z).2.2.1
    exact (fb_hashP _).bind fun _ _ e _ => (fb_hashP _).bind fun _ _ e1 _ => (fb_vouched hl (X (e.trans e1))).bind fun _ _ e2 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_printed (k.ext ((e.trans e1).trans e2))).bind fun _ _ e3 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_agrees (k.ext (((e.trans e1).trans e2).trans e3))).bind fun _ _ e4 _ =>
      fb_ite (fun _ => trivial) fun _ => (fb_told (k.ext ((((e.trans e1).trans e2).trans e3).trans e4))).mono fun _ => by omega
  | held i dg slots =>
    exact fb_ite (fun _ => trivial) fun _ => (fb_hashP _).bind fun _ _ e _ =>
      ((fb_vouched hl (X e)).map fun _ _ _ _ => trivial).mono fun _ => by omega
attribute [local irreducible] hearOn in
theorem fb_hear (w : WInv m U h s) {p name x} : FB cd U m md (fun _ _ => True) (rhear U s p name x) h 0 200 500 := by
  unfold rhear rhearBy; split
  · next d e =>
    refine fb_ite (fun _ => fb_hearOn fun l y => ?_) fun _ => trivial
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_filter.1 y).1
    exact w.disk p d (List.mem_of_find?_eq_some e) j hj fun z => of_decide_eq_true (List.mem_filter.1 y).2 (z ▸ rfl)
  · trivial

end E2E.SK.P
