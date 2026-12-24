import Model.AX.Fair1
namespace E2E.AX.F
open MM Classical Skel E2E.RO E2E.AK E2E.SK E2E.SK.F
variable {K : Kem1} {cd : Codec} {m : Prop} {md : Bool} {X : Cx} {U : Setup} {h : BH K} {s : RWorld K} {P : RProc K}

def Sent (h : BH K) (sv : Nat) (tk : Tk) (i : Id) (x : Id × K.CT × Nat) : Prop :=
  (∃ p, (.enc sv tk i x.1 p, .ct x.2.1 x.2.2) ∈ h) ∨ ∃ e, (.encTo sv tk i x.1 e, .ct x.2.1 x.2.2) ∈ h
theorem Sent.ext {h' : BH K} {sv tk i x} (a : Sent h sv tk i x) (e : Ext h h') : Sent h' sv tk i x :=
  a.imp (·.imp fun _ => e.mem) (·.imp fun _ => e.mem)
/-- The draw and the ciphertexts of a process are those of its party and task. -/
def Tie (m : Prop) (h : BH K) (p : Party) (hd : Head) (name : Option Y) (i : Id) (sv : Nat) (cts : List (Id × K.CT × Nat)) : Prop :=
  p = partyAt hd i ∧ Rt m h 3 sv p ∧ ∀ x ∈ cts, (hd.kind = .keygen → i.val < 128 ∧ x.1.val < 128) ∧ Sent h sv (hd, name) i x
theorem Tie.ext {h' : BH K} {p hd name i sv cts} (a : Tie m h p hd name i sv cts) (e : Ext h h') : Tie m h' p hd name i sv cts :=
  ⟨a.1, a.2.1.ext e, fun x y => ⟨(a.2.2 x y).1, (a.2.2 x y).2.ext e⟩⟩
structure PInv (m : Prop) (U : Setup) (h : BH K) (P : RProc K) : Prop where
  shape : SK.F.Shape U P.p P.hd P.i
  cts : P.cts.length ≤ 255 ∧ (∀ x ∈ P.cts, x.1 ≠ P.i) ∧ ∀ j ∈ keyPlaces (U.par P.hd) P.i, ∃ x ∈ P.cts, x.1 = j
  own : ∀ x ∈ P.cts, Kd m h x.2.2 .out ∧ ∃ q, (q, .ct x.2.1 x.2.2) ∈ h
  sv : Kd m h P.sv .sv
  pk : ∀ j ∈ (U.par P.hd).places, j ≠ P.i → (P.rid.isSome ∨ j ∉ keyPlaces (U.par P.hd) P.i) → Kd m h (P.pk j) .pair
  cs : P.cs.isSome → P.rid.isSome
  sk : P.rid.isSome → P.round ≠ 2 → Kd m h P.sk .sk
  round : P.rid.isSome ∨ P.round = 1
  rk : P.rk.length ≤ 255 ∧ ∀ x ∈ P.rk, Kd m h x.2 .run
  seeds : P.seeds.length ≤ 64 ∧ (∀ x ∈ P.seeds, Kd m h x .seed) ∧
    (P.rid.isSome → P.hd.kind = .batch → P.i ∈ (U.par P.hd).D → P.seeds.length = nPairs (U.par P.hd))
  psk : P.psk.length = P.phases.length ∧ (∀ x ∈ P.psk, Kd m h x .sk) ∧ (P.phases.length ≠ 0 → P.rid.isSome)
  bat : ∀ φ ∈ P.phases, P.hd.kind = .batch ∧ φ.I.length ≤ 4
  tie : Tie m h P.p P.hd P.name P.i P.sv P.cts
structure WInv (m : Prop) (U : Setup) (h : BH K) (s : RWorld K) : Prop where
  procs : ∀ P ∈ s.procs, PInv m U h P
  disk : ∀ p, ∀ d ∈ s.disk p, DInv m U h p d
  eks : ∀ p e, s.eks p = some e → K.ok e = true

section
variable {h' : BH K}
theorem PInv.ext (a : PInv m U h P) (e : Ext h h') : PInv m U h' P :=
  ⟨a.shape, a.cts, fun x hx => ⟨(a.own x hx).1.ext e, let ⟨q, y⟩ := (a.own x hx).2; ⟨q, e.mem y⟩⟩, a.sv.ext e,
   fun j x y z => (a.pk j x y z).ext e, a.cs, fun x y => (a.sk x y).ext e, a.round, ⟨a.rk.1, fun x y => (a.rk.2 x y).ext e⟩,
   ⟨a.seeds.1, fun x y => (a.seeds.2.1 x y).ext e, a.seeds.2.2⟩, ⟨a.psk.1, fun x y => (a.psk.2.1 x y).ext e, a.psk.2.2⟩, a.bat, a.tie.ext e⟩
theorem WInv.ext (a : WInv m U h s) (e : Ext h h') : WInv m U h' s :=
  ⟨fun P x => (a.procs P x).ext e, fun p d x j y z => (a.disk p d x j y z).ext e, a.eks⟩
def Same (P P' : RProc K) : Prop :=
  (P'.p, P'.name) = (P.p, P.name) ∧ P'.hd = P.hd ∧ P'.i = P.i ∧ P'.cts = P.cts ∧ P'.sv = P.sv ∧ P'.pk = P.pk ∧ P'.rid = P.rid ∧ P'.sk = P.sk ∧
    P'.round = P.round ∧ P'.rk = P.rk ∧ P'.seeds = P.seeds ∧ P'.psk = P.psk ∧ P'.phases = P.phases
theorem PInv.same {P' : RProc K} (a : PInv m U h P) (e : Same P P') (c : P'.cs = P.cs ∨ P.rid.isSome) : PInv m U h P' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := e
  obtain ⟨e1, e0⟩ := Prod.mk.inj e1
  exact ⟨e1 ▸ e2 ▸ e3 ▸ a.shape, by rw [e2, e3, e4]; exact a.cts, e4 ▸ a.own, e5 ▸ a.sv, e2 ▸ e3 ▸ e6 ▸ e7 ▸ a.pk,
    fun x => e7 ▸ c.elim (fun y => a.cs (y ▸ x)) id, by rw [e7, e8, e9]; exact a.sk, by rw [e7, e9]; exact a.round, e10 ▸ a.rk,
    by rw [e2, e3, e7, e11]; exact a.seeds, by rw [e7, e12, e13]; exact a.psk, by rw [e2, e13]; exact a.bat,
    by rw [e0, e1, e2, e3, e4, e5]; exact a.tie⟩
/-- New handles for the sums of phases. -/
theorem PInv.setPsk (a : PInv m U h P) (r : P.rid.isSome) {ph : List RPhase} {l : List Nat} (e : l.length = ph.length)
    (k : ∀ x ∈ l, Kd m h x .sk) (b : ∀ φ ∈ ph, P.hd.kind = .batch ∧ φ.I.length ≤ 4) : PInv m U h { P with phases := ph, psk := l } :=
  ⟨a.shape, a.cts, a.own, a.sv, a.pk, a.cs, a.sk, a.round, a.rk, a.seeds, ⟨e, k, fun _ => r⟩, b, a.tie⟩
theorem WInv.put (a : WInv m U h s) {t : RWorld K} {n : Nat} {P' : RProc K} (hP : PInv m U h P')
    (e1 : t.procs = s.procs.set n P') (e2 : t.disk = s.disk) (e3 : t.eks = s.eks) : WInv m U h t :=
  ⟨fun X x => by
    rcases List.mem_or_eq_of_mem_set (e1 ▸ x) with y | y
    · exact a.procs X y
    · exact y ▸ hP, e2 ▸ a.disk, e3 ▸ a.eks⟩
theorem WInv.keep (a : WInv m U h s) {t : RWorld K} (e1 : t.procs = s.procs) (e2 : t.disk = s.disk) (e3 : t.eks = s.eks) :
    WInv m U h t := ⟨e1 ▸ a.procs, e2 ▸ a.disk, e3 ▸ a.eks⟩
end
theorem fb_eval {k : Nat} {c : KCall K} {x : HK} (hk : Kd m h k x) (hc : c.kind = some x) (nd : x ≠ .dr := by exact nofun) :
    FB cd X m md (fun _ _ => True) (getBig (.eval k c)) h 0 0 1 :=
  fb_getBig (q := .eval k c) fun hm => ⟨⟨hc ▸ hk hm, by rw [hc]; exact Option.some_ne_none _⟩, fun e => absurd (Option.some.inj (hc.symm.trans e)) nd⟩
theorem fb_derive {k : Nat} {c : KCall K} {o : HK} (hk : Kd m h k .pair) (hc : c.makes = some (.pair, o)) :
    FB cd X m md (fun h' n => Kd m h' n o) (getH (.derive k c)) h 0 0 1 :=
  (fb_getH (q := .derive k c) fun hm => ⟨⟨_, o, hc, hk hm⟩, up_pair (hk hm)⟩).imp fun _ _ _ z =>
    z.1.kd (show c.makes.map (·.2) = _ by rw [hc]; rfl)
theorem fb_tree {k d : Nat} {p} {c : KCall K} {x o : HK} (hk : Kd m h k x) (hc : c.makes = some (x, o)) (r : Rt m h d k p) (u : p ∉ X.gone)
    (hd : d ≤ 4 := by omega) : FB cd X m md (fun h' n => Kd m h' n o ∧ Rt m h' (d + 1) n p) (getH (.derive k c)) h 0 0 1 :=
  (fb_getH (q := .derive k c) fun hm => ⟨⟨x, o, hc, hk hm⟩, r.up u hm hd⟩).imp fun _ _ e z =>
    ⟨z.1.kd (show c.makes.map (·.2) = _ by rw [hc]; rfl), fun hm => by
      obtain ⟨l, y⟩ := r.ext e hm
      exact ⟨c :: l, by unfold chain; rw [z.1 hm]; dsimp only; rw [y]; rfl⟩⟩
theorem fb_mkTags {pk : Id → Nat} {i th} {l : List (Tn × Id × Vec)} {L : Nat} (hl : l.length ≤ L)
    (H : ∀ x ∈ l, Kd m h (pk x.2.1) .pair) : FB cd X m md (fun _ tg => tsz tg ≤ 32 * L) (mkTags pk i th l) h 0 0 L :=
  ((FB.each (Q := fun _ _ (y : Id × Bytes) => y.2.length = 32) (e := 0) (c := 0) (g := 1) (fun _ _ _ _ a _ => a) hl
    fun _ e x hx => (fb_eval ((H x hx).ext e) rfl).map fun _ _ _ _ => take_length _ _).imp fun _ tg _ z => by
      rw [tsz_le fun x hx => let ⟨_, _, y⟩ := z.2.1 x hx; y, z.1]; omega).mono fun _ => by omega
theorem fb_checks {pk : Id → Nat} {i th nm} {snd : List Id} {e tags} {L : Nat} (hl : (snd.filter (· ≠ i)).length ≤ L)
    (H : ∀ j ∈ snd, j ≠ i → Kd m h (pk j) .pair) : FB cd X m md (fun _ _ => True) (checks pk i th nm snd e tags) h 0 L L :=
  ((FB.each' (e := 0) (c := 1) (g := 1) hl fun _ x j hj => fb_getBit (q := .check (pk j) (.echo nm j i th (e j)) 32 (tags j))
    fun hm => ⟨(H j (List.mem_filter.1 hj).1 (of_decide_eq_true (List.mem_filter.1 hj).2)).ext x hm, rfl⟩).map
      fun _ _ _ _ => trivial).mono fun _ => by omega

theorem fb_fetch {R : Par} {i rid} {pk : Id → Nat} {rk : List (Id × Nat)} (h1 : rk.length ≤ 255) (h2 : R.S.length ≤ 128)
    (H1 : ∀ x ∈ rk, Kd m h x.2 .run) (H2 : ∀ j ∈ R.S, j ≠ i → Kd m h (pk j) .pair) :
    FB cd X m md (fun _ _ => True) (fetch R i rid pk rk) h 0 0 21166 := by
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
  have one : ∀ (b : Bool) h', Ext h h' → FB cd X m md (fun _ _ => True) (RO.each (fun c : Nat × Lab × Id × Id => getBig (K := K)
      (.eval c.1 (if c.2.1 = .late then .late rid c.2.2.1 c.2.2.2 b else .strm c.2.1 c.2.2.1 c.2.2.2 b))) calls) h' 0 0 10583 :=
    fun b h' x => (FB.each' (e := 0) (c := 0) (g := 1) len fun h2 y c hc => by
      have := kind c hc
      split
      · next z => rw [if_pos z] at this; exact fb_eval (this.ext (x.trans y)) rfl
      · next z => rw [if_neg z] at this; exact fb_eval (this.ext (x.trans y)) rfl).mono fun _ => by omega
  exact (one false h (.refl h)).bind fun h' _ x _ => ((one true h' x).map fun _ _ _ _ => trivial).mono fun _ => by omega

abbrev OK (cd : Codec) (X : Cx) (U : Setup) (m : Prop) (md : Bool) (T : RP K) (h : BH K) (e c g : Nat) : Prop :=
  FB cd X m md (fun h' r => WInv m U h' r.2) T h e c g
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
theorem Live.put (a : Live m U h s P) {t : RWorld K} {n : Nat} {P' : RProc K} (e : Same P P') (e1 : t.procs = s.procs.set n P')
    (e2 : t.disk = s.disk) (e3 : t.eks = s.eks) : WInv m U h t := a.w.put (a.p.same e (.inr a.r)) e1 e2 e3

theorem ok_refuse (w : WInv m U h s) (p : PInv m U h P) {n j e c g} : OK cd X U m md (rrefuse s n P j) h e c g := by
  refine w.put ?_ rfl rfl rfl; exact p.same same (.inl rfl)
theorem ok_onOk (a : Live m U h s P) {n v e c g} {k : (Id → Vec) → RP K} (hk : ∀ y, OK cd X U m md (k y) h e c g) :
    OK cd X U m md (ronOk s n P v k) h e c g := by
  cases v with
  | drop => exact Live.put a same rfl rfl rfl
  | complain j => exact Live.put a same rfl rfl rfl
  | ok y => exact hk y
theorem fb_tagsFor (a : Live m U h s P) {th nm x} : FB cd X m md (fun _ tg => tsz tg ≤ 4096) (tagsFor U P th nm x) h 0 0 128 := by
  have g := at_G U P a.p.shape
  refine fb_mkTags (L := 128) ?_ fun y hy => ?_
  · rw [List.length_map]; exact Nat.le_trans (List.length_filter_le _ _) g.1
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact a.pk (g.2 (List.mem_filter.1 hj).1) (of_decide_eq_true (List.mem_filter.1 hj).2)
theorem fb_tagHashes (a : Live m U h s P) {y w G} (r : Ring U P.hd P.i G) :
    FB cd X m md (fun _ _ => True) (tagHashes P y w G) h 0 0 510 :=
  FB.each' (L := 255) (e := 0) (c := 0) (g := 2) r.len fun _ e1 j hj =>
    (fb_derive ((a.pk (r.mem j hj).1 (r.mem j hj).2).ext e1) rfl).bind fun _ _ _ z => (fb_eval z rfl).map fun _ _ _ _ => trivial
theorem fb_wrap (a : Live m U h s P) {y w G} (r : Ring U P.hd P.i G) {x : Inner} {hs : List Nat} (hx : msz x.1 + tsz x.2 ≤ 3000000)
    (hl : hs.length ≤ 400) (hh : ∀ k ∈ hs, Kd m h k .seed ∨ Kd m h k .run) :
    FB cd X m md (fun h' u => Kd m h' u.2.1 .sk) (wrap P y w G x hs) h 0 0 913 := by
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
    OK cd X U m md (emit U s n P rid x hs) h e c g := by
  refine FB.mono (e := 0) (c := 0) (g := 1423) ?_ fun _ => by omega
  unfold emit
  refine (fb_tagHashes a (by split; exact a.p.shape.peers _; exact Ring.nil)).bind fun h1 hh' e1 _ =>
    (fb_wrap (a.ext e1) (a.p.shape.peers _) hx hl fun k hk => .inl ((hh k hk).ext e1)).map fun h2 u e2 S => ?_
  have q := a.p.ext (e1.trans e2)
  refine (a.w.ext (e1.trans e2)).put ?_ rfl rfl rfl
  exact ⟨q.shape, q.cts, q.own, q.sv, q.pk, q.cs, fun _ _ => S, .inl a.r, q.rk, q.seeds, q.psk, q.bat, q.tie⟩
theorem ok_emit0 (a : Live m U h s P) {n rid} {x : Inner} (hx : msz x.1 + tsz x.2 ≤ 3000000) {e c g} (hg : 1423 ≤ g := by omega) :
    OK cd X U m md (emit U s n P rid x) h e c g := ok_emit (hs := []) a hx (Nat.zero_le _) (fun _ z => absurd z List.not_mem_nil) hg
theorem ok_receive (a : Live m U h s P) {n x sum rc c g} {k : Common → Y → RP K}
    (hk : ∀ h', Ext h h' → ∀ y z, OK cd X U m md (k y z) h' 0 c g) : OK cd X U m md (receive U s n P x sum rc k) h 0 c (g + 3) := by
  unfold receive
  refine (fb_ro _).bind fun h0 _ e0 _ => FB.bind (p := fun _ _ => True) (e := 0) (c := 0) (g := 1)
    (fb_ite (fun _ => trivial) fun ne => fb_getBit (q := .sum _ _) fun hm => (a.p.sk a.r ne).ext e0 hm)
    fun h1 ok e1 _ => fb_ite (fun _ => ok_refuse (a.w.ext (e0.trans e1)) (a.p.ext (e0.trans e1))) fun _ => ?_
  exact (fb_hashP _).bind fun h2 y e2 _ => (hk h2 ((e0.trans e1).trans e2) _ y).mono fun _ => by omega

end E2E.AX.F
