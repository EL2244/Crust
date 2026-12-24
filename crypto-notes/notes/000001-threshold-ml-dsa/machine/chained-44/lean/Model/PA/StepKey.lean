import Model.PA.StepWrite
namespace E2E.PA
open Lean.Grind MM Fields Classical Skel
open MM.Share (groups)

variable {U : Setup} {E : Env} {cap : Caps} {s : World} {h : VH} {t n : Nat} {P : Proc} {ns : Id → Nat} {cs : List Common}
attribute [local irreducible] readLong

theorem at_S (hk : P.hd.kind ≠ .reshare) (th : Th) :
    P.at U n th = ⟨n, P.i, (U.par P.hd).S, (U.par P.hd).f, (U.par P.hd).C, P.link, th⟩ := by
  simp only [Proc.at, if_neg hk]

theorem getD_last (c : Common) {m : Nat} (hm : cs.length = m) : (cs ++ [c]).getD m .nil = c := by
  subst hm; simp [List.getD_eq_getElem?_getD]

theorem ents_of (I : Core U E s h) {r : Rid} (hr : s.runs[n]? = some r) {i : Id} {e : Id → Vec} {nm th}
    (own : EntFact U E s h n r i i th (e i) nm)
    (tags : ∀ j ∈ (U.par r.hd).S, j ≠ i → (U.par r.hd).C j = false → (⟨n, nm, j, i, th, e j⟩ : PTag) ∈ s.tags) :
    ∀ j ∈ (U.par r.hd).hon (U.par r.hd).S, EntFact U E s h n r j i th (e j) nm := fun j hj => by
  by_cases y : j = i
  · subst y; exact own
  · obtain ⟨r', a, b⟩ := I.tags _ (tags j (mem_hon.1 hj).1 y (mem_hon.1 hj).2)
    cases Option.some.inj (a.symm.trans hr)
    exact b

theorem Static.hon_S (H : Static U s P) (hk : P.hd.kind ≠ .reshare) (np : ¬ (U.par P.hd).pk) : P.i ∈ (U.par P.hd).hon (U.par P.hd).S := by
  have a := H.place
  have b : (U.par P.hd).places = (U.par P.hd).S := by
    unfold Par.places; rw [(par_ok H.head).N_nil hk np, List.append_nil]
  exact mem_hon.2 ⟨b ▸ a.1, a.2.1⟩

theorem keygen_nophase (F : PostFact U E s h n ⟨P.hd, P.name, ns⟩ P cs) (hk : P.hd.kind = .keygen) : P.phases = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun φ x => Kind.noConfusion (hk.symm.trans (F.ph φ x).1)

theorem inv_form (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = some cs)
    (hk : P.hd.kind = .keygen) {w : What} {v v' : Vec} {c : Common} {tags : List PTag}
    (hs : SaneStep h (.form n P.i w) (.vec v)) (hv : LenOk w v) (fresh : spread w → ∀ u, ¬ h.Formed n P.i w u)
    (new : ∀ s' h', Grow s h s' h' → h'.Formed n P.i w v → AtRun s' n P.i { P with cs := some (cs ++ [c]), sent := v' } →
      (cs.length = 22 → h'.Formed n P.i .seed v') ∧ (cs.length = 23 → h'.Formed n P.i (tzW (U.par P.hd) (cs ++ [c])) v') ∧
      (23 ≤ cs.length → TieOk (.tie (tieC (cs ++ [c])))) ∧
      (cs.length = 24 → EntFact U E s' h' n ⟨P.hd, P.name, ns⟩ P.i P.i (cs ++ [c], none) v' .T) ∧
      (∀ x ∈ tags, TagFact U E s' h' x) ∧ FormFact U s' n P.i w) :
    Inv U E (s.put t { P with cs := some (cs ++ [c]), sent := v' } tags) ((.form n P.i w, .vec v) :: h) cap := by
  have F := ((I.1.procs t P hP).run n ns hr).2.2.2 cs hc
  have hph := keygen_nophase F hk
  have e := ext_cons hs
  obtain ⟨c0, p1, p2, p3⟩ := F.pass
  have nb : ∀ {Q : Prop}, P.hd.kind = .batch → Q := fun y => Kind.noConfusion (hk.symm.trans y)
  have ln : (cs ++ [c]).length = cs.length + 1 := by simp
  refine ⟨I.1.post hP hr hph (fun c' y => by rw [hc] at y; cases y; exact List.prefix_append _ _) e rfl rfl
    (pars_other fun _ e => by cases e) (fun _ y => y) (fun _ _ y => y) fun g A => ?_,
    I.2.other I.1.bounded (fun _ ⟨_, _, _, _, _, e, _⟩ => by cases e) rfl rfl rfl⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := new _ _ g List.mem_cons_self A
  refine ⟨⟨⟨c0, e.passed p1, p2.trans (List.prefix_append _ _), p3⟩, fun _ z => a1 (by omega), fun _ z => a2 (by omega),
    fun _ z => a3 (by omega), fun _ z => a4 (by omega), fun y => nb y, fun y => nb y, fun y => nb y, nil_ph hph, nil_apart hph⟩,
    fun y hy => ?_, fun y hy => ?_, fun m i w' u sp y => ?_, fun _ y => Or.inl y, fun _ _ y => Or.inl y⟩
  · rcases List.mem_append.1 hy with z | z
    · exact Or.inr (a5 y z)
    · exact Or.inl z
  · rcases List.mem_cons.1 hy with z | z
    · subst z; exact Or.inr ⟨hv, a6⟩
    · exact Or.inl z
  · rcases formed_cons y with ⟨z1, z2⟩ | z
    · cases z1; cases z2
      refine Or.inr fun u' y' => ?_
      rcases formed_cons y' with ⟨_, z2⟩ | z
      · cases z2; rfl
      · exact absurd z (fresh sp u')
    · exact Or.inl z

theorem tieOk_tie {w : Word} (x : TieOk w) : TieOk (.tie (tieOf w)) := by cases w <;> first | exact x | exact x.elim

theorem two_ones {l : List FP} (hl : 2 ≤ l.length) (a : l.getD 0 0 = 1) (b : l.getD 1 0 = 1) : (l.drop 0).take 2 = [1, 1] := by
  match l, hl with
  | x :: y :: _, _ => simp at a b; simp [a, b]

theorem safe_keygenPost (I : Inv U E s h cap) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns)) (hc : P.cs = some cs)
    (hk : P.hd.kind = .keygen) (x) : Safe E cap (keygenPost U E s t P n ns cs x) h (Keeps U E cap) := by
  have F0 := I.1.procs t P hP
  have R := F0.run n ns hr
  have F := R.2.2.2 cs hc
  have ok := par_ok F0.st.head
  have nr : P.hd.kind ≠ .reshare := fun y => Kind.noConfusion (hk.symm.trans y)
  have np : ¬ (U.par P.hd).pk := not_pk fun y => Kind.noConfusion (hk.symm.trans y)
  have me := F0.st.hon_S nr np
  have G := I.general
  obtain ⟨c0, p1, p2, p3⟩ := F.pass
  have legal : ∀ w, LegalForm E h (U.par P.hd) n P.i c0 w → Legal E h cap (.form n P.i w) := fun w y =>
    ⟨G.1, G.2.1, G.2.2, _, c0, I.1.par R.1, p1, y⟩
  have pre := List.prefix_append cs [x.com]
  unfold keygenPost
  simp only [at_S nr]
  split
  · rename_i l
    split
    · exact safe_refuse I hP none
    refine safe_askVec (legal _ hk) fun v hv hs => inv_form I hP hr hc hk hs hv (fun y => y.elim) fun s' h' g f A =>
      ⟨fun _ => f, fun y => by omega, fun y => by omega, fun y => by omega, fun y hy => ?_, trivial⟩
    obtain ⟨j, rfl⟩ := mem_mkTags hy
    exact ⟨_, g.run R.1, f, _, _, A, rfl, List.prefix_refl _⟩
  split
  · rename_i _ l
    refine safe_onOk I hP fun e he => ?_
    obtain ⟨e1, wd, _, own, fit, tg⟩ := echo_ok he
    subst e1
    have all := ents_of (nm := .omega) I.1 R.1 (e := x.com.ents) (th := (cs, none))
      ⟨own ▸ F.k23 hk l, P, cs, ⟨t, ns, hP, hr, rfl⟩, hc, List.prefix_refl _⟩ tg
    have er : rhoC (U.par P.hd) (cs ++ [x.com]) = rhoOf (valV (U.par P.hd).S x.com.ents (12, 0)).p := by
      unfold rhoC; rw [getD_last _ l]
    have ed : ((cs ++ [x.com]).getD 22 .nil).sum = (cs.getD 22 .nil).sum := by rw [getD_prefix pre (n := 22) (by omega)]
    rw [← er, ← ed]
    refine safe_askVec (legal (tzW (U.par P.hd) (cs ++ [x.com]))
        ⟨hk, ⟨_, _, fun j y => (all j y).1, shortP_all ok fit, er⟩, fun j ρ' d' v y => ?_⟩) fun v hv hs =>
      inv_form I hP hr hc hk hs hv (fun _ u y => ?_) fun s' h' g f A =>
      ⟨fun y => by omega, fun _ => f, fun _ => ?_, fun y => by omega, fun y hy => ?_, _, _, A, rfl, by simp [l], rfl, rfl⟩
    · obtain ⟨_, P', c, ⟨t', ns', hP', hr', ei⟩, hc', ln, _, eD⟩ := I.1.calls _ y
      have F' := I.1.procs t' P' hP'
      have ehd : P'.hd = P.hd := congrArg Rid.hd (Option.some.inj ((F'.run n ns' hr').1.symm.trans R.1))
      have hj := F'.st.hon_S (ehd ▸ nr) (ehd ▸ np)
      rw [ehd, ei] at hj
      obtain ⟨_, P'', c', A'', hc'', pr⟩ := all j hj
      rw [I.1.atRun_unique (P' := P'') hP' hr' (by rw [ei]; exact A''), hc'] at hc''; cases hc''
      rw [eD, ed, getD_prefix pr (n := 22) (by show 22 < cs.length; omega)]
    · obtain ⟨_, P', c, A', hc', ln, _⟩ := I.1.calls _ y
      rw [I.1.atRun_unique hP hr A', hc] at hc'; cases hc'; omega
    · unfold tieC; rw [getD_last _ l]; exact tieOk_tie wd
    · obtain ⟨j, rfl⟩ := mem_mkTags hy
      exact ⟨_, g.run R.1, ⟨v, f, rfl⟩, _, _, A, rfl, List.prefix_refl _⟩
  split
  · rename_i _ _ l
    refine safe_onOk I hP fun e he => ?_
    obtain ⟨own, fit, tg⟩ := spread_ok he
    have all := ents_of (nm := .Tz) I.1 R.1 (e := e) (th := (cs, none))
      ⟨⟨_, F.k24 hk l, own⟩, P, cs, ⟨t, ns, hP, hr, rfl⟩, hc, List.prefix_refl _⟩ tg
    have ch : ∀ j, ∃ v, j ∈ (U.par P.hd).hon (U.par P.hd).S →
        h.Formed n j (tzW (U.par P.hd) cs) v ∧ e j = syms (U.par P.hd).f v P.i := fun j => by
      by_cases y : j ∈ (U.par P.hd).hon (U.par P.hd).S
      · exact let ⟨v, z⟩ := (all j y).1; ⟨v, fun _ => z⟩
      · exact ⟨.nil, fun z => absurd z y⟩
    obtain ⟨vv, hvv⟩ := Classical.axiomOfChoice ch
    have l1 : P.sent.q.length = 1024 := (I.1.calls _ (F.k24 hk l)).1.2
    rw [show (At.mk n P.i (U.par P.hd).S (U.par P.hd).f (U.par P.hd).C P.link (cs, none)).f = (U.par P.hd).f from rfl, l1] at fit
    have first := firstQ_of_fit (m' := 0) (j := P.i) (v := vv) ok fit fun j y => ⟨(hvv j y).2, (I.1.calls _ (hvv j y).1).1.2⟩
    have g23 := getD_prefix pre (n := 23) (by omega)
    have e1 : tzW (U.par P.hd) (cs ++ [x.com]) = tzW (U.par P.hd) cs := by
      unfold tzW rhoC; rw [g23, getD_prefix pre (n := 22) (by omega)]
    have e2 : tieC (cs ++ [x.com]) = tieC cs := by unfold tieC; rw [g23]
    have T : ∀ s' h' v i, Grow s h s' h' → h'.Formed n P.i (.tee (tieC cs)) v →
        EntFact U E s' h' n ⟨P.hd, P.name, ns⟩ P.i i (cs ++ [x.com], none)
          ⟨v.p, (valV (U.par P.hd).S e (0, groups (U.par P.hd).f 1024)).q ++ v.q⟩ .T := fun s' h' v i g f =>
      ⟨vv, _, v, by rw [show tzW _ _ = _ from e1]; exact g.ext.all fun j y => (hvv j y).1, first, by simp [valV, tab],
        by rw [show tieC _ = _ from e2]; exact f, rfl⟩
    refine safe_askVec (legal (.tee (tieC cs)) ⟨hk, F.tie hk (by omega), fun j V' v y => ?_⟩) fun v hv hs =>
      inv_form I hP hr hc hk hs hv (fun y => y.elim) fun s' h' g f A =>
      ⟨fun y => by omega, fun y => by omega, fun _ => e2 ▸ F.tie hk (by omega), fun _ => T s' h' v _ g f, fun y hy => ?_,
        _, _, A, rfl, by simp [l], e2.symm⟩
    · obtain ⟨_, P', c, ⟨t', ns', hP', hr', ei⟩, hc', ln, eV⟩ := I.1.calls _ y
      have F' := I.1.procs t' P' hP'
      have ehd : P'.hd = P.hd := congrArg Rid.hd (Option.some.inj ((F'.run n ns' hr').1.symm.trans R.1))
      have hj := F'.st.hon_S (ehd ▸ nr) (ehd ▸ np)
      rw [ehd, ei] at hj
      obtain ⟨_, P'', c', A'', hc'', pr⟩ := all j hj
      rw [I.1.atRun_unique (P' := P'') hP' hr' (by rw [ei]; exact A''), hc'] at hc''; cases hc''
      rw [eV]; unfold tieC; rw [getD_prefix pr (n := 23) (by show 23 < cs.length; omega)]
    · obtain ⟨j, rfl⟩ := mem_mkTags hy
      exact ⟨_, g.run R.1, T s' h' v _ g f⟩
  split
  · rename_i _ _ _ l
    refine safe_onOk I hP fun e he => ?_
    obtain ⟨_, _, _, own, fit, tg⟩ := echo_ok he
    split
    · exact safe_refuse I hP none
    rename_i kt
    obtain ⟨k1, k2, _⟩ := Decidable.not_not.1 kt
    have all := ents_of (nm := .T) I.1 R.1 (e := e) (th := (cs, none)) (own ▸ F.k25 hk l) tg
    obtain ⟨e0, _, _, a0, _⟩ := all _ me
    have ch : ∀ j, ∃ v : Vec, j ∈ (U.par P.hd).hon (U.par P.hd).S → h.Formed n j (.tee (tieC cs)) v ∧
        FirstQ (U.par P.hd) e0 1024 j (e j).q ∧ ∀ u, (e j).p.getD (0 + 0 + u) 0 = v.p.getD (0 + u) 0 := fun j => by
      by_cases y : j ∈ (U.par P.hd).hon (U.par P.hd).S
      · obtain ⟨e', Q, v, b1, b2, b3, b4, b5⟩ := all j y
        refine ⟨v, fun _ => ⟨b4, ?_, fun u => ?_⟩⟩
        · rw [b5]; exact (b2.congr fun i z => I.1.once _ _ (.tz _ _) _ _ trivial (a0 i z) (b1 i z)).append b3 _
        · rw [b5]
      · exact ⟨.nil, fun z => absurd z y⟩
    obtain ⟨vv, hvv⟩ := Classical.axiomOfChoice ch
    have lg := longQ_of_fit ok fit (Nat.le_add_right _ _) fun j y => (hvv j y).2.1
    have sh := shortP_of_fit ok (v := vv) (o := 0) (lo := 0) (n := 2) fit (by show _ ≤ 51; omega)
      fun j y u _ => (hvv j y).2.2 u
    rw [List.drop_zero (l := Vec.p _), two_ones (by simp [valV, tab]) k1 k2] at sh
    have d : (cs.getD 22 .nil).sum = dC P.hd.kind (cs ++ [x.com]) := by
      unfold dC; rw [if_pos hk, getD_prefix pre (by omega)]
    have e2 : tieC (cs ++ [x.com]) = tieC cs := by unfold tieC; rw [getD_prefix pre (n := 23) (by omega)]
    have d' : dC .keygen (cs ++ [x.com]) = (cs.getD 22 .nil).sum := by rw [d, hk]
    rw [d]
    refine safe_write I hP hr p1 (p2.trans pre) p3 (keygen_nophase F hk) (fun c y => by rw [hc] at y; cases y; exact pre)
      (Or.inl ⟨hk, by simp [l], e2 ▸ F.tie hk (by omega), ?_⟩)
    unfold LegalStore
    rw [if_pos (show (U.par P.hd).kind = .keygen from hk)]
    rw [← d, d']
    refine ⟨e0, vv, _, tieC cs, a0, lg, fun j y => (hvv j y).1, sh, ?_⟩
    dsimp only
  · exact safe_lastEcho I hP x

end E2E.PA
