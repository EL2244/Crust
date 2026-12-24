import Model.SKC.LaW2
namespace E2E.SKC.W
open Lean.Grind MM Fields Classical Skel E2E.PC
open E2E.PA (AtRun tieC)
open MM.Share (groups)
variable {U : Setup} {cap : Caps} {E : Env} {s : World} {h : VH} {tab : TieTab} {fr : FR} {t n : Nat} {P : Proc} {ns : Id → Nat}
  {cs : List Common}
attribute [local irreducible] readLong

theorem late_snoc {r c} (L : Late U s h tab n r cs) (hl : 24 ≤ cs.length) : Late U s h tab n r (cs ++ [c]) := by
  unfold Late
  rw [List.take_append_of_le_length (by omega), PA.getD_prefix (List.prefix_append cs [c]) (by omega)]
  exact L

theorem along_write (W : WI U s h tab fr) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns))
    {k d} (hle : ∀ c, P.cs = some c → c <+: cs)
    (late : P.hd.kind = .keygen → Late U s h tab n ⟨P.hd, P.name, ns⟩ cs)
    (role : P.hd.kind = .reshare → P.p.1 = P.hd.newDesc ∧ P.i = newId P.p.2) (st : StoreW U s h tab n d) :
    Along (write U s t P n ns cs k d) h (KW U tab fr) := by
  unfold write; split
  · exact along_refuse W hP
  rename_i hd
  have hd : s.disk P.p = none := Decidable.not_not.1 hd
  intro a _
  refine W.put (P' := { P with cs := some cs, sent := .nil }) hP rfl
    ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨cs, rfl, hle c x⟩⟩ (.inl rfl) (fun p d x => ?_)
    (fun _ x => List.mem_cons_of_mem _ x) fun g A => ⟨fun m ns' c x y => ?_, fun x hx => ?_, fun m i p k' d' x => ?_,
      fun _ x => .inl x, fun _ _ _ x => .inl x⟩
  · show E2E.upd s.disk P.p _ p = some d
    rw [PA.upd_ne _ _ fun y => by rw [y, hd] at x; cases x]; exact x
  · cases (show P.run = some (m, ns') from x).symm.trans hr
    cases y
    exact ⟨fun y _ => g.late (late y), fun _ => ⟨_, PA.upd_self _ _ _, rfl⟩, role⟩
  · rcases List.mem_append.1 hx with y | y
    · obtain ⟨j, rfl⟩ := PA.mem_mkTags y
      exact .inr ⟨nofun, fun _ => ⟨_, ns, _, ⟨t, ns, A, hr, rfl⟩, hr, PA.upd_self _ _ _, rfl⟩⟩
    · exact .inl y
  · rcases stored_cons x with e | e
    · cases e; exact .inr (g.storeW st)
    · exact .inl e

theorem atId_old (d : Nat) (m : Fin 128) : atId d (oldId m) = (d, m) :=
  Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt m.isLt))
theorem newId_inj {a b : Fin 128} (e : newId a = newId b) : a = b := by
  have := congrArg Fin.val e
  exact Fin.ext (by simp only [newId] at this; omega)

theorem along_lastEcho (I : PA.Inv U E s h cap) (W : WI U s h tab fr) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns))
    (hc : P.cs = some cs) (hk : (P.hd.kind = .keygen ∧ 26 ≤ cs.length) ∨ P.hd.kind = .reshare) {x} :
    Along (lastEcho U s t P n cs x) h (KW U tab fr) := by
  unfold lastEcho
  refine along_onOk W hP fun e he => ?_
  obtain ⟨_, _, _, _, _, tg⟩ := PA.echo_ok he
  have F := I.1.procs t P hP
  have R := (F.run n ns hr).1
  obtain ⟨_, w2, w3⟩ := W.procs t P hP n ns cs hr hc
  obtain ⟨dk, d1, d2⟩ := w2 hk
  have mk : MarkW U s P.p := by
    refine ⟨dk, d1, fun i hi => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hi
    obtain ⟨m1, m2⟩ := List.mem_filter.1 hm
    have bad : (U.com P.p.1).bad m = false := by
      unfold Cmt.bad; cases c : (U.com P.p.1).cor m
      · simp
      · simp [c] at m2
    rw [atId_old]
    have other : ∀ j, j ∈ (P.at U n (cs, none)).G → j ≠ P.i → (U.par P.hd).C j = false →
        (∀ P' : Proc, P'.hd = P.hd → PA.Static U s P' → P'.i = j → P'.p = (P.p.1, m)) →
        ∃ dk', s.disk (P.p.1, m) = some dk' ∧ dk'.name = dk.name := fun j a b c pp => by
      obtain ⟨P', ns', dk', ⟨t', ns'', b1, b2, b3⟩, b4, b5, b6⟩ := (W.tags _ (tg j a b c)).2 rfl
      have F' := I.1.procs t' P' b1
      have eq := Option.some.inj ((F'.run n ns' b4).1.symm.trans R)
      injection eq with e1 e2 e3
      exact ⟨dk', pp P' e1 F'.st b3 ▸ b5, by rw [b6, d2, e1, e2, e3]; rfl⟩
    rcases hk with ⟨kg, _⟩ | kr
    · have nr : P.hd.kind ≠ .reshare := fun y => Kind.noConfusion (kg.symm.trans y)
      have role : ∀ P' : Proc, P'.hd = P.hd → PA.Static U s P' → P'.p.1 = P.hd.desc ∧ P'.i = oldId P'.p.2 := fun P' e H => by
        rcases H.role with ⟨_, b1, b2⟩ | ⟨b, _⟩ | ⟨b, _⟩
        · exact ⟨e ▸ b1, b2⟩
        · exact absurd (e ▸ kg) b
        · exact absurd (e ▸ b) nr
      obtain ⟨r1, r2⟩ := role P rfl F.st
      by_cases c : oldId m = P.i
      · have : m = P.p.2 := PA.oldId_inj (c.trans r2)
        exact ⟨dk, by rw [this]; exact d1, rfl⟩
      · refine other (oldId m) ?_ c (by rw [PA.par_C_old, ← r1]; exact bad) fun P' e H y => ?_
        · rw [PA.at_S nr]
          exact List.mem_map.2 ⟨m, by
            rw [PA.W_plain (U := U) (PA.not_pk (by rw [show (U.par P.hd).kind = .keygen from kg]; nofun)),
              F.st.head.2.2.2.1 kg, ← r1]; exact m1, rfl⟩
        · obtain ⟨q1, q2⟩ := role P' e H
          exact Prod.ext (q1.trans r1.symm) (PA.oldId_inj (q2.symm.trans y))
    · obtain ⟨r1, r2⟩ := w3 kr
      by_cases c : newId m = P.i
      · have : m = P.p.2 := newId_inj (c.trans r2)
        exact ⟨dk, by rw [this]; exact d1, rfl⟩
      · refine other (newId m) ?_ c (by rw [PA.par_C_new, ← r1]; exact bad) fun P' e H y => ?_
        · simp only [Proc.at, Setup.par, if_pos kr]
          exact List.mem_map.2 ⟨m, by rw [← r1]; exact m1, rfl⟩
        · rcases H.role with ⟨b, _⟩ | ⟨_, _, b⟩ | ⟨_, b1, b2⟩
          · exact Kind.noConfusion ((e ▸ b : P.hd.kind = .keygen).symm.trans kr)
          · have := congrArg Fin.val (b.symm.trans y)
            have := P'.p.2.isLt
            simp only [oldId, newId] at *; omega
          · exact Prod.ext (b1.trans (e ▸ r1.symm)) (newId_inj (b2.symm.trans y))
  split
  · refine W.put (P' := { P with dead := true }) hP rfl ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c x => ⟨c, x, List.prefix_refl _⟩⟩
      (.inl rfl) (fun _ _ x => x) (fun _ x => x) fun g _ =>
      ⟨g.procW (W.procs t P hP), fun _ x => .inl x, fun _ _ _ _ _ x => .inl x, fun p x => ?_, fun _ _ _ x => .inl x⟩
    by_cases c : p = P.p
    · subst c; exact .inr (g.markW mk)
    · have x : E2E.upd s.mark P.p true p = true := x
      rw [PA.upd_ne _ _ c] at x; exact .inl x
  · exact along_fail

theorem along_passed (I : PA.Inv U E s h cap) (W : WI U s h tab fr) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns))
    (hc : P.cs = none) {x o first} (hs : SaneStep h (.reply n P.i x) (.out (.pass o cs first))) :
    Along (passed U cap s t P n ns cs first) ((.reply n P.i x, .out (.pass o cs first)) :: h) (KW U tab fr) := by
  have F := I.1.procs t P hP
  have R := (F.run n ns hr).1
  obtain ⟨R', hR', len, keeps, _⟩ := hs
  cases Option.some.inj (hR'.symm.trans (I.1.par R))
  have W1 : WI U s ((.reply n P.i x, .out (.pass o cs first)) :: h) tab fr := W.call nostoreL
  have le : ∀ {v}, Le P { P with cs := some cs, sent := v } :=
    ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c y => by rw [hc] at y; cases y⟩
  unfold passed
  split
  · rename_i kg
    have l22 := len.trans (PA.stop_keygen (R := U.par P.hd) kg _)
    split
    · exact along_fail
    · exact W1.light hP rfl le (.inl rfl) rfl rfl (fun _ x => .inl x)
        (.inr (.inr (.inr ⟨kg, fun c y => by cases y; omega⟩)))
  · rename_i kb
    split
    · exact along_fail
    · exact along_askVec fun _ => (W1.call nostoreL).light hP rfl le (.inl rfl) rfl rfl
        (tags_other nofun nofun) (.inr (.inr (.inl kb)))
  · rename_i kr
    have nk : ∀ {Q : Prop}, P.hd.kind = .keygen → Q := fun y => Kind.noConfusion (kr.symm.trans y)
    split
    · refine along_write W1 hP hr (fun c y => by rw [hc] at y; cases y) nk (fun _ => ?_) ⟨_, R, nk⟩
      rcases F.st.role with ⟨b, _⟩ | ⟨_, _, b⟩ | ⟨_, b⟩
      · exact nk b
      · exact absurd (F.st.place.2.2.2 (PA.not_pk (by rw [show (U.par P.hd).kind = .reshare from kr]; nofun))
          (by rw [b]; exact P.p.2.isLt)) (keeps.1.resolve_left fun y => y kr)
      · exact b
    · exact along_fail

theorem along_keygenPost (I : PA.Inv U E s h cap) (W : WI U s h tab fr) (hP : s.procs[t]? = some P) (hr : P.run = some (n, ns))
    (hc : P.cs = some cs) (hk : P.hd.kind = .keygen) (x : Reply) {fr' : FR}
    (hf : fr' = fr ∨ (cs.length = 22 ∧ (x.com.sum.Len (2902, 2902) ∧ x.com.word = .none) ∧
      ∀ m r d, fr' m = some (r, d) → fr m = some (r, d) ∨ (m = n ∧ d = x.com.sum))) :
    Along (keygenPost U E s t P n ns cs x) h (KW U tab fr') := by
  have F0 := I.1.procs t P hP
  have R := F0.run n ns hr
  have F := R.2.2.2 cs hc
  have ok := PA.par_ok F0.st.head
  have nr : P.hd.kind ≠ .reshare := fun y => Kind.noConfusion (hk.symm.trans y)
  have me := F0.st.hon_S nr (PA.not_pk (by rw [show (U.par P.hd).kind = .keygen from hk]; nofun))
  have pre := List.prefix_append cs [x.com]
  have ln : (cs ++ [x.com]).length = cs.length + 1 := by simp
  have le : ∀ {v}, Le P { P with cs := some (cs ++ [x.com]), sent := v } :=
    ⟨rfl, rfl, rfl, rfl, fun _ x => x, fun c y => by rw [hc] at y; cases y; exact ⟨_, rfl, pre⟩⟩
  have pw := (W.procs t P hP n ns cs hr hc).1 hk
  have mid : ∀ {w v v' tg}, (∀ s', ∀ y ∈ tg ++ s.tags, y ∈ s.tags ∨ TagW s' y) → cs.length < 25 →
      (∀ s' h', G s h tab s' h' tab → s'.procs[t]? = some { P with cs := some (cs ++ [x.com]), sent := v' } →
        Late U s' h' tab n ⟨P.hd, P.name, ns⟩ (cs ++ [x.com])) →
      WI U (s.put t { P with cs := some (cs ++ [x.com]), sent := v' } tg) ((.form n P.i w, .vec v) :: h) tab fr :=
    fun a l b => W.put hP rfl le (.inl rfl) (fun _ _ y => y) (fun _ y => List.mem_cons_of_mem _ y) fun g A =>
      ⟨fun m ns' c y z => by
        cases (show P.run = some (m, ns') from y).symm.trans hr
        cases z
        exact ⟨fun _ _ => b _ _ g A, fun y => y.elim (fun z => by omega) fun z => absurd z nr, fun z => absurd z nr⟩,
       a _, fun _ _ _ _ _ y => .inl ((stored_cons y).resolve_left nofun), fun _ y => .inl y, fun _ _ _ y => .inl y⟩
  unfold keygenPost
  simp only [PA.at_S nr]
  split
  · rename_i l
    split
    · rename_i c
      rcases hf with e | e
      · exact e ▸ along_refuse W hP
      · exact absurd e.2.1 c
    refine along_askVec fun v => W.put hP rfl le (.inl rfl) (fun _ _ y => y) (fun _ y => List.mem_cons_of_mem _ y) fun g A =>
      ⟨fun m ns' c _ z => ?_, fun y hy => ?_, fun _ _ _ _ _ y => .inl ((stored_cons y).resolve_left nofun), fun _ y => .inl y,
        fun m r d y => ?_⟩
    · cases z
      exact ⟨fun _ y => by omega, fun y => y.elim (fun z => by omega) fun z => absurd z nr, fun z => absurd z nr⟩
    · rcases List.mem_append.1 hy with z | z
      · obtain ⟨j, rfl⟩ := PA.mem_mkTags z
        exact .inr ⟨fun _ => ⟨by show (cs ++ [x.com]).length = 23; omega, _, _, ⟨t, ns, A, hr, rfl⟩, rfl, List.prefix_refl _⟩, nofun⟩
      · exact .inl z
    · rcases hf with e | e
      · exact .inl (e ▸ y)
      · rcases e.2.2 m r d y with z | ⟨rfl, rfl⟩
        · exact .inl z
        · exact .inr ⟨_, g.run R.1, hk, P.i, me, _, _, ⟨t, ns, A, hr, rfl⟩, rfl, by omega, by rw [PA.getD_last _ l]⟩
  rename_i n22
  cases hf.resolve_right fun e => n22 e.1
  split
  · rename_i l
    refine along_onOk W hP fun e he => ?_
    obtain ⟨e1, _, _, own, fit, tg⟩ := PA.echo_ok he
    subst e1
    have all := PA.ents_of (nm := .omega) I.1 R.1 (e := x.com.ents) (th := (cs, none))
      ⟨own ▸ F.k23 hk l, P, cs, ⟨t, ns, hP, hr, rfl⟩, hc, List.prefix_refl _⟩ tg
    refine along_askVec fun v => mid (fun _ => tags_other nofun nofun) (by omega) fun s' h' g A => ⟨fun j hj => ?_,
      _, g.all fun j hj => (all j hj).1, by rw [PA.getD_last _ l]; exact PA.shortP_all ok fit⟩
    rw [List.take_left' l]
    by_cases y : j = P.i
    · exact ⟨_, _, ⟨t, ns, A, hr, y.symm⟩, rfl, pre⟩
    · exact g.held ((W.tags _ (tg j (PA.mem_hon.1 hj).1 y (PA.mem_hon.1 hj).2)).1 rfl).2
  split
  · rename_i _ l
    exact along_onOk W hP fun e _ => along_askVec fun v => mid (fun _ => tags_other nofun nofun) (by omega) fun _ _ g _ =>
      g.late (late_snoc (pw (by omega)) (by omega))
  split
  · rename_i _ _ l
    refine along_onOk W hP fun e he => ?_
    obtain ⟨_, _, _, own, fit, tg⟩ := PA.echo_ok he
    split
    · exact along_refuse W hP
    rename_i kt
    obtain ⟨_, _, k4⟩ := Decidable.not_not.1 kt
    have all := PA.ents_of (nm := .T) I.1 R.1 (e := e) (th := (cs, none)) (own ▸ F.k25 hk l) tg
    have ch : ∀ j, ∃ v : Vec, j ∈ (U.par P.hd).hon (U.par P.hd).S → h.Formed n j (.tee (tieC cs)) v ∧ (e j).p = v.p ∧
        ∀ u, (e j).q.getD (groups (U.par P.hd).f 1536 + u) 0 = v.q.getD u 0 := fun j => by
      by_cases y : j ∈ (U.par P.hd).hon (U.par P.hd).S
      · obtain ⟨e', Q, v, _, _, b3, b4, b5⟩ := all j y
        refine ⟨v, fun _ => ⟨b4, by rw [b5], fun u => ?_⟩⟩
        have b3 : Q.length = groups (U.par P.hd).f 1536 := b3
        rw [b5, ← b3]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
      · exact ⟨.nil, fun z => absurd z y⟩
    obtain ⟨vv, hvv⟩ := Classical.axiomOfChoice ch
    have L := pw (by omega)
    refine along_write W hP hr (fun c y => by rw [hc] at y; cases y; exact pre) (fun _ => late_snoc L (by omega))
      (fun z => absurd z nr) ⟨_, R.1, fun _ => ⟨cs, vv, by omega, rfl, L, fun j y => (hvv j y).1, And.intro (fun u hu =>
        ⟨valAt ptP (U.par P.hd).S (fun j => (e j).p) (2 + u),
         valAt ptQ (U.par P.hd).S (fun j => (e j).q) (groups (U.par P.hd).f 1536 + u),
         ⟨_, fun j y => by rw [(hvv j y).2.1], PA.fit_valAt (PA.distP ok) (PA.len_S ok) (fit.1 _ (Nat.zero_le _) (by show _ < 88; omega))⟩,
         ⟨_, fun j y => (hvv j y).2.2 _, PA.fit_valAt (PA.distQ ok) (PA.len_S ok) (fit.2 _ (Nat.zero_le _) (by show _ < _ + 86; omega))⟩, ?_⟩)
        ⟨P.i, P, cs, ⟨t, ns, hP, hr, rfl⟩, hc, List.take_prefix 24 cs⟩⟩⟩
    have := k4 u hu
    simp only [valV, List.getD_eq_getElem?_getD, List.getElem?_drop] at this
    simp only [← List.getD_eq_getElem?_getD] at this
    rw [PA.getD_tab _ _ (by omega), PA.getD_tab _ _ (by omega)] at this
    exact this
  · obtain ⟨c0, _, p2, p3⟩ := F.pass
    have := p2.length_le
    rw [p3.1, PA.stop_keygen (R := U.par P.hd) hk] at this
    exact along_lastEcho I W hP hr hc (.inl ⟨hk, by omega⟩)

end E2E.SKC.W
