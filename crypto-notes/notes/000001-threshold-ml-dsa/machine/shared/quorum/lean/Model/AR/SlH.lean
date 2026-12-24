import Model.AR.SlG
set_option linter.unusedSimpArgs false
namespace E2E.AR.Se
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist E2E.AR
variable {K : Kem1} {s b d : ISt K} {α β : Type} {R : α → β → Prop} {c : Cx} {x : SB K} {z : RW K} {σ : Sh K}
attribute [local irreducible] unifT ISt.send ISt.call

noncomputable def sendK (bx : ISt K → BQ K → KP K (BA K × ISt K)) : List AK.Await → ISt K → KP K (ISt K)
  | [], s => .ret s
  | e :: l, s => (bx s e.call).bind fun r => match r.1 with | .big _ => sendK bx l r.2 | _ => Prog.fail
theorem sendL_E {bx nk cm} {γ : Type} (a : γ) (F : γ × SB K → Rat) : ∀ (l : List AK.Await) (x : SB K),
    ((AK.sendL l (.ret a)).run (kx bx nk cm) x).E F =
      ((sendK bx l x.1).run (kem0 K nk cm) x.2.toKSt).E fun r => F (a, (r.1, { x.2 with toKSt := r.2 }))
  | [], x => by simp only [AK.sendL, sendK, Prog.run, E_pure]
  | e :: l, x => by
    rw [AK.sendL, AK.lowB, low_E (q := e.call) trivial, sendK, Prog.E_run_bind]
    refine E_congr _ fun r => ?_
    obtain ⟨⟨u, s⟩, k⟩ := r
    cases u <;> first | exact sendL_E a F l _ | simp [Prog.fail, Prog.run]
theorem sendK_early (bx) : ∀ (l : List AK.Await) (s : ISt K), sendK (RO.early bx) l s = sendK bx l s
  | [], _ => rfl
  | e :: l, s => by simp only [sendK, sendK_early bx l]; rw [early_eq (q := e.call) rfl]
noncomputable def hotL (L : AK.LSt K) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat)) : List AK.Await := (l.filter fun x => L.hot x.2).map (⟨th, i, w, l, ·⟩)
noncomputable def coldL (L : AK.LSt K) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat)) : List AK.Await :=
  L.cold ++ (l.filter fun x => L.shut x.2).map (⟨th, i, w, l, ·⟩)
theorem runs_vkey {bx nk cm th i w l} (x : SB K) : Runs nk cm (ks bx nk cm x (.vkey th i w l))
    ((bx x.1 (.vkey th i w l)).bind fun r => (sendK bx (hotL x.2.L th i w l) r.2).bind fun s => .ret (r.1, s)) x.2
    { x.2.L with cold := coldL x.2.L th i w l } := fun F => by
  have e : AK.boxL x.2.L (.q (.vkey th i w l)) = AK.low (.q (.vkey th i w l)) fun a => AK.sendL (hotL x.2.L th i w l)
    (.ret (.a a, { x.2.L with cold := coldL x.2.L th i w l })) := rfl
  simp only [ks, ksA, E_bind, E_map, e, low_E (q := .vkey th i w l) trivial, sendL_E, Prog.E_run_bind, Prog.run, E_pure]; rfl

def kOf (s : ISt K) (e : AK.Await) : GK K := (s.name e.x.2, .vtag e.x.1 e.i e.th e.w)
structure Sd (s b : ISt K) (l : List AK.Await) (G : KN K → Prop) : Prop where
  fr : Fr s b
  eq : b = { s with ro := b.ro, opened := b.opened, priv := b.priv }
  wk : Wk b
  due : b.due = []
  priv : ∀ k u, look b.priv k = some u → look s.priv k = some u ∨ ∃ e ∈ l, k = kOf s e
  op : ∀ u, (look b.opened u).isSome → (look s.opened u).isSome ∨ u.opens = some .tag ∨ G u
  sent : ∀ e ∈ l, (look b.priv (kOf s e)).isSome
theorem pc_sends (cd : Codec) (t pd) (G : KN K → Prop) : ∀ (l : List AK.Await) (s : ISt K), Wk s → s.due = [] →
    (∀ e ∈ l, isVal (s.name e.x.2) = false) → (∀ m, G m → (∀ e ∈ s.pend, e.sk ≠ m) ∧ ∀ e ∈ pd, e.sk ≠ m) →
    (∀ b, Fr s b → b.names = s.names → b.due = [] → ∀ e ∈ l, ∀ m ∈ dueAt b (kOf s e), G m) →
    PC (fun b b' => b' = re b t pd ∧ Sd s b l G) (sendK (boxI cd true) l s) (sendK (boxI cd true) l (re s t pd))
  | [], s, W, hd, _, _, _ => .ret ⟨rfl, .refl s, rfl, W, hd, fun _ _ q => .inl q, fun _ q => .inl q, nofun⟩
  | e :: l, s, W, hd, nv, hG, hD => by
    have n0 := nv e List.mem_cons_self
    have g0 := hD s (.refl s) rfl hd e List.mem_cons_self
    have ev : ∀ s' : ISt K, s'.name e.x.2 = s.name e.x.2 → boxI cd true s' e.call =
        s'.send cd (s.name e.x.2) (.vtag e.x.1 e.i e.th e.w) fun s u => .ret (.big u, s) := fun s' q => by
      simp only [AK.Await.call, boxI, q]
      generalize s.name e.x.2 = n at n0
      cases n <;> first | rfl | cases n0
    simp only [sendK]
    rw [ev s rfl, ev (re s t pd) rfl]
    refine PC.bind (R := fun r r' => ∃ u, r.1 = .big u ∧ r' = (.big u, re r.2 t pd) ∧ Sn s r.2 (kOf s e))
      (pc_send cd t pd W n0 (fun m hm => ?_) fun b a S => .ret ⟨a, rfl, rfl, S⟩) ?_
    · rw [List.filter_eq_nil_iff.2 fun d q => by simpa using (hG m (g0 m hm)).1 d q,
        List.filter_eq_nil_iff.2 fun d q => by simpa using (hG m (g0 m hm)).2 d q]
    rintro ⟨_, b⟩ _ ⟨u, rfl, rfl, S⟩
    dsimp only at S ⊢
    have en : b.names = s.names := by rw [S.eq]
    have ep : b.pend = s.pend := by rw [S.eq]
    have ek : kOf b = kOf s := by funext a; simp only [kOf, ISt.name, en]
    have nm : b.name = s.name := by funext a; simp only [ISt.name, en]
    intro st k f g H H0
    refine pc_sends cd t pd G l b S.wk (S.due hd) (fun a q => nm ▸ nv a (List.mem_cons_of_mem _ q)) (ep ▸ hG)
      (fun d F q o a ha => ek ▸ hD d (S.fr.trans F) (q.trans en) o a (List.mem_cons_of_mem _ ha)) st k f g (fun d d' ⟨q, T⟩ => H d d' ⟨q,
        S.fr.trans T.fr, by rw [T.eq, S.eq], T.wk, T.due, fun k v a => ?_, fun v a => ?_, fun a ha => ?_⟩) H0
    · rcases T.priv k v a with a | ⟨a, ha, q⟩
      · exact (S.priv k v a).imp_right fun q => ⟨e, List.mem_cons_self, q⟩
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, ek ▸ q⟩
    · refine (T.op v a).elim (fun a => ?_) .inr
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 a
      have sr : v.opens = some .seed ∨ v.opens = some .run → (look s.opened v).isSome := fun q =>
        (S.new v a q).resolve_right fun ⟨d, hd, m, _⟩ => (hG _ (g0 _ m)).1 d hd rfl
      rcases S.wk.opened v y hy with q | ⟨_, _, _, _, _, rfl, _⟩
      · rcases (opens_cases q).2 with q | q | q
        · exact .inl (sr (.inl q))
        · exact .inl (sr (.inr q))
        · exact .inr (.inl q)
      · exact ((S.vk ..).1 a).imp_right fun m => .inr (g0 _ m)
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact bx_isSome T.fr.priv S.sent
      · exact ek ▸ T.sent a ha

theorem zip_of {γ δ : Type} : ∀ {l : List γ} {r : List δ}, r.length = l.length → ∀ a ∈ r, ∃ y, (y, a) ∈ l.zip r
  | _, [], _, _, ha => nomatch ha
  | y :: l, u :: r, h, a, ha => (List.mem_cons.1 ha).elim (fun q => ⟨y, q ▸ List.mem_cons_self⟩) fun q =>
      let ⟨v, m⟩ := zip_of (l := l) (Nat.succ.inj h) a q; ⟨v, List.mem_cons_of_mem _ m⟩
theorem pair_sec {n : KN K} (h : isPair n = true) : isVal n = false := by cases n <;> first | rfl | cases h
theorem tri_vkey (hs : Same x z) (so : Sound x) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat))
    (one : ∀ ids u, .vk th i w ids u ∈ x.1.names → look x.1.opened (.vk th i w ids u) = none → ∃ r : List (Id × KN K),
      r.length = l.length ∧ (∀ e ∈ (l.map fun a => (a.1, x.1.name a.2)).zip r, CompN x th i w e.1 e.2) ∧
      ids = r.map (·.1) ∧ u = r.map (·.2))
    (keys : ∀ e ∈ l, e.2 < x.1.names.length ∧ (isVal (x.1.name e.2) = true ∨ isPair (x.1.name e.2) = true)) (warm : WarmAt x th w) :
    Tri c No (getH (.vkey th i w l)) (loc c.cd c.nk c.cm σ (getH (.vkey th i w l))) x z fun k y k' v =>
      k' = k ∧ SealStep x z y v ∧ VkeyOut x z th i w l k y v := fun f g H D H3 H4 => by
  have hot : ∀ e ∈ hotL x.2.L th i w l, ∃ y ∈ l, e = ⟨th, i, w, l, y⟩ ∧ isPair (x.1.name y.2) = true ∧ Hot x (x.1.name y.2) := fun e he => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
    obtain ⟨a, b⟩ := List.mem_filter.1 hy
    have p := (keys y a).2.resolve_left fun v => by rw [(so.val_not v).1] at b; cases b
    exact ⟨y, a, rfl, p, (so.hot_iff p).1.1 b⟩
  have lg : LGrow x.1.names.length x.2.L { x.2.L with cold := coldL x.2.L th i w l } :=
    { LGrow.refl x.1.names.length x.2.L with
      cool := fun e he => (List.mem_append.1 he).imp_right fun he => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
        have b := (List.mem_filter.1 hy).2
        simp only [AK.LSt.shut, AK.LSt.hot, Bool.and_eq_true] at b
        cases e : look x.2.L.mk' y.2 with
        | none => rw [e] at b; cases b.2
        | some u => rw [e] at b; exact ⟨u, rfl, by simpa using b.1⟩ }
  let G := fun (n m : KN K) => m = n ∧ m ∉ x.1.names
  refine tri_run (Q := fun a d pd => ∃ b, Fr x.1 b ∧ Vk0 x z th i w l a b pd ∧ Sd b d (hotL x.2.L th i w l) (G (b.name x.1.names.length)))
    (T := (boxI c.cd true x.1 (.vkey th i w l)).bind fun r => (sendK (boxI c.cd true) (hotL x.2.L th i w l) r.2).bind fun s => .ret (r.1, s))
    (T' := (boxI c.cd true (re x.1 z.x.1.τ z.x.1.pend) (.vkey th i w l)).bind fun r =>
      (sendK (boxI c.cd true) (hotL x.2.L th i w l) r.2).bind fun s => .ret (r.1, s)) hs so
    (fun a => by cases a <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩) ?_ ?_ rfl lg (fun a d pd F ⟨b, F0, V, S⟩ => ?_) ?_ f g
    (fun r r' ⟨a1, a2, a3, a, a4, b, F0, V, S⟩ => H r r' ?_) D H3 H4
  · have := runs_vkey (bx := RO.early (boxI c.cd true)) (nk := c.nk) (cm := c.cm) (th := th) (i := i) (w := w) (l := l) x
    simp only [sendK_early] at this; exact this
  · have := runs_vkey (bx := boxI c.cd true) (nk := c.nk) (cm := c.cm) (th := th) (i := i) (w := w) (l := l) (re x.1 z.x.1.τ z.x.1.pend, x.2)
    have e : kst K c.cd c.nk c.cm z.x = ks (boxI c.cd true) c.nk c.cm (re x.1 z.x.1.τ z.x.1.pend, x.2) := congrArg (ks _ _ _) (same_eq hs)
    rw [e]; exact this
  · have gr : Grow x (withCold x d (coldL x.2.L th i w l)) := F.growL x.2 _ lg
    have en : d.names = b.names := by rw [S.eq]
    obtain ⟨r, r1, r2, r3⟩ := V.name
    have nm : ∀ y ∈ l, d.name y.2 = x.1.name y.2 := fun y hy => gr.name (keys y hy).1
    have fo : ∀ y, For (withCold x d (coldL x.2.L th i w l)) ⟨th, i, w, l, y⟩ (b.name x.1.names.length) := fun y =>
      ⟨fun u hu => ⟨gr.lt (keys u hu).1, by rw [gr.name (keys u hu).1]; exact (keys u hu).2⟩, r, r1, fun u hu => by
        rw [List.map_congr_left (g := fun u => (u.1, x.1.name u.2)) fun u hu => by rw [gr.name (keys u hu).1]] at hu
        exact ((r2 u hu).grow (S.fr.grow x.2) :), r3⟩
    refine lbl_of so F gr (en.trans V.names) (fun n q => by rw [List.mem_singleton.1 q, r3]; rfl)
      (fun e he => gr.mem (so.lab.pend e (by rw [S.eq] at he; exact V.pend.1 ▸ he))) (fun _ q => List.mem_append_left _ q)
      (fun th' i' w' ids u m a ha => ?_) fun e he => (List.mem_append.1 he).imp_right fun he => ?_
    · have m := List.mem_singleton.1 m
      rw [m]; rw [r3] at m; cases m
      rw [List.zip_map', List.map_id'] at ha
      obtain ⟨y', m⟩ := zip_of (l := l.map fun u => (u.1, x.1.name u.2)) (by simpa using r1) a ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.of_mem_zip m).1
      have cp := r2 _ m
      rcases (keys y hy).2 with p | p
      · unfold CompN at cp; dsimp only at cp
        cases e : x.1.name y.2 <;> rw [e] at p cp <;> first | cases p | skip
        obtain ⟨_, _, rfl⟩ := cp; exact .inl (.inl ⟨_, rfl⟩)
      · have ea : a = (y.1, x.1.name y.2) := by
          unfold CompN at cp; dsimp only at cp
          cases e : x.1.name y.2 <;> rw [e] at p cp <;> first | exact cp | cases p
        subst ea
        rcases (so.hot_iff p).2.2 with o | o
        · have := S.sent ⟨th, i, w, l, y⟩ (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, (so.hot_iff p).1.2 o⟩, rfl⟩)
          rw [kOf, show b.name y.2 = x.1.name y.2 from (F0.grow x.2).name (keys y hy).1] at this
          exact .inl (.inr this)
        · exact .inr ⟨⟨th, i, w, l, y⟩, List.mem_append_right _ (List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, (so.hot_iff p).2.1.2 o⟩, rfl⟩),
            fo y, rfl, nm y hy⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, q⟩ := List.mem_filter.1 hy
      exact ⟨a, by rw [nm y a]; exact (keys y a).2.resolve_left fun v => (by rw [(so.val_not v).2] at q; cases q), _,
        by rw [en, V.names]; simp, fo y⟩
  · refine (pc_vkey c.cd hs so th i w l one).bind fun r r' p => ?_
    have V := p.out
    have nm : ∀ y ∈ l, r.2.name y.2 = x.1.name y.2 := fun y hy => (p.fr.grow x.2).name (keys y hy).1
    rw [p.eq, V.pend.2, p.ans]
    refine (pc_sends c.cd _ _ (G (r.2.name x.1.names.length)) _ r.2 p.wk p.due (fun e he => ?_) (fun m q => ⟨fun e he a => ?_, fun e he a => ?_⟩)
      fun d F en hd e he m hm => ?_).bind fun d d' ⟨q, S⟩ => ?_
    · obtain ⟨y, hy, rfl, a, _⟩ := hot e he; rw [nm y hy]; exact pair_sec a
    · exact q.2 (a ▸ so.lab.pend e (V.pend.1 ▸ he))
    · obtain ⟨u, hu, q'⟩ := List.mem_map.1 (hs.pend ▸ List.mem_map_of_mem (f := blankP) he)
      exact q.2 (a ▸ (show u.sk = e.sk from congrArg (·.1.sk) q') ▸ so.lab.pend u hu)
    · obtain ⟨y, hy, rfl, a, o⟩ := hot e he
      obtain ⟨_, b1, b2, th', i', w', ids, u, rfl, b3, b4⟩ := mem_dueAt.1 hm
      have nw : KN.vk th' i' w' ids u ∉ x.1.names := fun old => due_nil.1 hd _ ⟨b2, th', i', w', ids, u, rfl, b3, fun v hv =>
        (b4 v hv).elim id fun q => by
          simp only [kOf, nm y hy, Prod.mk.injEq, KCall.vtag.injEq] at q
          obtain ⟨q, _, rfl, rfl, rfl⟩ := q
          exact (p.fr.trans F).known ((warm _ ids u old v hv).resolve_right fun cd => o.not_cold (q ▸ cd))⟩
      rw [en, V.names] at b2
      exact ⟨List.mem_singleton.1 ((List.mem_append.1 b2).resolve_left nw), nw⟩
    · subst q
      exact .ret (res_of hs (p.fr.trans S.fr) S.wk S.due (by rw [S.eq]; exact V.pend.1) ⟨r.2, p.fr, V.pend.2 ▸ V, S⟩)
  · rw [V.ans] at a4; injection a4 with a4
    obtain ⟨u, d, y2⟩ := r; dsimp only at a3 a4 S; subst a3 a4
    have en : d.names = b.names := by rw [S.eq]
    have nm : d.name = b.name := by funext a; simp only [ISt.name, en]
    obtain ⟨r, r1, r2, r3⟩ := V.name
    refine ⟨a1, a2, rfl, by dsimp only; rw [nm, en]; exact V.names, ⟨r, r1, fun e he => ((r2 e he).grow (S.fr.grow x.2) :), by dsimp only; rw [nm, r3]⟩,
      fun k u q => ?_, ⟨by dsimp only; rw [S.eq]; exact V.pend.1, V.pend.2⟩, by dsimp only; rw [S.eq]; exact V.link, fun n => ?_⟩
    · refine (S.priv k u q).imp (V.priv ▸ ·) fun ⟨e, he, q⟩ => ?_
      obtain ⟨y, hy, rfl, _, o⟩ := hot e he
      rw [q, kOf, show b.name y.2 = x.1.name y.2 from (F0.grow x.2).name (keys y hy).1]
      exact ⟨o.grow a2.grow, _, rfl⟩
    · dsimp only; rw [nm]
      cases e : look x.1.opened n with
      | some v => exact .inl (a2.grow.opened _ _ e)
      | none => cases e' : look d.opened n with
        | none => exact .inl rfl
        | some v =>
          refine .inr ⟨rfl, (S.op n (by rw [e']; rfl)).elim (fun q => .inr ?_) id⟩
          rcases V.opened with o | ⟨o1, _, _, o⟩ <;> rw [o] at q
          · rw [e] at q; cases q
          · rcases some_cons.1 q with q | q
            · rw [e] at q; cases q
            · exact ⟨q, q ▸ o1⟩

end E2E.AR.Se
