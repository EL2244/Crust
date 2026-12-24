import Model.AR.TwG
namespace E2E.AR
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s s' : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {P Q : RProc K} {u u' : Msg}
  {m m' : Inner} {hs hs' : List Nat} {ρ ρ' : Rec K} {cur : Option (RProc K)}

theorem audited_names {b : ISt K} {R : Par} (e : P.seeds.map b.name = Q.seeds.map b.name) (u : Msg) (tr : List Reply) :
    (audited R P u tr).map b.name = (audited R Q u tr).map b.name := by
  unfold audited; split
  · rfl
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    have := congrArg (·.getD a (b.name 0)) e
    simpa [List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map] using this
theorem twTwinC' (so : Sound x) (h : Core c s x P u ρ) (B : Old P → OneD c s x) (h' : Core c s x Q u' ρ') (ei : P.i = Q.i) (et : P.th = Q.th) :
    Twin c.U x.1 P Q ∧ u = u' ∧ ρ.rid = ρ'.rid ∧ ρ.x = ρ'.x ∧ ρ.tl = ρ'.tl ∧ planB x.1 ρ = planB x.1 ρ' ∧
      (hsOf c P u).map x.1.name = (hsOf c Q u').map x.1.name ∧
      (Sealed c.U x P → Sealed c.U x Q → x.1.name P.sk = x.1.name Q.sk) := by
  obtain ⟨t, rfl, b, d, e⟩ := twTwin0 so _ h B h' ei et (Nat.le_refl _)
  have r := (twSame so h h' et).1
  refine ⟨t, rfl, r, b, d, planB_congr t e h.pr.entry h'.pr.entry r, ?_, t.sk⟩
  unfold hsOf; rw [t.eqs.1, t.eqs.2.1, t.more.2.2.1]; exact audited_names t.seeds _ _
theorem twTwin (B : Base c s x) (h : Sent c s x P m hs ρ) (h' : Sent c s x Q m' hs' ρ') (ei : P.i = Q.i) (et : P.th = Q.th) :
    Twin c.U x.1 P Q ∧ m = m' ∧ ρ.rid = ρ'.rid ∧ ρ.x = ρ'.x ∧ ρ.tl = ρ'.tl ∧ planB x.1 ρ = planB x.1 ρ' ∧
      hs.map x.1.name = hs'.map x.1.name ∧ (Sealed c.U x P → Sealed c.U x Q → x.1.name P.sk = x.1.name Q.sk) := by
  obtain ⟨u, a1, a2, rfl⟩ := h.core; obtain ⟨u', b1, b2, rfl⟩ := h'.core
  obtain ⟨t, rfl, r⟩ := twTwinC' B.sound a1 (fun _ => B.one) b1 ei et
  have b := h'.tags
  have e : m.1 = m'.1 := a2.trans b2.symm
  rw [← et, ← r.2.2.1, ← e] at b
  exact ⟨t, Prod.ext e (t.tags (fun a ha => peers_others (a1.pr.tl a ha)) h.tags b), r⟩
theorem twOne (B : Base c s x) (h : Sent c s x P m hs ρ) (h' : Sent c s x Q m' hs' ρ) : P = Q ∧ m = m' ∧ hs = hs' := by
  obtain ⟨u, a1, _, a3⟩ := h.core; obtain ⟨u', b1, _, b3⟩ := h'.core
  have e : eraseP P = eraseP Q := a1.pr.entry.symm.trans b1.pr.entry
  have e1 := congrArg RProc.i e; have e2 := congrArg RProc.th e; have e3 := congrArg RProc.pk e
  have e4 := congrArg RProc.sv e; have e5 := congrArg RProc.sk e; have e6 := congrArg RProc.cts e
  have e7 := congrArg RProc.rk e; have e8 := congrArg RProc.seeds e
  dsimp only [eraseP] at e1 e2 e3 e4 e5 e6 e7 e8
  obtain ⟨t, a, _⟩ := twTwin B h h' e1 e2
  have eq : P = Q := by rw [t.rest, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8]
  subst eq
  exact ⟨rfl, a, by rw [a3, b3, (twTwinC' B.sound a1 (fun _ => B.one) b1 rfl rfl).2.1]⟩
theorem twBase_grow (B : Base c s x) (g : Grow x y) (so : Sound y) (e : s'.disk = s.disk) : Base c s' y := by
  refine ⟨so, felt_grow B.felt g, fun p f d a d' b n => ?_, fun p f d a j h1 h2 => (B.keys p f d (e ▸ a) j h1 h2).grow g,
    fun p p' f f' d a d' b n e1 e2 => ?_, fun p f d a => B.slot p f d (e ▸ a), fun p f d a j h1 h2 h3 => by
      rw [g.name (B.keys p f d (e ▸ a) j h1 h2).1]; exact (B.bad p f d (e ▸ a) j h1 h2 h3).grow g, fun p f d a j h1 h2 h3 => by
      rw [g.name (B.keys p f d (e ▸ a) j h1 h2).1]; exact (B.cold p f d (e ▸ a) j h1 h2 h3).grow g⟩ <;> rw [e] at a b
  · obtain ⟨t1, t2, t4, t3⟩ := B.one p f d a d' b n
    refine ⟨t1, t2, t4, fun j h1 h2 => ?_⟩
    by_cases l : j.val < 128
    · have ne : (⟨j.val, l⟩ : Fin 128) ≠ p.2 := fun q => h2 (by rw [← q]; rfl)
      exact (g.name (B.keys p f d a ⟨j.val, l⟩ h1 ne).1).trans ((t3 j h1 h2).trans (g.name (B.keys p f d' b ⟨j.val, l⟩ h1 ne).1).symm)
    · have := (c.U.fit p.1).2.2.1; omega
  · rw [g.name (B.keys p f d a p'.2 (e1 ▸ B.slot p' f' d' b) e2.symm).1, g.name (B.keys p' f' d' b p.2 (e1 ▸ B.slot p f d a) e2).1]
    exact B.pair p p' f f' d a d' b n e1 e2
theorem Static.stands (h : Static c s x P) : ¬ Corrupted c.U P.p := Bool.eq_false_iff.1 h.slot.2
theorem storer (st : Static c s x P) (k : P.hd.kind ≠ .batch) (n : P.hd.kind = .reshare → P.i ∉ (c.U.par P.hd).S) : ¬ Old P ∧
    ∀ j : Fin 128, j.val < (c.U.com P.p.1).N → j ≠ P.p.2 → (if P.hd.kind = .reshare then oldId j + 128 else oldId j) ∈ others c.U P ∧
      (c.U.par P.hd).C (if P.hd.kind = .reshare then oldId j + 128 else oldId j) = (c.U.com P.p.1).bad j := by
  have mem : ∀ (d : Nat) (j : Fin 128), j.val < (c.U.com d).N → j ∈ (c.U.com d).parties := fun d j h =>
    List.mem_filter.2 ⟨List.mem_finRange j, decide_eq_true h⟩
  have ix := st.idx
  cases e : P.hd.kind
  · have ad := st.admit.2.2.2
    rw [e] at ad ix; dsimp only at ad
    rw [if_neg (fun a => nomatch a.1)] at ix
    refine ⟨fun o => o.1 e, fun j a b => ?_⟩
    rw [if_neg (by decide)]
    refine ⟨S_others (List.mem_map_of_mem (by rw [W_all k, ad.2.1, ← ad.1]; exact mem _ j a)) fun q => b ?_, by rw [ad.1]; exact dif_pos j.isLt⟩
    rw [ix] at q; exact Fin.ext (congrArg (fun t : Id => t.val) q)
  · exact absurd e k
  · have hN : P.i ∈ (c.U.par P.hd).N := (List.mem_append.1 st.place).resolve_left (n e)
    have ge := (st.ok.N_ok e).2.2.1 _ hN
    have pn : P.p.1 = P.hd.newDesc := byContradiction fun q => by
      rw [if_neg fun a => q a.2] at ix; rw [ix] at ge; have := P.p.2.isLt; exact absurd ge (by show ¬ 128 ≤ P.p.2.val; omega)
    rw [if_pos ⟨e, pn⟩] at ix
    refine ⟨fun o => by have := o.2; omega, fun j a b => ?_⟩
    have jn : oldId j + 128 = newId j := Fin.ext (by have := j.isLt; show (j.val + 128) % 256 = 128 + j.val; omega)
    rw [if_pos rfl, jn]
    refine ⟨List.mem_filter.2 ⟨List.mem_append_right _ ?_, decide_eq_true fun q => b ?_⟩, ?_⟩
    · show newId j ∈ if P.hd.kind = .reshare then _ else _
      rw [if_pos e]; exact List.mem_map_of_mem (mem _ j (pn ▸ a))
    · rw [ix] at q; exact Fin.ext (by have := congrArg Fin.val q; simp only [newId] at this; omega)
    · rw [pn]
      exact (dif_neg (by show ¬ 128 + j.val < 128; omega)).trans (congrArg _ (Fin.ext (by show 128 + j.val - 128 = j.val; omega)))

def AllTags (x : SB K) (P : RProc K) (th : Y) (w : Wt) (G : List Id) : Prop :=
  ∀ j ∈ G, isVal (x.1.name (P.pk j)) = true ∨ (look x.1.priv (x.1.name (P.pk j), .vtag j P.i th w)).isSome
theorem zip_left {α β : Type} : ∀ {l : List α} {r : List β}, r.length = l.length → ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip r
  | _ :: _, b :: _, _, _, .head _ => ⟨b, List.mem_cons_self⟩
  | _ :: _, _ :: _, h, a, .tail _ ha => let ⟨b, hb⟩ := zip_left (Nat.succ.inj h) a ha; ⟨b, List.mem_cons_of_mem _ hb⟩
  | _ :: _, [], h, _, _ => nomatch h
theorem zip_right {α β : Type} : ∀ {l : List α} {r : List β}, r.length = l.length → ∀ b ∈ r, ∃ a, (a, b) ∈ l.zip r
  | a :: _, _ :: _, _, _, .head _ => ⟨a, List.mem_cons_self⟩
  | _ :: _, _ :: _, h, b, .tail _ hb => let ⟨a, ha⟩ := zip_right (Nat.succ.inj h) b hb; ⟨a, List.mem_cons_of_mem _ ha⟩
  | [], _ :: _, h, _, _ => nomatch h
theorem zip_self {α β : Type} (r : List (α × β)) : (r.map (·.1)).zip (r.map (·.2)) = r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, List.zip_cons_cons, ih]
theorem CompN.cases {w : Wt} {th : Y} {i j : Id} {n : KN K} {r} (h : CompN x th i w (j, n) r) :
    (isVal n = true ∧ ∃ v, r.2 = .val v) ∨ (isVal n = false ∧ r = (j, n)) := by
  cases n <;> first | exact .inr ⟨rfl, h⟩ | exact let ⟨_, _, e⟩ := h; .inl ⟨rfl, _, by rw [e]⟩
theorem SealedAt.isVk {th w G k} (h : SealedAt x P th w G k) : ∃ ids l, x.1.name k = .vk th P.i w ids l ∧ x.1.name k ∈ x.1.names := by
  obtain ⟨r, _, _, e⟩ := h.name
  refine ⟨_, _, e, ?_⟩
  unfold ISt.name; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.lt]; exact List.getElem_mem _
theorem SealedAt.bytes {th w G k} (h : SealedAt x P th w G k) : x.1.bytes (x.1.name k) = look x.1.opened (x.1.name k) := by
  obtain ⟨_, _, e, _⟩ := h.isVk; rw [e]; rfl
theorem SealedAt.allTags (so : Sound x) {th w G k} (h : SealedAt x P th w G k) (ho : (look x.1.opened (x.1.name k)).isSome) :
    AllTags x P th w G := fun j hj => by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ho
  obtain ⟨r, r1, r2, r3⟩ := h.name
  rcases so.opened _ _ hv with q | ⟨th, i, w0, ids, l, e, _, k⟩
  · rw [r3] at q; exact absurd rfl q
  rw [r3] at e; cases e
  rw [zip_self] at k
  obtain ⟨b, hb⟩ := zip_left r1 j hj
  rcases CompN.cases (j := j) (n := x.1.name (P.pk j)) (r := b) (r2 _ hb) with a | ⟨a, rfl⟩
  · exact .inl a.1
  · exact (k _ (List.of_mem_zip hb).2).imp_left isVal_iff.2
theorem SealedAt.opens (so : Sound x) {th w G k} (h : SealedAt x P th w G k) (a : AllTags x P th w G) :
    (look x.1.opened (x.1.name k)).isSome := by
  cases e : look x.1.opened (x.1.name k) with
  | some _ => rfl
  | none =>
    obtain ⟨_, _, _, mem⟩ := h.isVk
    obtain ⟨r, r1, r2, r3⟩ := h.name
    refine absurd ⟨mem, _, _, _, _, _, r3, e, fun b hb => ?_⟩ (due_nil.1 so.due (x.1.name k))
    rw [zip_self] at hb
    obtain ⟨j, hj⟩ := zip_right r1 b hb
    rcases CompN.cases (j := j) (n := x.1.name (P.pk j)) (r := b) (r2 _ hj) with q | ⟨q, rfl⟩
    · exact .inl q.2
    · exact (a j (List.of_mem_zip hj).1).imp_left isVal_iff.1
theorem Known.sent (h : Known c cur s x σ P m hs ρ) : Sent c s x P m hs ρ ∧ Anc σ P := h.elim (fun r => ⟨r.sent, r.anc⟩) fun r => r.2
theorem Sent.core' (h : Sent c s x P m hs ρ) : ∃ u, Core c s x P u ρ := let ⟨u, a, _⟩ := h.core; ⟨u, a⟩
theorem twSender {G : List Id} (I : Inv0 c cur s x σ z) (hk : AllTags x P P.th false G) {j : Id} (hj : j ∈ G) : Hot x (x.1.name (P.pk j)) ∨
    ∃ Q m' hs' ρ', Known c cur s x σ Q m' hs' ρ' ∧ Q.i = j ∧ Q.th = P.th ∧ x.1.name (Q.pk P.i) = x.1.name (P.pk j) :=
  (hk j hj).elim (fun e => .inl (.ofVal e)) fun e => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 e
    exact (I.vtag _ _ _ _ _ hv).imp_right fun ⟨Q, m, hs, ρ, a1, a3, a4, _, a6⟩ => ⟨Q, m, hs, ρ, a1, a3, a4, a6⟩
/-- The tag under a hot key of a sum has been sent. -/
theorem SealedAt.warm {th w G k} (sl : SealedAt x P th w G k) (aw : WarmAt x th w) {j} (hj : j ∈ G) (ht : Hot x (x.1.name (P.pk j))) :
    isVal (x.1.name (P.pk j)) = true ∨ (look x.1.priv (x.1.name (P.pk j), .vtag j P.i th w)).isSome := by
  obtain ⟨_, _, _, mem⟩ := sl.isVk
  obtain ⟨r, r1, r2, r3⟩ := sl.name
  obtain ⟨b, hb⟩ := zip_left r1 j hj
  rcases CompN.cases (j := j) (n := x.1.name (P.pk j)) (r := b) (r2 _ hb) with a | ⟨a, rfl⟩
  · exact .inl a.1
  · have w := aw _ _ _ (r3 ▸ mem)
    rw [zip_self] at w
    exact ((w _ (List.of_mem_zip hb).2).resolve_right ht.not_cold).imp_left isVal_iff.2
theorem Inv0.diskOk (I : Inv0 c cur s x σ z) {p d} (f : ¬ Corrupted c.U p) (a : d ∈ s.disk p) : DiskOk c s x σ z p d :=
  (I.disk p d a).resolve_left fun q => f q.1

theorem Core.stores (h : Core c s x P u ρ) (hx : ρ.x = none) (hr : 3 ≤ P.round) :
    P.round = lastRound (c.U.par P.hd) + 1 ∧ P.hd.kind ≠ .batch ∧ (P.hd.kind = .reshare → P.i ∉ (c.U.par P.hd).S) := by
  rcases h.pr.shape with a | a | a
  · omega
  · exact absurd hx a.2.2.1
  · exact ⟨a.1, a.2.2.1, fun k => a.2.2.2.1.1.resolve_left fun q => q k⟩
theorem Pr.keyAt' (h : Pr c s x P u ρ) (so : Sound x) (ft : ∀ q ∈ x.2.L.n.corrupted, Corrupted c.U q) (no : ¬ Old P) {j : Id}
    (hj : j ∈ AR.others c.U P) : KeyAt x (P.pk j) ((c.U.par P.hd).C j) ∧ ((c.U.par P.hd).C j = false → Cold x (x.1.name (P.pk j))) := by
  have kp := byContradiction fun n => no (old_case h.static hj n).1
  obtain ⟨P0, ns, cts, th0, r1, r2, _, e, _⟩ := h.root
  rw [e.2.1, e.2.2.2.1] at kp; rw [e.2.1]; exact ⟨r2.keyAt r1 so ft kp, r2.cold r1 so ft kp⟩
theorem twBase (I : Inv0 c cur s x σ z) : Base c s x := by
  have so := I.sound
  have ky : ∀ p, ¬ Corrupted c.U p → ∀ d ∈ s.disk p, ∀ (j : Fin 128), j.val < (c.U.com p.1).N → j ≠ p.2 →
      KeyAt x (d.pk (oldId j)) ((c.U.com p.1).bad j) ∧ ((c.U.com p.1).bad j = false → Cold x (x.1.name (d.pk (oldId j)))) :=
    fun p fp d a j h1 h2 => by
      obtain ⟨P, ρ, d', o, hx, hr, _, rfl, _, _, _, _, pk, _⟩ := I.diskOk fp a
      obtain ⟨_, k, n⟩ := o.stores hx hr
      obtain ⟨no, f⟩ := storer o.pr.static k n
      obtain ⟨f1, f2⟩ := f j h1 h2
      have := o.pr.keyAt' so I.felt no f1
      rw [f2] at this; rw [pk]; dsimp only
      split <;> rename_i q <;> simp only [q, if_true, if_false] at this <;> exact this
  refine ⟨so, I.felt, fun p fp d a d' b n => ?_, fun p fp d a j h1 h2 => (ky p fp d a j h1 h2).1, fun p p' fp fq d a d' b n e1 e2 => ?_,
    fun p fp d a => ?_, fun p fp d a j h1 h2 h3 => ?_, fun p fp d a j h1 h2 => (ky p fp d a j h1 h2).2⟩
  · obtain ⟨P, ρ, _, o, hx, hr, _, rfl, t, od, kd, _, pk, sh, _⟩ := I.diskOk fp a
    obtain ⟨Q, ρ', _, o', _, _, _, ep, t', od', kd', _, pk', sh', _⟩ := I.diskOk fp b
    have et : P.th = Q.th := t.trans (n.trans t'.symm)
    have eh := (twSame so o o' et).2.1
    obtain ⟨_, k, ns⟩ := o.stores hx hr
    obtain ⟨no, f⟩ := storer o.pr.static k ns
    have tw := (twTwinC' so o (fun o => absurd o no) o' (by rw [o.pr.static.idx, o'.pr.static.idx, eh, ep]) et).1
    obtain ⟨a1, a2, a3, a4, a5, a6, rfl⟩ := tw.form
    refine ⟨Option.some.inj (kd.symm.trans kd'), sh.trans sh'.symm, od.symm.trans od', fun j h1 h2 => ?_⟩
    have l : j.val < 128 := by have := (c.U.fit P.p.1).2.2.1; omega
    have f1 := tw.pk _ (f ⟨j.val, l⟩ h1 fun q => h2 (by rw [← q]; rfl)).1
    rw [pk, pk']; dsimp only
    split <;> rename_i q <;> simp only [q, if_true, if_false] at f1 <;> exact f1
  · obtain ⟨P, ρ, _, o, hx, hr, _, rfl, t, _, _, _, pk, _⟩ := I.diskOk fp a
    obtain ⟨Q, ρ', _, o', hx', hr', _, rfl, t', _, _, _, pk', _⟩ := I.diskOk fq b
    have et : P.th = Q.th := t.trans (n.trans t'.symm)
    have eh := (twSame so o o' et).2.1
    obtain ⟨rd, k, ns⟩ := o.stores hx hr; obtain ⟨_, k', ns'⟩ := o'.stores hx' hr'
    obtain ⟨no, f⟩ := storer o.pr.static k ns; obtain ⟨no', _⟩ := storer o'.pr.static k' ns'
    have pl : ∀ {T : RProc K}, Static c s x T → ¬ Old T → T.hd.kind ≠ .batch →
        (if T.hd.kind = .reshare then oldId T.p.2 + 128 else oldId T.p.2) = T.i := fun {T} st no k => by
      have ix := st.idx
      split
      · rename_i q
        by_cases w : T.p.1 = T.hd.newDesc
        · rw [ix, if_pos ⟨q, w⟩]; exact Fin.ext (by have := T.p.2.isLt; show (T.p.2.val + 128) % 256 = 128 + T.p.2.val; omega)
        · rw [if_neg fun a => w a.2] at ix; exact absurd ⟨by rw [q]; decide, by rw [ix]; exact T.p.2.isLt⟩ no
      · rename_i q; rw [ix, if_neg fun a => q a.1]
    have iP := pl o.pr.static no k; have iQ := pl o'.pr.static no' k'
    have hj := (f Q.p.2 (e1 ▸ o'.pr.static.slot.1) e2.symm).1
    rw [eh, iQ] at hj
    obtain ⟨P0, _, _, _, _, _, c0, g0, _, a2, a3, _, _, _, a7, _, _, a9, _⟩ := twBefore o hr
    obtain ⟨Q0, _, _, _, _, _, d0, g1, _, b2, b3, _, b5, _, b7, _⟩ := twBefore o' hr'
    have l6 := (last_mid (c.U.par P.hd)).1
    obtain ⟨sl, op⟩ := g0.sum.resolve_left (by omega)
    have pe : peers c.U P0.hd P0.i P0.round = others c.U P := by
      rw [peers_eq (fun q => by rw [← a3, last_rs (R := c.U.par P0.hd) q.1] at rd; omega) fun q => k (a3 ▸ q.1)]; unfold others; rw [a2, a3]
    have no0 : ¬ Old Q0 := by unfold Old at no' ⊢; rw [b2, b3]; exact no'
    have key : x.1.name (P.pk Q.i) = x.1.name (Q.pk P.i) := by
      rcases twSender I (sl.allTags so op) (pe ▸ hj) with v | ⟨T, _, _, _, kn, e3, e4, e5⟩
      · exact (Hot.not_cold (a7 ▸ v) ((o.pr.keyAt' so I.felt no hj).2 (by rw [eh]; exact o'.pr.static.hon))).elim
      · obtain ⟨_, ct⟩ := kn.sent.1.core'
        rw [et] at g0
        have tw := (twTwinC' so d0 (fun o => absurd o no0) ct (b2.trans e3.symm) ((g1.prev so g0).trans e4.symm)).1
        have hi : P.i ∈ others c.U Q0 := List.mem_filter.2 ⟨by rw [b3, ← eh]; exact o.pr.static.place, by
          have := (List.mem_filter.1 hj).2; rw [b2]; simpa using fun q => by simp [q] at this⟩
        rw [← a7, ← e5, a2, ← tw.pk _ hi, b7]
    rw [pk, pk']; dsimp only
    rw [← eh] at iQ ⊢
    split <;> rename_i q <;> simp only [q, if_true, if_false] at iP iQ <;> rw [iP, iQ] <;> exact key
  · obtain ⟨P, ρ, _, o, _, _, _, rfl, _⟩ := I.diskOk fp a
    exact o.pr.static.slot.1
  · obtain ⟨P, ρ, _, o, hx, hr, _, rfl, _, _, _, _, pk, _⟩ := I.diskOk fp a
    obtain ⟨rd, k, ns⟩ := o.stores hx hr
    obtain ⟨f1, f2⟩ := (storer o.pr.static k ns).2 j h1 h2
    obtain ⟨P0, _, _, _, _, _, c0, g0, _, a2, a3, _, _, _, a7, _, _, a9, _⟩ := twBefore o hr
    have l6 := (last_mid (c.U.par P.hd)).1
    obtain ⟨sl, op⟩ := g0.sum.resolve_left (by omega)
    have pe : peers c.U P0.hd P0.i P0.round = others c.U P := by
      rw [peers_eq (fun q => by rw [← a3, last_rs (R := c.U.par P0.hd) q.1] at rd; omega) fun q => k (a3 ▸ q.1)]; unfold others; rw [a2, a3]
    have v := (twSender I (sl.allTags so op) (pe ▸ f1)).resolve_right fun ⟨T, _, _, _, kn, e3, e4, _⟩ => by
      obtain ⟨_, ct⟩ := kn.sent.1.core'
      have := ct.pr.static.hon
      rw [(twSame so ct c0 e4).2.1, a3, e3, f2, h3] at this; cases this
    rw [a7] at v; rw [pk]; dsimp only
    split <;> rename_i q <;> simp only [q, if_true, if_false] at v <;> exact v
theorem Base.known (B : Base c s x) (h : Static c s x P) {j : Id} (hj : j ∈ others c.U P) (hk : j ∉ keyPlaces (c.U.par P.hd) P.i)
    (hc : (c.U.par P.hd).C j = true) : Hot x (x.1.name (P.pk j)) := by
  obtain ⟨o, _, _, j0, rfl, a, b, e⟩ := old_case h hj hk
  obtain ⟨d, d1, _, _, _, _, d5⟩ := (twIte.1 h.load).1 o
  rw [d5 _ hk]; exact B.bad _ h.stands d d1 j0 a b (e ▸ hc)

end E2E.AR
