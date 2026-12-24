import MoulinCores.Proof.Engine.SimStartRel

/-! # The two sides agree on starts -/
noncomputable section
namespace MoulinCores.Run.Over.Start
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {f : (F.setting C C').Func} {T : Tab (ZV F C C')} {j : p.Party} {o : F.Order} {rid : F.Dg}
  {s : F.Home C C'} {fr : F.Front} {name' : ℕ → Option F.Dg}
  {c : F.Copy C C'} {W W₁ : Desk F.rings} {V : Vault p} {y : Name → p.Party → Vec 5 Fq}

/-- The desk with more items made. -/
def addMade (W : Desk F.rings) (S : Set (Item p)) : Desk F.rings := { W with book := { W.book with made := S ∪ W.book.made } }
/-- A row of calls, each of which makes one item in the vault. -/
theorem each_items {β γ δ : Type} (get : Vault p → Name → γ) (set : Vault p → Name → γ → Vault p) (rest : Vault p → δ) (item : Name → Item p)
    (out : γ → β) (b₀ : β) (d : γ) (gs : ∀ V a v a', get (set V a v) a' = if a' = a then v else get V a') (rs : ∀ V a v, rest (set V a v) = rest V)
    (inj : Injective item) (m : ℕ) (a : Fin m → Name) (ia : Injective a) (use : Fin m → Prop) [DecidablePred use] (μ : Fin m → PMF γ)
    (code : Fin m → F.Relay C C' β) (W₀ : Desk F.rings)
    (step : ∀ i S V, use i → item (a i) ∉ S ∪ W₀.book.made → law (serveWire N key (code i) (addMade W₀ S, V, y)) T =
      (μ i).map fun v => ((out v, addMade W₀ (insert (item (a i)) S), set V (a i) v, y), T))
    (S : Set (Item p)) (V : Vault p) (new : ∀ i, use i → item (a i) ∉ S ∪ W₀.book.made) :
    Coupled (fun (v : Fin m → γ) r => r.2 = T ∧ r.1.1 = (fun i => if use i then out (v i) else b₀) ∧
        r.1.2.1 = addMade W₀ ({z | ∃ i, use i ∧ z = item (a i)} ∪ S) ∧ r.1.2.2.2 = y ∧ rest r.1.2.2.1 = rest V ∧
        (∀ i, use i → get r.1.2.2.1 (a i) = v i) ∧ ∀ a', (∀ i, use i → a' ≠ a i) → get r.1.2.2.1 a' = get V a') 1 0
      (each m fun i => if use i then μ i else pure d) (law (serveWire N key (each m fun i => if use i then code i else pure b₀) (addMade W₀ S, V, y)) T) := by
  induction m generalizing S V with
  | zero => exact Coupled.pure ⟨rfl, Subsingleton.elim _ _, by simp, rfl, rfl, fun i => i.elim0, fun _ _ => rfl⟩
  | succ m ih =>
    have tail (S' V') (n' : ∀ i : Fin m, use i.succ → item (a i.succ) ∉ S' ∪ W₀.book.made) :=
      ih (fun i => a i.succ) (ia.comp (Fin.succ_injective _)) (fun i => use i.succ) (fun i => μ i.succ) (fun i => code i.succ)
        (fun i => step i.succ) S' V' n'
    rw [each, each, serveWire_bind, law_bind]
    by_cases u : use 0
    · rw [if_pos u, if_pos u, step 0 S V u (new 0 u), PMF.bind_map]
      refine coupled_binds _ fun v _ => ?_
      simp only [comp_apply, serveWire_bind, law_bind, serveWire_pure, law_pure]
      refine coupled_seq (tail (insert (item (a 0)) S) (set V (a 0) v) fun i ui z => ?_) ?_
      · rcases z with (z | z) | z
        exacts [Fin.succ_ne_zero i (ia (inj z)), new _ ui (.inl z), new _ ui (.inr z)]
      · rintro w r ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩
        refine Coupled.pure ⟨e₁, ?_, e₃.trans (congrArg _ ?_), e₄, e₅.trans (rs ..), fun i ui => ?_, fun a' n => ?_⟩
        · funext i; cases i using Fin.cases <;> simp [e₂, u]
        · ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_insert_iff, Fin.exists_fin_succ, u, true_and]
          rw [or_assoc]; exact or_left_comm
        · cases i using Fin.cases with
          | zero => exact (e₇ _ fun i _ z => Fin.succ_ne_zero i (ia z).symm).trans ((gs ..).trans (if_pos rfl))
          | succ i => exact e₆ i ui
        · exact (e₇ a' fun i => n i.succ).trans ((gs ..).trans (if_neg (n 0 u)))
    · rw [if_neg u, if_neg u, serveWire_pure, law_pure, PMF.pure_bind]
      simp only [pure_bind, serveWire_bind, law_bind, serveWire_pure, law_pure]
      refine coupled_seq (tail S V fun i => new i.succ) ?_
      rintro w r ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇⟩
      refine Coupled.pure ⟨e₁, ?_, e₃.trans (congrArg _ ?_), e₄, e₅, fun i ui => ?_, fun a' n => e₇ a' fun i => n i.succ⟩
      · funext i; cases i using Fin.cases <;> simp [e₂, u]
      · ext z; simp only [Set.mem_union, Set.mem_setOf_eq, Fin.exists_fin_succ, u, false_and, false_or]
      · cases i using Fin.cases with
        | zero => exact (u ui).elim
        | succ i => exact e₆ i ui

section Acts
variable {n i : ℕ} {r : MoulinCores.Request p} {k : Public} {S : Set (Item p)}
theorem nonce_step (hk : W₁.book.key = some k) (hr : W₁.book.requests[n]? = some r) (ho : ∀ l ∈ p.signers r.crew \ C, W₁.book.status l n ≠ .idle)
    (nw : r.New n (.nonce (n, i))) (known) (fresh : .nonce (n, i) ∉ S ∪ W₁.book.made) :
    law (serveWire (C := C) (C' := C') N key ((·.getD 0) <$> ideal' (.act n (.nonce i known))) (addMade W₁ S, V, y)) T =
      (nonceDraw key.2.1 known).map fun v : Nonce =>
        ((v.reply, addMade W₁ (insert (.nonce (n, i)) S), { V with nonces := update V.nonces (n, i) v }, y), T) := by
  have e : Book.step C N (.act n (.nonce i known)) (addMade W₁ S).book =
      (fun a => (some a, (addMade W₁ (insert (.nonce (n, i)) S)).book)) <$> vault (.nonce (n, i) known) := by
    simp only [Book.step, show (addMade W₁ S).book.key = some k from hk, show (addMade W₁ S).book.requests[n]? = some r from hr, Book.act]
    rw [if_pos ⟨ho, nw, fresh⟩, Functor.map_map]
    simp only [addMade, Set.insert_union, hk]
  have v : Vault.answer key (.nonce (n, i) known) V =
      (nonceDraw key.2.1 known).map fun v => (v.reply, { V with nonces := update V.nonces (n, i) v }) := by
    simp only [Vault.answer, nonceDraw, bind, pure, PMF.map_bind, PMF.pure_map]
  rw [serveWire_map, ideal_vault (x := .act n (.nonce i known)) trivial e rfl fun _ => rfl, v, Functor.map_map, law_map, law_sample,
    PMF.map_comp, PMF.map_comp]
  rfl
theorem kit_step (hk : W₁.book.key = some k) (hr : W₁.book.requests[n]? = some r) (ho : ∀ l ∈ p.signers r.crew \ C, W₁.book.status l n ≠ .idle)
    (nw : r.New n (.kit (n, i))) (known) (fresh : .kit (n, i) ∉ S ∪ W₁.book.made) :
    law (serveWire (C := C) (C' := C') N key ((fun _ => ()) <$> ideal' (.act n (.kit i known))) (addMade W₁ S, V, y)) T =
      (kitDraw p.k known).map fun v : Kit => (((), addMade W₁ (insert (.kit (n, i)) S), { V with kits := update V.kits (n, i) v }, y), T) := by
  have e : Book.step C N (.act n (.kit i known)) (addMade W₁ S).book =
      (fun a => (some a, (addMade W₁ (insert (.kit (n, i)) S)).book)) <$> vault (.kit (n, i) known) := by
    simp only [Book.step, show (addMade W₁ S).book.key = some k from hk, show (addMade W₁ S).book.requests[n]? = some r from hr, Book.act]
    rw [if_pos ⟨ho, nw, fresh⟩, Functor.map_map]
    simp only [addMade, Set.insert_union, hk]
  have v : Vault.answer key (.kit (n, i) known) V = (kitDraw p.k known).map fun v => ((), { V with kits := update V.kits (n, i) v }) := by
    simp only [Vault.answer, kitDraw, bind, pure, PMF.map_bind, PMF.pure_map]
  rw [serveWire_map, ideal_vault (x := .act n (.kit i known)) trivial e rfl fun _ => rfl, v, Functor.map_map, law_map, law_sample,
    PMF.map_comp, PMF.map_comp]
  rfl
end Acts

theorem left_map {α β γ : Type} {R : β → γ → Prop} {μ : PMF α} {q : PMF γ} {g : α → β} (h : Coupled (fun a => R (g a)) 1 0 μ q) :
    Coupled R 1 0 (μ.map g) q := by
  have := Coupled.map (g := id) h; rwa [PMF.map_id] at this
theorem addMade_empty (W : Desk F.rings) : addMade W ∅ = W := by simp [addMade]
theorem spread_pick {β : Type} [Zero β] (a : F.Sources × F.Values) (k : F.Streams) (g : F.Sources × F.Values → β) :
    spread (C' := C') (fun U => g (pick (G := F.setting C C') a k U)) = spread (C' := C') fun U => g (k U) := by
  funext i
  unfold spread
  split_ifs
  · dsimp only; split_ifs with z
    exacts [rfl, by rw [pick, plus_eq, if_neg z]]
  · rfl
theorem streams_new {k} (e : f.known = some k) (hid : F.Dg → F.Sources × F.Values) (a) {P} :
    (after X f j o rid (update hid rid a)).streams P rid = pick (G := F.setting C C') a (k P rid) := by
  simp [Func.streams, after, e]

/-- The desk after the request was listed and joined in the game. -/
structure Ahead (fr : F.Front) (W W₁ : Desk F.rings) : Prop where
  book : W₁.book = graft fr.desk.book W₁.book
  desk : W₁.marks = W.marks ∧ W₁.tested = W.tested ∧ W₁.named = W.named ∧ W₁.lead = W.lead
  same : W₁.book.started = W.book.started ∧ W₁.book.entered = W.book.entered ∧ W₁.book.tries = W.book.tries ∧ W₁.book.splits = W.book.splits
  made : W₁.book.made = W.book.made

theorem make_coupled (VO : ValuesOut) (LN : LawNonces) (LK : LawKits) (G : Given X) (R : Rel N X key ((s, f), T) ((c, W, V, y), T))
    (h : Taken X key.2.1 f T j o rid) (h' : Taken X 0 c.func T j o rid) (m : Moved s.toFront fr c.name name' o rid)
    (keyed : fr.desk.book.keyed = s.desk.book.keyed) (n₁ : ∀ hid, Names N { s with toFront := fr } (after X f j o rid hid) name')
    (num : fr.number o = s.number o) (A : Ahead fr W W₁) (b : Option (F.Dg × ℕ)) : Coupled (Next₂ N X key) 1 0
      (law ((fun f' => (b, ({ s with toFront := fr }, f'))) <$> sample (atJoin (after X f j o rid f.hid) o rid)) T)
      (law ((fun r => (r.1.1, r.1.2, r.2)) <$> serveWire N key (sample (atJoin (after X c.func j o rid c.func.hid) o rid) >>= fun f' =>
        (b, ·) <$> Copy.make ⟨fr, f', name'⟩ o rid) (W₁, V, y)) T) := by
  have J (f : (F.setting C C').Func) hid : (∃ B, (after X f j o rid hid).records rid = some B ∧ B.Joined) ↔ (joinedRecord X f j o rid).Joined :=
    ⟨fun ⟨_, a, b⟩ => Option.some.inj (after_new.symm.trans a) ▸ b, fun a => ⟨_, after_new, a⟩⟩
  have JJ : (joinedRecord X f j o rid).Joined ↔ (joinedRecord X c.func j o rid).Joined := (joined_rel R.twin).joined
  by_cases bo : (joinedRecord X f j o rid).Joined ∧ o.program ≠ .attempts
  swap
  · have nb : ¬ Born (joinedRecord X f j o rid) o := fun z => bo ⟨z.1, h.born z⟩
    have mk : Copy.make ⟨fr, after X c.func j o rid c.func.hid, name'⟩ o rid = pure ⟨fr, after X c.func j o rid c.func.hid, name'⟩ := by
      unfold Copy.make
      dsimp only
      split_ifs with z
      · rw [show o.program = .attempts from by_contra fun u => bo ⟨JJ.2 ((J _ _).1 z), u⟩]
      · rfl
    rw [atJoin, atJoin, if_neg fun z => bo ⟨(J _ _).1 z.1, z.2⟩, if_neg fun z => bo ⟨JJ.2 ((J _ _).1 z.1), z.2⟩, serveWire_bind, serveWire_sample, bind_map_left, law_map, law_map, law_sample,
      law_sample_bind]
    erw [PMF.pure_map, PMF.pure_map, PMF.pure_bind, mk]
    erw [PMF.pure_map]
    refine Coupled.pure ?_
    exact ⟨rfl, rel_after VO G R h h' m keyed (n₁ _) (fun _ _ => rfl) (fun _ _ => rfl) (fun z => (nb z).elim)
      ⟨A.book, A.desk, A.same, fun z => by simp [A.made, nb], ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun z => (nb z).elim⟩⟩
  obtain ⟨k₀, hk⟩ := Option.isSome_iff_exists.1 (h.sound.salt j h.salted).2.1
  have hk' : c.func.known = some k₀ := R.twin.known ▸ hk
  obtain ⟨k, ek⟩ : ∃ k, k₀ (found X f o rid).req.prog = k := ⟨_, rfl⟩
  have un (a) : Copy.under ⟨fr, after X c.func j o rid (update c.func.hid rid a), name'⟩ rid = pick (G := F.setting C C') a (k rid) := by
    rw [Copy.under, after_new, Option.map_some, Option.getD_some, streams_new hk', ← ek, (found_rel R.twin).req]
    rfl
  have born : Born (joinedRecord X f j o rid) o := ⟨bo.1, fun z => (bo.2 z).elim⟩
  have n₀ : Names N s f c.name := R.names
  have at' := at_new (hid := f.hid) h n₀ m (joined_listed G (h.after_sound fun _ _ => rfl) (n₁ _) after_new h.found_facts.1 bo.1)
  obtain ⟨r, hr⟩ := (n₁ f.hid).request_at at'.1
  obtain ⟨rp, rc, rs, -⟩ := (n₁ f.hid).request _ _ r at'.1 hr
  have hr₁ : W₁.book.requests[s.number o]? = some r := by rw [A.book]; exact hr
  obtain ⟨pk, hpk⟩ : ∃ pk, W₁.book.key = some pk := by
    rw [A.book]
    exact Option.ne_none_iff_exists'.1 fun e => by
      have := ((n₁ f.hid).key.2.2 e); have := at'.1; simp_all
  have ho : ∀ l ∈ p.signers r.crew \ C, W₁.book.status l (s.number o) ≠ .idle := fun l hl => by
    rw [A.book]
    have hl' := rc ▸ (mem_sdiff.1 hl).1
    refine ((n₁ f.hid).status.1 _ _ _ _ at' l).2 ⟨hl', bo.1 l ?_ (mem_sdiff.1 hl).2⟩
    rw [show (joinedRecord X f j o rid).req = _ from h.found_facts.2.1]; exact (G.frame.roles _).1 hl'
  have fresh (z : Item p) (e : z.batch = s.number o) : z ∉ ∅ ∪ W₁.book.made := by
    rw [Set.empty_union, A.made, (show Desks s f c.name W from R.desks).made, e]
    rintro ⟨o', rid', B, _, a, u, -⟩
    exact at_ne h n₀ a (fun e => (h.old (e ▸ a.2.2.1)).2.2.2.2.1 u.1) rfl
  have ia : Injective fun i : F.Index => ((s.number o, (i : ℕ)) : Name) := fun _ _ e => Fin.ext (Prod.mk.inj e).2
  have fin {a a' : F.Sources × F.Values} {W' V'} (S : Set (Item p)) (e : W' = addMade W₁ S) (hS : ∀ z, z ∈ S ↔ z.batch = s.number o ∧ r.New (s.number o) z)
      (link : Link C' o (pick (G := F.setting C C') a (k rid)) key.2.1 (pick (G := F.setting C C') a' (k rid)))
      (vault : V'.cores = V.cores ∧ V'.tries = V.tries ∧ ∀ a : Name, a.1 ≠ s.number o → V'.nonces a = V.nonces a ∧ V'.kits a = V.kits a)
      (items : ∀ i : F.Index, (o.Has .nonces i → V'.nonces (s.number o, i) = nonceOf C' o (pick (G := F.setting C C') a (k rid)) key.2.1 i) ∧
        (o.Has .kits i → V'.kits (s.number o, i) = kitOf C' o (pick (G := F.setting C C') a (k rid)) i)) :
      Rel N X key (({ s with toFront := fr }, after X f j o rid (update f.hid rid a)), T)
        ((⟨fr, after X c.func j o rid (update c.func.hid rid a'), name'⟩, W', V', y), T) := by
    subst e
    refine rel_after VO G R h h' m keyed (n₁ _) (fun _ z => update_of_ne z ..) (fun _ z => update_of_ne z ..)
      (fun _ => by rwa [streams_new hk, streams_new hk', ek]) ⟨?_, A.desk, A.same, fun z => ?_, vault, fun _ => by rwa [streams_new hk, ek]⟩
    · show ({ W₁.book with made := _ } : Book p) = _
      rw [A.book]; rfl
    · show z ∈ S ∪ W₁.book.made ↔ _
      rw [Set.mem_union, hS, A.made, or_comm]
      exact or_congr_right ⟨fun u => ⟨born, u.1, r, hr, u.2⟩, fun ⟨_, u, _, v, d⟩ => ⟨u, Option.some.inj (hr.symm.trans v) ▸ d⟩⟩
  have sz (i : ℕ) (u : i < r.size) : i < F.most := (rs ▸ u).trans_le h.size
  rw [atJoin, atJoin, if_pos ⟨(J _ _).2 bo.1, bo.2⟩, if_pos ⟨(J _ _).2 (JJ.1 bo.1), bo.2⟩, serveWire_bind, serveWire_sample, bind_map_left, law_map, law_map, law_sample,
    law_sample_bind, redraw, redraw, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  rcases pr : o.program with _ | _ | _
  · exact (bo.2 pr).elim
  · have nw (i : ℕ) (u : i < o.size) : r.New (s.number o) (.nonce (s.number o, i)) := ⟨i, rs ▸ u, by rw [rp, pr]⟩
    have items := each_items (N := N) (C := C) (C' := C') (key := key) (T := T) (y := y) (·.nonces) (fun V a v => { V with nonces := update V.nonces a v })
      (fun V => (V.cores, V.tries, V.kits)) .nonce (·.reply) 0 ⟨⟨0, 0⟩, 0, 0⟩ (fun _ _ _ _ => update_apply ..) (fun _ _ _ => rfl)
      (fun _ _ e => Item.nonce.inj e) F.most _ ia (fun i => i.val < o.size) _ _ W₁
      (fun i S V u z => nonce_step hpk hr₁ ho (nw i u) (spread (C' := C') fun U => (k rid U).1.r i) z) ∅ V fun i _ => fresh _ rfl
    rw [addMade_empty] at items
    have mk (a) : Copy.make ⟨fr, after X c.func j o rid (update c.func.hid rid a), name'⟩ o rid = (fun e => ⟨fr, after X c.func j o rid
        (update c.func.hid rid (patch C' (pick (G := F.setting C C') a (k rid)) e)), name'⟩) <$> forEach o fun i =>
          (·.getD 0) <$> ideal' (.act (s.number o) (.nonce i (spread (C' := C') fun U => (k rid U).1.r i))) := by
      unfold Copy.make
      dsimp only
      rw [if_pos ((J _ _).2 (JJ.1 bo.1)), pr, un, num, ← bind_pure_comp]
      refine congrArg₂ (fun g k => forEach o g >>= k) (funext fun i => congrArg (fun z => (·.getD 0) <$> ideal' (.act (s.number o) (.nonce i z)))
        (spread_pick a (k rid) (·.1.r i))) (funext fun e => ?_)
      simp only [after, update_idem]
      rfl
    refine left_map (((LN p F C C' o key.2.1 (k rid) G.profile G.frame pr).trans (Rel₂ := fun u z => z.2 = T ∧ z.1.1 = b ∧ ∃ W' V',
      z.1.2 = (⟨fr, after X c.func j o rid (update c.func.hid rid u.1), name'⟩, W', V', y) ∧
        W' = addMade W₁ ({z | ∃ i : F.Index, i.val < o.size ∧ z = .nonce (s.number o, i)} ∪ ∅) ∧
        (V'.cores, V'.tries, V'.kits) = (V.cores, V.tries, V.kits) ∧ (∀ i : F.Index, i.val < o.size → V'.nonces (s.number o, i) = u.2 i) ∧
        ∀ a', (∀ i : F.Index, i.val < o.size → a' ≠ (s.number o, (i : ℕ))) → V'.nonces a' = V.nonces a')
      (coupled_binds _ fun a _ => ?_)).mono ?_ (by simp) (by simp))
    · show Coupled _ 1 0 (PMF.map _ _) (PMF.map _ (law (serveWire N key
        ((b, ·) <$> Copy.make ⟨fr, after X c.func j o rid (update c.func.hid rid a), name'⟩ o rid) (W₁, V, y)) T))
      rw [mk, Functor.map_map, serveWire_map, law_map, PMF.map_comp]
      refine Coupled.map (items.mono ?_ le_rfl le_rfl)
      rintro v z ⟨e₁, e₂, e₃, e₄, e₅⟩
      exact ⟨e₁, rfl, _, _, by simp only [comp_apply, e₂, ← e₄], e₃, e₅⟩
    · rintro a ⟨⟨_, z⟩, _⟩ ⟨u, ⟨lk, nn⟩, rfl, rfl, W', V', rfl, e₃, e₅, e₆, e₇⟩
      simp only [Prod.mk.injEq] at e₅
      refine ⟨rfl, fin _ e₃ (fun z => ?_) lk ⟨e₅.1, e₅.2.1, fun a' n => ⟨e₇ a' fun i _ e => n (e ▸ rfl), by rw [e₅.2.2]⟩⟩
        fun i => ⟨fun ha => (e₆ i ha.2).trans (nn i ha), fun ha => by simp [Order.Has, pr] at ha⟩⟩
      simp only [Set.union_empty, Set.mem_setOf_eq, Request.New, rp, pr]
      exact ⟨fun ⟨i, u, e⟩ => ⟨e ▸ rfl, i, rs ▸ u, e⟩, fun ⟨_, i, u, e⟩ => ⟨⟨i, sz i u⟩, rs ▸ u, e⟩⟩
  · have nw (i : ℕ) (u : i < o.size) : r.New (s.number o) (.kit (s.number o, i)) := ⟨i, rs ▸ u, by rw [rp, pr]⟩
    have items := each_items (N := N) (C := C) (C' := C') (key := key) (T := T) (y := y) (·.kits) (fun V a v => { V with kits := update V.kits a v })
      (fun V => (V.cores, V.tries, V.nonces)) .kit (fun _ => ()) 0 ⟨0, 0, 0⟩ (fun _ _ _ _ => update_apply ..) (fun _ _ _ => rfl)
      (fun _ _ e => Item.kit.inj e) F.most _ ia (fun i => i.val < o.size) _ _ W₁
      (fun i S V u z => kit_step hpk hr₁ ho (nw i u) (spread (C' := C') fun U => (k rid U).1.mask i) z) ∅ V fun i _ => fresh _ rfl
    rw [addMade_empty] at items
    have mk (a) : Copy.make ⟨fr, after X c.func j o rid (update c.func.hid rid a), name'⟩ o rid =
        (fun _ => ⟨fr, after X c.func j o rid (update c.func.hid rid a), name'⟩) <$> forEach (β := Unit) o fun i =>
          (fun _ => ()) <$> ideal' (.act (s.number o) (.kit i (spread (C' := C') fun U => (k rid U).1.mask i))) := by
      unfold Copy.make
      dsimp only
      rw [if_pos ((J _ _).2 (JJ.1 bo.1)), pr, un, num]
      exact congrArg (fun g => _ <$> forEach (β := Unit) o g) (funext fun i =>
        congrArg (fun z => (fun _ => ()) <$> ideal' (.act (s.number o) (.kit i z))) (spread_pick a (k rid) (·.1.mask i)))
    refine left_map (((LK p F C C' o key.2.1 (k rid) G.profile G.frame pr).trans (Rel₂ := fun u z => z.2 = T ∧ z.1.1 = b ∧ ∃ W' V',
      z.1.2 = (⟨fr, after X c.func j o rid (update c.func.hid rid u.1), name'⟩, W', V', y) ∧
        W' = addMade W₁ ({z | ∃ i : F.Index, i.val < o.size ∧ z = .kit (s.number o, i)} ∪ ∅) ∧
        (V'.cores, V'.tries, V'.nonces) = (V.cores, V.tries, V.nonces) ∧ (∀ i : F.Index, i.val < o.size → V'.kits (s.number o, i) = u.2 i) ∧
        ∀ a', (∀ i : F.Index, i.val < o.size → a' ≠ (s.number o, (i : ℕ))) → V'.kits a' = V.kits a')
      (coupled_binds _ fun a _ => ?_)).mono ?_ (by simp) (by simp))
    · show Coupled _ 1 0 (PMF.map _ _) (PMF.map _ (law (serveWire N key
        ((b, ·) <$> Copy.make ⟨fr, after X c.func j o rid (update c.func.hid rid a), name'⟩ o rid) (W₁, V, y)) T))
      rw [mk, Functor.map_map, serveWire_map, law_map, PMF.map_comp]
      refine Coupled.map (items.mono ?_ le_rfl le_rfl)
      rintro v z ⟨e₁, -, e₃, e₄, e₅⟩
      exact ⟨e₁, rfl, _, _, by simp only [comp_apply, ← e₄], e₃, e₅⟩
    · rintro a ⟨⟨_, z⟩, _⟩ ⟨u, ⟨lk, nn⟩, rfl, rfl, W', V', rfl, e₃, e₅, e₆, e₇⟩
      simp only [Prod.mk.injEq] at e₅
      refine ⟨rfl, fin _ e₃ (fun z => ?_) lk ⟨e₅.1, e₅.2.1, fun a' n => ⟨by rw [e₅.2.2], e₇ a' fun i _ e => n (e ▸ rfl)⟩⟩
        fun i => ⟨fun ha => by simp [Order.Has, pr] at ha, fun ha => (e₆ i ha.2).trans (nn i ha)⟩⟩
      simp only [Set.union_empty, Set.mem_setOf_eq, Request.New, rp, pr]
      exact ⟨fun ⟨i, u, e⟩ => ⟨e ▸ rfl, i, rs ▸ u, e⟩, fun ⟨_, i, u, e⟩ => ⟨⟨i, sz i u⟩, rs ▸ u, e⟩⟩

/-- The part that signers and helpers share: the call of the functionality, and what follows it. -/
theorem go_coupled (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) {k : Option (F.Dg × ℕ) × (F.setting C C').Func → O F C C' _}
    {k' : Option (F.Dg × ℕ) × (F.setting C C').Func → F.Relay C C' (Option (F.Dg × ℕ) × F.Copy C C')}
    (n : ∀ f, k (none, f) = pure (none, s, f)) (n' : ∀ f, k' (none, f) = pure (none, { c with func := f }))
    (t : ∀ rid T', Rel N X key ((s, f), T') ((c, W, V, y), T') → Taken X key.2.1 f T' j o rid → Taken X 0 c.func T' j o rid →
      Coupled (Next₂ N X key) 1 0 (law (k (some (rid, f.count j), after X f j o rid f.hid)) T')
        (law ((fun r => (r.1.1, r.1.2, r.2)) <$> serveWire N key (k' (some (rid, f.count j), after X c.func j o rid c.func.hid)) (W, V, y)) T')) :
    Coupled (Next₂ N X key) 1 0 (law (port (user X.profile (.start j (.inl o) 0) f) >>= k) T)
      (law ((fun r => (r.1.1, r.1.2, r.2)) <$> serveWire N key (inner (user X.profile (.start j (.inl o) 0) c.func) >>= k') (W, V, y)) T) := by
  have fi : Fits X f j o ↔ Fits X c.func j o := fits_iff R.sound R.copy R.twin
  rw [serveWire_bind, serveWire_inner, bind_map_left, user_start, user_start]
  by_cases a : o.size ≤ F.most ∧ Fits X f j o
  · rw [if_pos a, if_pos ⟨a.1, fi.1 a.2⟩, port_map, port_map, bind_map_left, bind_map_left, _root_.map_bind]
    erw [port_call]
    refine coupled_same _ fun r hr g => ?_
    have nm := (ro_grows (law_engineHash _ T ▸ hr)).2
    have R' := R.grow g
    by_cases b : Takes X f j o r.1
    · rw [if_pos b, if_pos ((takes_iff R.twin).1 b), ← (show f.count = c.func.count from R.twin.count)]
      exact t _ _ R' ⟨R'.sound, a.1, a.2, b, nm⟩ ⟨R'.copy, a.1, fi.1 a.2, (takes_iff R.twin).1 b, nm⟩
    · rw [if_neg b, if_neg (mt (takes_iff R.twin).2 b), n, n']
      exact Coupled.pure ⟨rfl, rel_unsalt R'⟩
  · rw [if_neg a, if_neg fun z => a ⟨z.1, fi.2 z.2⟩, port_pure, port_pure, pure_bind, pure_bind, n, n']
    exact Coupled.pure ⟨rfl, R⟩

/-- The request is listed and joined in the game. -/
theorem ahead (R : Rel N X key ((s, f), T) ((c, W, V, y), T)) (e : s.join N C j o = some fr) : ∃ W₁, Ahead fr W W₁ ∧
    serveWire (C := C) (C' := C') N key (do
      if o ∉ s.orders then ideal' (.propose (s.request o))
      let _ ← ideal' (.act (s.number o) (.join j))) (W, V, y) = pure ((), W₁, V, y) := by
  obtain ⟨k, r, hk, hr, J, -, rfl⟩ := join_some e
  have wb : W.book = graft s.desk.book W.book := R.desks.book
  let W₀ : Desk F.rings := { W with book := graft (s.list o).desk.book W.book }
  have kk : (s.list o).desk.book.key = some k := by unfold Front.list; split_ifs <;> exact hk
  have join : serveWire (C := C) (C' := C') N key (ideal' (.act (s.number o) (.join j))) (W₀, V, y) =
      pure (some (), { W₀ with book := joinBook W₀.book j (s.number o) r }, V, y) :=
    ideal_pure (x := .act (s.number o) (.join j)) trivial ((step_join (B := W₀.book) kk hr).trans (congrArg pure (if_pos J))) rfl
  refine ⟨{ W₀ with book := joinBook W₀.book j (s.number o) r }, ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩, ?_⟩
  by_cases ho : o ∈ s.orders
  · have : W₀ = W := by
      show ({ W with book := graft (s.list o).desk.book W.book } : Desk F.rings) = W
      rw [show s.list o = s.toFront from if_pos ho, ← wb]
    rw [if_neg (not_not.2 ho), ← this]
    simp only [serveWire_bind, join, pure_bind, serveWire_pure]
  · have pro : serveWire (C := C) (C' := C') N key (ideal' (.propose (s.request o))) (W, V, y) = pure ((), W₀, V, y) := by
      rw [ideal_pure (x := .propose (s.request o)) trivial rfl rfl]
      refine congrArg (fun B => (pure ((), { W with book := B }, V, y) : O F C C' _)) ?_
      rw [wb]; unfold Front.list; rw [if_neg ho]; rfl
    rw [if_pos ho]
    simp only [serveWire_bind, pro, join, pure_bind, serveWire_pure]

theorem _root_.MoulinCores.Run.simStart (VO : ValuesOut) (LN : LawNonces) (LK : LawKits) : SimStart := by
  intro p F C C' X N key x G hx
  obtain ⟨j, o, rfl⟩ : ∃ j o, x = .start j (.inl o) := by
    rcases x with _ | _ | _ | ⟨j, o | o⟩ | _ | _ | _ | _ <;> first | exact hx.elim | exact ⟨_, _, rfl⟩
  refine agree_of fun s f c W V y T R => ?_
  obtain ⟨cf, cfunc, cname⟩ := c
  obtain rfl : cf = s.toFront := R.front
  simp only [lateLeft, served, lateMove]
  by_cases hj : j ∈ p.signers o.crew
  · rw [if_pos hj, if_pos hj]
    rcases e : s.join N C j o with _ | fr
    · exact Coupled.pure ⟨rfl, R⟩
    · refine go_coupled R (fun _ => rfl) (fun _ => rfl) fun rid T' R' h h' => ?_
      obtain ⟨W₁, A, w⟩ := ahead R' e
      have m := moved_signer (rid := rid) R'.names e
      obtain ⟨_, _, -, -, -, -, fr'⟩ := join_some e
      have ky : fr.desk.book.keyed = s.desk.book.keyed := by rw [fr']; show (s.list o).desk.book.keyed = _; rw [(list_facts R'.names).1]
      have num : fr.number o = s.number o := by
        rcases m.orders with a | ⟨b, a⟩ <;> unfold Front.number <;> rw [a]
        rw [List.idxOf_append_of_notMem b, List.idxOf_eq_length b]; simp
      dsimp only
      rw [serveWire_bind, w, pure_bind]
      exact make_coupled VO LN LK G R' h h' m ky (fun _ => names_signer h R'.names e hj) num A _
  · rw [if_neg hj, if_neg hj]
    refine go_coupled R (fun _ => rfl) (fun _ => rfl) fun rid T' R' h h' => ?_
    dsimp only
    rw [pure_bind]
    exact make_coupled VO LN LK G R' h h' (moved_helper h R'.names) rfl (fun _ => names_helper h R'.names hj) rfl
      ⟨R'.desks.book, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ _

end MoulinCores.Run.Over.Start
