import MoulinHelped.Sealed.OnBytes.Proof.CoreSignA
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : Both D} {m : ℕ} {i : Party G} {run p : ℕ}

theorem quick_party {o} {a c : Phase G} {ts msg Y} (h : quickAt o a ts msg Y = some c) : c.party = a.party := by
  induction Y generalizing c with
  | nil =>
    simp only [quickAt, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    split at h <;> cases h; rfl
  | cons y Y ih =>
    simp only [quickAt, Option.bind_eq_some_iff] at h
    obtain ⟨b, e, _, -, h⟩ := h
    split at h <;> cases h; exact (ih (c := b) e :)
theorem rights_sign (h : w.Inv m) (hi : i ∉ G.corrupt) (a : Proc G) (l k) {r : Request (types G V)} {ts} (aux : r.aux = .attempts ts) (σ) :
    let v := base w.g (.hash (.opening a.th false ts r.msg))
    let y := Hop.eval (answers (ora w.g) 0 (fun _ _ => 0) (passing D w.g w.K w.B.made i v (faceOf a.memory (k + 1))))
      (Sessions.step (V := V) D.level i l 0 a.memory (k + 1) (.inl (.sign r)))
    rights w.g ((a.sign i D l k r).via (w.B.mock i)) σ =
      .pure (if y.1.1 matches .sent _ then some (spoken (y.1.1, 0), { a with memory := y.2, phase := update a.phase k (v, v) }) else none, σ) := by
  intro v y
  simp only [Proc.sign, aux, Common.via_bind]
  exact (rights_then _ (rights_then (f := pure) (rights_cell ..) |>.trans (rights_pure ..))).trans
    ((rights_then _ (rights_inner hi w.B h.static.shown a l 0 v v (k + 1) _ σ)).trans (rights_pure ..))
theorem lefts_sign {g : Fix G} (a : Proc G) (l k) {r : Request (types G V)} {ts} (aux : r.aux = .attempts ts) (s : Mid G) :
    let v := base g (.hash (.opening a.th false ts r.msg))
    let y := Hop.eval (answers (ora g) (streams g s.keys i a.rid) (fun _ _ => 0)
      (passing D g s.keys s.made i v (faceOf a.memory (k + 1)))) (Sessions.step (V := V) D.level i l 0 a.memory (k + 1) (.inl (.sign r)))
    lefts g i (a.sign i D l k r) s = (if y.1.1 matches .sent _ then some (spoken (retag D g s.keys i v (k + 1) y).1, { a with memory := y.2, phase := update a.phase k (v, v) }) else none,
      { s with seen := [(.inl (.opening a.th false ts r.msg), v)] ++ s.seen, made := madeBy D i v (k + 1) y ++ s.made }) := by
  intro v y
  simp only [Proc.sign, aux, lefts, runs_bind]
  rw [show runs g true true true i (want (.hash (.opening a.th false ts r.msg))) s = _ from runs_want .., does_hash]
  have := lefts_inner (D := D) (g := g) (i := i) a l 0 v v (k + 1) (.inl (.sign r)) { s with seen := (.inl (.opening a.th false ts r.msg), v) :: s.seen }
  simp only [lefts] at this
  erw [this]; rfl

/-- An online phase opens. -/
theorem step_sign (hG : G.Ok) (sd : Sound w.g) (h : w.Inv (m + 1)) (hi : i ∉ G.corrupt) (k r) : w.Steps i run (.inr (.give p (.sign k r))) m := by
  have shut (no : ∀ a a', (w.S.desk i).procs p = some a → w.ProcOk i a a' → ¬ (a.live ∧ ready a.memory ∧ (i ∈ a.t.signers → r ∈ (w.S.desk i).armed) ∧ ∃ ts, r.aux = .attempts ts)) :
      w.Steps i run (.inr (.give p (.sign k r))) m := by
    refine Both.steps_none h (Nat.le_succ m) hi fun a a' hl _ ok => ⟨[], ?_, nofun, fun _ => ?_⟩
    all_goals
      have sh := ok.1.mended (i := i) w.B
      have n := no a a' hl ok
      have lv : (w.B.mended i a').live = a.live := by rw [sh.1]
      have none' (b : Proc G) (l) (e₁ : b.live = a.live) (e₂ : ready b.memory = ready a.memory) (e₃ : b.t = a.t) : b.take i D l (w.S.desk i).armed (.sign k r) = pure none := by
        unfold Proc.take; rw [e₁]; dsimp only; rw [e₂, e₃]
        split_ifs with c c'
        · unfold Proc.sign; split
          · rename_i e; exact (n ⟨c, c'.1, c'.2, _, e⟩).elim
          · rfl
        all_goals rfl
    · rw [none' a _ rfl rfl rfl]; rfl
    · rw [none' _ _ lv sh.public.2.2.1 (by rw [sh.1])]; exact rights_pure ..
  rcases h.procs i hi p with ⟨hl, -⟩ | ⟨a, a', hl, hr, ok⟩
  · exact shut fun a _ e => by cases hl.symm.trans e
  by_cases go : a.live ∧ ready a.memory ∧ (i ∈ a.t.signers → r ∈ (w.S.desk i).armed) ∧ ∃ ts, r.aux = .attempts ts
  swap; · exact shut fun _ _ e _ => by cases hl.symm.trans e; exact go
  obtain ⟨lv, rd, arm, ts, aux⟩ := go
  obtain fresh | ⟨H, at', ps, kn, past, ag, st⟩ := ok.2.2.2 lv
  · rw [fresh] at rd; cases rd
  have ad : Admits (a.sown i).i (mine w.S.recs (a.sown i).i) a.t := ok.2.1
  obtain ⟨e, s, -⟩ | ⟨sg, rd', gv, eb, b, spent, e₀, e₁, phs⟩ := st
  · exact ((Core.Sent.stage ad s).2.2.2.1 (e ▸ rd)).elim
  let v := base w.g (.hash (.opening a.th false ts r.msg))
  have ld : Loaded a.t i b := (Both.loaded_of at' ps sg e₀ rd').1
  have ow := owned_at (D := D) (g := w.g) (K := w.K) (H := H) ad
  have sb : a.memory.batch.isSome := by
    rw [eb]; exact Option.isSome_iff_ne_none.2 fun u => by rw [ow.2.2 u 0] at e₀; cases e₀
  have own : Owned i a.memory := by
    refine ⟨eb ▸ ow.1, fun n c e => ?_, fun u => by rw [u] at sb; cases sb⟩
    rcases n with _ | n
    · cases e₁.symm.trans e; exact ld.1
    obtain ⟨u, -⟩ | ⟨c', f', ts', m', u, -, -, -, -, -, -, ⟨-, u'⟩ | ⟨-, Y, u', -⟩ | ⟨-, X, y, rfl, -⟩⟩ := phs n
    · cases u.symm.trans e
    · cases u.symm.trans e; exact u'
    · cases u.symm.trans e; exact (quick_party u').trans ld.1
    · cases u.symm.trans e; exact (phase_form ld X).1
  have sh := ok.1.mended (i := i) w.B
  have take (c : Proc G) (l) (e₁ : c.live = a.live) (e₂ : ready c.memory = ready a.memory) (e₃ : c.t = a.t) : c.take i D l (w.S.desk i).armed (.sign k r) = c.sign i D l k r := by
    unfold Proc.take; rw [e₁, if_neg (not_not.2 lv)]; dsimp only; rw [e₂, e₃, if_pos ⟨rd, arm⟩]
  have L := lefts_sign (D := D) (g := w.g) (i := i) a (mine w.S.recs i) k aux w.s
  have R := rights_sign h hi (w.B.mended i a') w.shares k aux (w.z, w.u)
  rw [← take a _ rfl rfl rfl] at L
  rw [← take _ _ (by rw [sh.1]) sh.public.2.2.1 (by rw [sh.1]), show (w.B.mended i a').th = a.th by rw [sh.1]] at R
  have pub : w.shares.map (fun z => (z.1, z.2.1)) = (mine w.S.recs i).map fun z => (z.1, z.2.1) := by
    simp only [Both.shares, h.static.kept, mine, List.map_map]
    exact List.map_congr_left fun y _ => by dsimp only [comp]; split_ifs <;> rfl
  have kin := shade_step (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0)
    (ok := passing D w.g w.K w.s.made i v (faceOf a.memory (k + 1))) (c := 0) (κ' := 0) (τ' := fun _ _ => 0)
    (ok' := passing D w.g w.K w.B.made i v (faceOf (w.B.mended i a').memory (k + 1))) (c' := 0) (k := k + 1) (y := .inl (.sign r)) sh.2.1 pub nofun own
  have T := sign_true (D := D) (o := ora w.g) (κ := streams w.g w.K i a.rid) (τ := fun _ _ => 0)
    (ok := passing D w.g w.K w.s.made i v (faceOf a.memory (k + 1))) (l := mine w.S.recs i) (c := 0) (k := k) ld
    (eb ▸ batch_task ad) sb e₁ aux
  dsimp only at L R kin T
  generalize Hop.eval _ (Sessions.step (V := V) D.level i (mine w.S.recs i) 0 a.memory (k + 1) _) = y at L kin T
  generalize Hop.eval _ (Sessions.step (V := V) D.level i w.shares 0 _ (k + 1) _) = y' at R kin
  obtain ⟨⟨y₁, y₂⟩, y₃⟩ := y
  obtain ⟨⟨z₁, z₂⟩, z₃⟩ := y'
  have tr : True' w.g [(.inl (.opening a.th false ts r.msg), v)] := fun _ u => by cases List.mem_singleton.1 u; rfl
  obtain ⟨rfl, -⟩ | ⟨rfl, rfl, free, rfl, req, f₁, f₂, f₃, f₄, f₅⟩ := T
  · obtain rfl : z₁ = .quiet := by
      obtain ⟨u, -⟩ | ⟨_, _, u, -⟩ | ⟨_, _, _, _, u, -⟩ := kin.1
      exacts [u.symm, (nomatch u), (nomatch u)]
    refine Both.steps_none h (Nat.le_succ m) hi fun a₀ a₀' hl₀ hr₀ _ => ?_
    cases hl.symm.trans hl₀; cases hr.symm.trans hr₀
    exact ⟨_, L, tr, fun _ => R⟩
  obtain ⟨z, rfl⟩ : ∃ z, z₁ = .sent z := by
    obtain ⟨-, u | ⟨_, u⟩⟩ | ⟨_, _, -, u⟩ | ⟨_, _, _, _, u, -⟩ := kin.1
    exacts [(nomatch u), (nomatch u), ⟨_, u⟩, (nomatch u)]
  obtain ⟨nil, s', hd, ec, -⟩ := phase_nil (D := D) (o := ora w.g) (ts := ts) (msg := r.msg) ld
  let m₁ : Memory G := { a.memory with phases := (update (update a.memory.phases 0 (some (spend (fun n => spent n ∨ n ∈ ts) b))) (k + 1)
    (some (phaseAt D (ora w.g) a.t b ts r.msg []).2)) }
  let c : Proc G := { a with memory := m₁, phase := update a.phase k (v, v) }
  let c' : Proc G := { w.B.mended i a' with th := a.th, memory := z₃, phase := update (w.B.mended i a').phase k (v, v) }
  let fm := faceOf m₁ (k + 1)
  have ef : fm = faceAt (phaseAt D (ora w.g) a.t b ts r.msg []).2 := by simp only [fm, faceOf, m₁, update_self]
  have ech : echoIn m₁ (k + 1) = a.t.holders := by simp only [echoIn, lastOf, m₁, update_self, Option.mem_def.1 hd, Option.map_some, Option.elim_some, ec]
  have inf : i ∈ fm.echo := by rw [face_echo, ech]; exact sg
  have made : madeBy D i v (k + 1) ((Response.sent {}, fun _ => 0), m₁) = ((List.finRange G.n).map fun j => (i, j, v, D.wire.said fm i 0)).reverse := by
    simp only [madeBy, ech, if_pos sg]; rfl
  have shc : Shadow c c' := ⟨by simp only [c, c']; rw [sh.1], kin.2, sh.2.2⟩
  have dc : c.depth ≠ 0 := by simp [Proc.depth, c, m₁, sb]
  have st : stamp a c = some (a.t, a.rid, a.age) := if_neg dc
  have agc : aged a c = { c with age := a.age + 1 } := by rw [aged, if_neg dc]
  have agc' : aged (w.B.mended i a') c' = { c' with age := a.age + 1 } := by rw [aged, if_neg (shc.public.1 ▸ dc), sh.1]
  refine Both.steps_shell (wd := .clear {} (tagsOn D w.g w.K i v fm {})) (b := c) h hl hr L fun A bu => ?_
  refine ⟨.clear z 0, c', (w.signed i v a.age fm).B, w.z, w.u, w.fedX, (w.signed i v a.age fm).opened, w.fedY, w.told, R, by rw [st, stamp, if_neg (shc.public.1 ▸ dc), shc.1, sh.1], fun d l => ?_, ?_⟩
  · have e₂ : ((aged (w.B.mended i a') c').phase k).1 = v := by simp [agc', c']
    have e₃ : faceOf (aged (w.B.mended i a') c').memory (k + 1) = fm := by rw [agc']; exact kin.2.face _
    have T : acts w.g (tagged i v fm {}) (Both.shell w.B d l) (w.z, w.u) =
        .pure ((tagsOn D w.g w.K i v fm {}, Both.shell (w.signed i v a.age fm).B d l), w.z, w.u) := by
      simp only [tagged, tagsOn, if_pos inf]
      refine (acts_then _ (acts_get ..)).trans ?_
      refine (acts_then _ (acts_lift _ (rights_each (v := fun j => echo w.g w.K i j v (D.wire.said fm i 0)) fun j => h.echo i j v _ _))).trans ?_
      exact (acts_then _ (acts_set ..)).trans (acts_pure ..)
    simp only [truly, e₂, e₃]
    exact (acts_then (fun y => pure (Word.clear {} y)) T).trans (acts_pure ..)
  rw [st] at bu ⊢
  let e : Event (layered D) := .step i run (.inr (.give p (.sign k r))) (.clear {} (tagsOn D w.g w.K i v fm {}), some (a.t, a.rid, a.age)) []
  let W := w.grown i p [(.inl (.opening a.th false ts r.msg), v)] e
  have hW : W.Inv m := (h.mono (Nat.le_succ m)).grow tr A
  have ages' : ages W.S.log i a.rid = a.age :: ages w.S.log i a.rid := by simp [W, Both.grown, e, ages, Log.add]
  have dup (l : W.Line i a.rid) : a.age ∉ ages w.S.log i a.rid := by
    rw [Both.Line, ages'] at l; exact (List.nodup_cons.1 l).1
  have bg : W.Began i false v a.t (a.sown i) a.th H b ts r.msg := ⟨at'.ext, ps.ext A at', sg, kn, e₀, rd', gv, nofun, .head _⟩
  have agW : W.Aged i a.rid (a.age + 1) := fun n u => by
    rw [ages']; exact (Nat.lt_succ_iff_lt_or_eq.1 u).elim (fun u => .tail _ (ag n u)) fun u => u ▸ .head _
  obtain ⟨pool, res⟩ := ld.2.2.2.2.2
  have desc (l : W.Line i a.rid) (f' v' t' x' th' H' b' ts' m') (b₀ : W.Began i f' v' t' x' th' H' b' ts' m') (s₀ : w.Opened f' v' i)
      (e₅ : x'.rid = a.rid) : a.th = th' ∧ ∀ τ ∈ ts', Both.Spent a τ := by
    obtain ⟨-, -, -, -, -, -, q₇, q₈⟩ := h.phases.opened i f' v' t' x' th' H' b' ts' m' (h.began_old A s₀ b₀) s₀
    have lt : w.opened (v', i) < a.age := not_le.1 fun u => dup l (e₅ ▸ q₇ _ (Nat.lt_succ_of_le u))
    have := (q₈ (e₅ ▸ Both.Line.ext l)).1 p a hl lv (by simp [Proc.depth, sb]) e₅.symm lt
    exact ⟨this.1, this.2.2⟩
  obtain ⟨I, up⟩ := hW.signed (n := a.age) (fc := fm) A bg ef (fun sgn S key k' u => by
      have : (mine w.S.recs i).map (·.2.1) = w.B.kept.map (·.2) := by
        simpa only [Both.shares, List.map_map, comp_def] using (congrArg (List.map (·.2)) pub).symm
      exact (this ▸ req S key k' u : r = _) ▸ ((h.static.armed i).2 r (arm sgn)).ext) f₁ f₂ f₃ f₅ agW
    (fun l q c₀ u lv₀ d₀ r₀ lt => by
      have : q ≠ p := by rintro rfl; simp [W, Both.grown] at u
      simp only [W, Both.grown, update_self, update_of_ne this] at u
      obtain ⟨n, -⟩ | ⟨_, _, n, -, ok₀⟩ := h.procs i hi q <;> cases u.symm.trans n
      obtain fr | ⟨_, -, -, -, -, ag₀, -⟩ := ok₀.2.2.2 lv₀
      · rw [fr] at d₀; exact d₀ rfl
      · exact dup l ((show c₀.rid = a.rid from r₀) ▸ ag₀ _ lt))
    fun l f' v' t' x' th' H' b' ts' m' b₀ s₀ e₅ => ⟨(desc l _ _ _ _ _ _ _ _ _ b₀ s₀ e₅).1.symm, fun τ u u' => by
      have := (desc l _ _ _ _ _ _ _ _ _ b₀ s₀ e₅).2 τ u' _ e₁ { pool with image := fun n => if spent n then none else pool.image n } (by simp [spend, res])
      exact f₅ pool (by rw [res]; rfl) τ u (by simpa [f₄ τ u] using this)⟩
  have here : (W.signed i v a.age fm).Spoke v i {} := lookup_at
  have rdc : ready m₁ := by simp [ready, m₁, spend, res]
  have more (τ) (u : τ ∈ ts ∨ Both.Spent a τ) : Both.Spent { c with age := a.age + 1 } τ := by
    rintro _ ⟨⟩ q mq
    simp only [spend, res, Option.map_some, Option.join_some, Option.mem_def, Option.some.injEq] at mq
    subst mq; dsimp only; split_ifs with d
    · rfl
    have := u.resolve_left (fun u => d (.inr u)) _ e₁ { pool with image := fun n => if spent n then none else pool.image n } (by simp [spend, res])
    simpa [show ¬ spent τ from fun u => d (.inl u)] using this
  have A₀ : Apart w.s.seen := fun a u b u' => A a (List.mem_append_right _ u) b (List.mem_append_right _ u')
  have other (n) (d : n ≠ k) (u : (a.memory.phases (n + 1)).isSome) : (a.phase n).1 ≠ v := fun e => by
    obtain ⟨u', -⟩ | ⟨q, f', ts', m', -, r₂, -, -, -, r₆, -⟩ := phs n
    · rw [u'] at u; cases u
    obtain ⟨-, -, rfl, -⟩ := opening_eq A (List.mem_append_right _ (e ▸ r₂)) bg.seen
    obtain ⟨τ, u⟩ := List.exists_mem_of_ne_nil _ f₁
    have := r₆ τ u _ e₁ { pool with image := fun n => if spent n then none else pool.image n } (by simp [spend, res])
    exact f₅ pool (by rw [res]; rfl) τ u (by simpa [f₄ τ u] using this)
  have qk : a.quick k = none := by
    obtain ⟨-, u⟩ | ⟨q, -, -, -, u, -⟩ := phs k
    exacts [u, by cases free.symm.trans u]
  refine (fun J : ((W.signed i v a.age fm).seated i p { c with age := a.age + 1 } { c' with age := a.age + 1 }).Inv m => ?_) <| I.seat (p := p) hi (a := { c with age := a.age + 1 }) (a' := { c' with age := a.age + 1 })
    ⟨⟨by rw [shc.1], shc.2⟩, ok.2.1, .tail _ ok.2.2.1, fun _ => .inr ⟨H, bg.1, bg.2.1.signed, kn, past, agW,
      .inr ⟨sg, rd', gv, eb, b, _, e₀, rfl, fun n => ?_⟩⟩⟩ (fun f' v' t' x' th' H' b' ts' m' b₀ s₀ l _ _ e₅ _ => ?_)
    fun v' v₀ t' x' th' H' b' ts' m' Y s₀ b₀ sm l _ _ e₅ lt => ?_
  · rw [agc, agc', made]
    simp only [Both.seated, Both.signed, W, Both.grown, update_self, update_idem] at J
    exact J
  · by_cases d : n = k
    · subst d
      refine .inr ⟨_, false, ts, r.msg, update_self .., by simp [c, Both.signed, W, Both.grown], ?_, by simp [c, qk], nofun, fun τ u => more τ (.inl u), fun k' u e => ?_,
        .inr (.inr ⟨nofun, [], {}, rfl, nil, by simp only [c, update_self]; exact .first, by simp only [c, update_self]; exact here, fun u => (u rfl).elim⟩)⟩
      · show ((W.signed i v a.age fm).B.said.lookup ((c.phase n).1, i)).isSome
        simp only [c, update_self]; rw [show _ = _ from here]; rfl
      · by_contra d
        exact other k' d (by simpa [c, m₁, d] using u) (by simpa [c, update_of_ne d] using e)
    · have e₆ : m₁.phases (n + 1) = a.memory.phases (n + 1) := by simp [m₁, d]
      have e₇ : c.phase n = a.phase n := update_of_ne d ..
      refine (phs n).imp (fun u => ⟨e₆.trans u.1, u.2⟩) fun ⟨q, f', ts', m', r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈⟩ => ⟨q, f', ts', m', e₆.trans r₁, e₇ ▸ .tail _ r₂, ?_, r₄, r₅,
        fun τ u => more τ (.inr (r₆ τ u)), fun k' u e => ?_,
        r₈.imp_right (·.imp (fun ⟨s₀, Y, s₁, s₂, s₃, s₄⟩ => ⟨s₀, Y, s₁, s₂, e₇ ▸ s₃.mono (List.subset_cons_self ..), e₇ ▸ s₄⟩)
          fun ⟨s₀, X, y, s₁, s₂, s₃, s₄, s₅⟩ => ⟨s₀, X, y, s₁, s₂, e₇ ▸ s₃.mono (List.subset_cons_self ..), e₇ ▸ up _ _ _ s₄, e₇ ▸ s₅⟩)⟩
      · show (W.signed i v a.age fm).Opened f' (c.phase n).1 i
        rw [e₇]; cases f'
        swap; · exact r₃
        obtain ⟨y, u⟩ := Option.isSome_iff_exists.1 (show (w.B.said.lookup ((a.phase n).1, i)).isSome from r₃)
        show ((W.signed i v a.age fm).B.said.lookup ((a.phase n).1, i)).isSome
        rw [show _ = _ from up _ _ _ u]; rfl
      · by_cases d' : k' = k
        · subst d'
          exact (other n d (by rw [r₁]; rfl) (by simpa [c, update_of_ne d] using e.symm)).elim
        · exact r₇ k' (by simpa [c, m₁, d'] using u) (by simpa [c, update_of_ne d, update_of_ne d'] using e)
  · by_cases d : (v', i) = (v, i)
    · cases d
      obtain ⟨rfl, -, rfl, -⟩ := opening_eq A b₀.seen bg.seen
      exact ⟨rfl, rdc, fun τ u => more τ (.inl u)⟩
    · have s₁ : w.Opened f' v' i := by
        cases f'; exacts [(show ((W.signed i v a.age fm).B.said.lookup (v', i)).isSome → (w.B.said.lookup (v', i)).isSome from fun s => (lookup_ne d ▸ s :)) s₀, s₀]
      have := desc (e₅ ▸ l :) f' v' t' x' th' H' b' ts' m' (hW.began_gave A b₀ b₀.1 b₀.2.2.2.2.2.2.1 b₀.2.2.2.2.1 b₀.2.2.2.2.2.1 b₀.seen) s₁ e₅.symm
      exact ⟨this.1, rdc, fun τ u => more τ (.inr (this.2 τ u))⟩
  · obtain ⟨k', e₆, q, e₇, e₈⟩ := h.told_step (run := run) (x := .inr (.give p (.sign k r))) (y := .clear {} (tagsOn D w.g w.K i v fm {})) (t₀ := a.t)
      (dS := W.S.desk) (dB := W.B.desk) hl A lv (by simp [Proc.depth, sb]) v' v₀ t' x' th' H' b' ts' m' Y s₀
      (hW.began_gave A b₀ b₀.1 b₀.2.2.2.2.2.2.1 b₀.2.2.2.2.1 b₀.2.2.2.2.2.1 b₀.seen) sm l e₅ lt
    have d : k' ≠ k := by rintro rfl; cases free.symm.trans e₇
    exact ⟨k', by simpa [c, update_of_ne d] using e₆, q, by simpa [c, m₁, d] using e₇, e₈⟩
end MoulinHelped.Sealed.OnBytes.Core
