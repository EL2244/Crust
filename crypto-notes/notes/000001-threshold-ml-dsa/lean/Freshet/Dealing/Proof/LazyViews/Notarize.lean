import Freshet.Dealing.Proof.LazyViews.Quiet
/-! # A notarize vote on both sides

The lazy game's vote reads `G` at the party's columns, which are the views game's polynomials at its point, so the views
game makes the same calls. The row that it shows is the views' row plus the reduction's shift. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {m : Marks G} {τ : Joint G} {κ : Fin G.U} {l : Party G} {α β γ : Type}

/-! ## Steps of the views game that read its oracles -/
/-- A move of the views game that runs the program `P` on its oracles and then changes its state, against the same program
run by the lazy game. -/
theorem both_viewsMove (hG : G.Valid) (h : Link κ m τ) (hex : ∀ z, ¬ m.ex z) (P : Views.O G.views γ) (mv : VMove G)
    (f : γ → mv.Reply × Views.State G.views) (e : bareStep a mv τ.VS = f <$> P) {k : γ → LM G α}
    {g : mv.Reply → SM G β} {Q : α → β → Joint G → Prop}
    (hk : ∀ x σ, Link κ m σ → Reads τ σ → (NoDraw (P.via emb) → Eval σ.tab (P.via emb) x) →
      Both a { σ with VS := (f x).2 } (k x) (g (f x).1) Q) :
    Both a τ (lRun (P.via emb) >>= k) (liftV mv >>= g) Q := by
  have c := both_run (a := a) hG h hex (P.via emb) (calls_emb P)
  unfold Both at c ⊢
  rw [runR_runO_emb] at c
  rw [runL_bind, runR_bind, runR_liftV, hV_eq, e, lawWith_map, PMF.map_comp, PMF.map_comp, PMF.bind_map]
  have c' := Coupled.of_map (f := id) (by simpa only [PMF.map_id] using c)
  exact Cpl.bind c' fun r r' ⟨e1, e2, e3, e4⟩ => by
    have := hk r.1.1 _ e2 e3 e4
    simp only [id] at e1
    simp only [Function.comp]
    rw [← e1]; exact this
/-- A call of `G` at a point that the views game's table holds. -/
theorem runR_ask_g_bind {z : Views.GIn G.views} {x : z.Ans} (R : Sim G) (VS : Views.State G.views) {TV : TabV G}
    (h : TV (.g z) = some x) (g : z.Ans → SM G β) :
    runR a (ask (.g z) >>= g) R (VS, TV) = runR a (g x) R (VS, TV) := by
  rw [runR_bind, runR_ask_g, show roV (Views.Point.g z) TV = PMF.pure (x, TV) from ro_some _ h, PMF.pure_map,
    PMF.pure_bind]
theorem both_ask_g {σ : Joint G} {z : Views.GIn G.views} {x : z.Ans} (h : σ.TV (.g z) = some x) {p : LM G α}
    {g : z.Ans → SM G β} {Q : α → β → Joint G → Prop} (k : Both a σ p (g x) Q) : Both a σ p (ask (.g z) >>= g) Q := by
  unfold Both at k ⊢; rw [runR_ask_g_bind _ _ h]; exact k

/-! ## The party's own rows -/
theorem lRun_each_pure {n : ℕ} (f : Fin n → O G α) (x : Fin n → α) (st : LState G)
    (h : ∀ i, lRun (f i) st = pure (x i, st)) : lRun (each n f) st = pure (x, st) := by
  induction n with
  | zero => exact congrArg (fun y => (pure (y, st) : O G _)) (funext fun i => i.elim0)
  | succ n ih =>
    rw [each_succ, lRun_bind]
    show lRun (f 0) st >>= _ = _
    rw [h 0, pure_bind]
    show (lRun (each n (fun i => f i.succ) >>= fun v => pure (Fin.cons (x 0) v : Fin (n + 1) → α))) st = _
    rw [lRun_bind]
    show lRun (each n fun i => f i.succ) st >>= _ = _
    rw [ih _ (fun i => x i.succ) fun i => h i.succ, pure_bind]
    exact congrArg (fun y => (pure (y, st) : O G _)) (Fin.cons_self_tail x)
/-- The row that party `l` shows for polynomial `k` of view `v` in the lazy game, if it has one. -/
def ownVal (st : LState G) (κ : Fin G.U) (l : Party G) (d : Deal G) (v : Fin G.V) (k : Fin 4) : Option (Row G) :=
  if l ∈ d.base then some ((st.rows κ l).getD (fun _ _ _ => 0) v k) else ((st.s.proc κ l).rows).map fun r => r v k
theorem lRun_ownRow (st : LState G) (d : Deal G) (v : Fin G.V) (k : Fin 4) :
    lRun (ownRow st.s κ l d v k) st = pure (ownVal st κ l d v k, st) := by
  unfold ownRow ownVal
  split_ifs <;> rfl
/-- **The row shown is the views game's row plus the reduction's shift.** -/
theorem ownVal_eq (hG : G.Valid) (h : Link κ m τ) {d : Deal G} {φ : Free G} {ρ : Party G → Fin G.V → Fin 4 → Row G}
    (w : SessWith τ κ d φ ρ) (hl : l ∉ G.C) (v : Fin G.V) (k : Fin 4) {r : Row G} (hr : ownVal τ.L κ l d v k = some r)
    (y : G.F) : Locks.evalRow r y =
      Locks.dealt G.x d.base (fun b => ρ b v k) (G.x l) y + Locks.evalRow (rowShift τ.R.l κ d v k l) y := by
  unfold ownVal at hr
  unfold rowShift
  by_cases hb : l ∈ d.base
  · rw [if_pos hb, (w.honest l hb hl).1] at hr
    rw [if_pos hb, Locks.evalRow_zero, add_zero, Locks.dealt_at_base G.x (x_inj hG) G.f d.base _ l hb,
      ← Option.some.inj hr]
    rfl
  rw [if_neg hb] at hr
  rw [if_neg hb]
  obtain ⟨rL, h1, rfl⟩ := Option.map_eq_some_iff.1 hr
  have h2 := (h.same.proc κ l).rows
  rw [h1] at h2
  obtain ⟨rR, h3⟩ := Option.isSome_iff_exists.1 h2.symm
  rw [h3, dealt_baseRow hG h w, w.rows l rL rR h1 h3]
  have : (fun τ' => rR v k τ' - ∑ b ∈ d.base, Locks.lag G.x d.base b (G.x l) * baseRow τ.R.l κ d v k b τ') =
      rR v k - Locks.rowAt G.x d.base (baseRow τ.R.l κ d v k) (G.x l) := rfl
  show _ = _ + Locks.evalRow (fun τ' => rR v k τ' - ∑ b ∈ d.base, Locks.lag G.x d.base b (G.x l) * baseRow τ.R.l κ d v k b τ') y
  rw [this, Locks.evalRow_sub, Locks.evalRow_rowAt]
  ring
theorem each_four_some {x : Fin 4 → Option β} (h : ∀ k, (x k).isSome) :
    ∃ r : Fin 4 → β, (each 4 fun k => x k : Option (Fin 4 → β)) = some r ∧ ∀ k, x k = some (r k) := by
  choose r hr using fun k => Option.isSome_iff_exists.1 (h k)
  refine ⟨r, ?_, hr⟩
  simp only [each, hr]
  exact congrArg some (funext fun k => by fin_cases k <;> rfl)
theorem each_four_none {x : Fin 4 → Option β} (h : x 0 = none) : (each 4 fun k => x k : Option (Fin 4 → β)) = none := by
  simp only [each, h]; rfl

/-! ## The vote -/
/-- The calls of a notarize vote, with the values `col` of the first lock's column. -/
def voteCalls (l : Party G) (tab : Dig) (M : Bytes) (col : (Fin 2 → G.F) → G.F → G.F) :
    Views.O G.views (Dig × (Fin 2 → G.F) × (Party G → G.Tag) × (Fin 32 → Fin 256)) := do
  let dig ← Views.hashG (.digest (List.ofFn tab ++ M))
  let α ← Views.hashG (.mult dig)
  let tags ← each G.N fun j => Views.hashG (.tag dig false l j (col α (G.x j)))
  let chk ← Views.hashG (.check dig l (col α 0))
  pure (dig, α, tags, chk)
theorem voteCalls_emb (l : Party G) (tab : Dig) (M : Bytes) (col : (Fin 2 → G.F) → G.F → G.F) :
    (voteCalls l tab M col).via emb = (do
      let dig ← read (.g (.digest (List.ofFn tab ++ M)))
      let α ← read (.g (.mult dig))
      let tags ← each G.N fun j => read (.g (.tag dig false l j (col α (G.x j))))
      let chk ← read (.g (.check dig l (col α 0)))
      pure (dig, α, tags, chk) : O G (Dig × (Fin 2 → G.F) × (Party G → G.Tag) × (Fin 32 → Fin 256))) := by
  simp only [voteCalls, Views.hashG, via_bind, via_call, via_pure]
  refine congrArg _ (funext fun dig => congrArg _ (funext fun α => ?_))
  congr 1
  exact (via_each _ _).trans (congrArg _ (funext fun j => via_call _ _))
theorem mix_add (α : Fin 2 → G.F) (P Q : Fin 4 → G.F) : mix α (fun k => P k + Q k) = mix α P + mix α Q := by
  unfold mix; ring

/-- What the reduction does for a notarize vote once its records are up to date. -/
def notarizeRest (κ : Fin G.U) (l : Party G) (v : Fin G.V) (M : Bytes) (st : LState G) :
    SM G (Option (Views.Vote1 G.views)) :=
  let p := st.s.proc κ l
  match p.deal, p.table with
  | some d, some (tabF, entries) =>
    if st.s.HoldsDeal κ l d ∧ (entries v).isSome ∧ G.view M = G.global κ v ∧ p.v1 v = none ∧
        (l ∈ d.base ∨ p.rows.isSome) then do
      let rep ← liftV (.notarize l (G.index κ v) (Names.named κ M))
      match rep with
      | some vote => do
        let dig ← ask (.g (.digest (List.ofFn tabF ++ M)))
        let α ← ask (.g (.mult dig))
        let shift : G.F → G.F := fun y => mix α fun k => Locks.evalRow (rowShift st κ d v k l) y
        modifyL fun st =>
          let p' := { (st.s.proc κ l) with v1 := update (st.s.proc κ l).v1 v (some (M, dig, vote.chk)) }
          { st with s := st.s.put κ l p' }
        pure (some ⟨fun y => (show G.F from vote.row y) + shift y, vote.tags, vote.chk⟩)
      | none => pure none
    else pure none
  | _, _ => pure none

theorem update_two {ι ι' β : Type} [DecidableEq ι] [DecidableEq ι'] (f : ι → ι' → β) (i : ι) (j : ι') (x : β) (i' : ι)
    (j' : ι') : update f i (update (f i) j x) i' j' = if i' = i ∧ j' = j then x else f i' j' := by
  by_cases e : i' = i
  · subst e
    by_cases e' : j' = j
    · subst e'; simp
    · simp [e']
  · simp [e]
theorem tab_g (σ : Joint G) (z : Views.GIn G.views) : σ.tab (.g z) = σ.TL (.g z) := if_neg fun h => h
/-- The record of a notarize vote on both sides and in the views game keeps the relation. -/
theorem vote_rel (hG : G.Valid) {σ : Joint G} (rel : Rel κ σ) (hr : SessReady κ σ) {d : Deal G}
    (held : heldDeal σ.L.s κ = some d) (v : Fin G.V) (e : Bytes × Dig × (Fin 32 → Fin 256)) :
    Rel κ (σ.setS (σ.L.s.put κ l { σ.L.s.proc κ l with v1 := update (σ.L.s.proc κ l).v1 v (some e) })
      (σ.R.l.s.put κ l { σ.R.l.s.proc κ l with v1 := update (σ.R.l.s.proc κ l).v1 v (some e) })
      { σ.VS with v1 := update σ.VS.v1 l (update (σ.VS.v1 l) (G.index κ v) (some (named1 κ e))) }) := by
  obtain ⟨φ, ρ, w⟩ := rel.sessOK hG hr held
  have sp := rel.link.same.proc κ l
  have q : Quiet { σ.L.s.proc κ l with v1 := update (σ.L.s.proc κ l).v1 v (some e) } (σ.L.s.proc κ l) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine rel.putQuiet hG (hr (by simp [held])) ?_ q rfl rfl rfl rfl (fun l' v' hl' => ?_) ?_
    fun τ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip); exact (update_two _ _ _ _ _ _).trans (if_neg fun c => index_ne e c.2)
  · exact ⟨sp.deal, sp.plan, sp.keys, sp.table, congrArg (fun u => update u v _) sp.v1, sp.v3, sp.gotC, sp.gotH,
      sp.inbox, sp.rows⟩
  · have old := rel.link.votes.v1 l' v' hl'
    refine (update_two σ.VS.v1 l (G.index κ v) (some (named1 κ e)) l' (G.index κ v')).trans ?_
    by_cases c : l' = l ∧ G.index κ v' = G.index κ v
    · obtain ⟨rfl, c2⟩ := c
      obtain rfl := index_inj c2
      rw [put_self]
      exact (if_pos ⟨rfl, rfl⟩).trans (by simp)
    · refine (if_neg c).trans (old.trans ?_)
      by_cases c' : l' = l
      · subst c'
        rw [put_self]
        exact congrArg _ (update_of_ne (fun c2 : v' = v => c ⟨rfl, c2 ▸ rfl⟩) _ _).symm
      · rw [put_ne _ _ fun c => c' c.2]
  · exact ⟨d, φ, ρ, w.put rfl q (w.inbox l) (w.rows l)⟩

theorem act_notarize {s : State G} {d : Deal G} {tab : Dig} {ent : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))}
    (hd : (s.proc κ l).deal = some d) (ht : (s.proc κ l).table = some (tab, ent)) (v : Fin G.V) (M : Bytes) :
    act s κ l a (.notarize v M) =
      if s.HoldsDeal κ l d ∧ (ent v).isSome ∧ G.view M = G.global κ v ∧ (s.proc κ l).v1 v = none then do
        let rows ← each 4 fun k => ownRow s κ l d v k
        match (each 4 fun k => rows k : Option (Fin 4 → Row G)) with
        | some r => do
          let dig ← read (.g (.digest (List.ofFn tab ++ M)))
          let α ← read (.g (.mult dig))
          let tags ← each G.N fun j => read (.g (.tag dig false l j (mix α fun k => (s.proc κ l).column d v k (G.x j))))
          let chk ← read (.g (.check dig l (mix α fun k => (s.proc κ l).column d v k 0)))
          pure (some ⟨fun y => mix α fun k => Locks.evalRow (r k) y, tags, chk⟩,
            s.put κ l { s.proc κ l with v1 := update (s.proc κ l).v1 v (some (M, dig, chk)) })
        | none => pure (none, s)
      else pure (none, s) := by
  simp only [act, hd, ht]; rfl
theorem act_notarize_none {s : State G} (h : (s.proc κ l).deal = none ∨ (s.proc κ l).table = none) (v : Fin G.V)
    (M : Bytes) : act s κ l a (.notarize v M) = pure (none, s) := by
  rcases h with h | h
  · simp only [act, h]
  · simp only [act, h]; split <;> simp_all

theorem notarize_core (hG : G.Valid) (v : Fin G.V) (M : Bytes) (hl : l ∉ G.C) (h : Rel κ τ) (hr : SessReady κ τ)
    (sL : Synced κ τ.L) :
    Both a τ (lRun (act τ.L.s κ l a (.notarize v M)) >>= fun r => modify (fun st => { st with s := r.2 }) >>= fun _ =>
      pure r.1) (notarizeRest κ l v M τ.R.l) (Good κ) := by
  have sp := h.link.same.proc κ l
  have refuse : Both a τ (lRun (pure (none, τ.L.s) : O G (Option (Ask.notarize v M).Value × State G)) >>= fun r =>
      modify (fun st => { st with s := r.2 }) >>= fun _ => pure r.1) (pure none) (Good κ) :=
    (Both.pure (.inr ⟨rfl, h⟩) : Both a τ (pure none) (pure none) (Good κ))
  simp only [notarizeRest, ← sp.deal, ← sp.table, ← sp.v1, ← h.link.same.holdsDeal, ← sp.rows]
  rcases hd : (τ.L.s.proc κ l).deal with _ | d
  · rw [act_notarize_none (.inl hd)]; exact refuse
  rcases ht : (τ.L.s.proc κ l).table with _ | ⟨tab, ent⟩
  · rw [act_notarize_none (.inr ht)]; exact refuse
  rw [act_notarize hd ht]
  dsimp only
  by_cases hc : τ.L.s.HoldsDeal κ l d ∧ (ent v).isSome ∧ G.view M = G.global κ v ∧ (τ.L.s.proc κ l).v1 v = none
  swap
  · rw [if_neg hc, if_neg fun c => hc ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩]; exact refuse
  rw [if_pos hc, lRun_bind, LawfulMonad.bind_assoc]
  have rows := lRun_each_pure (fun k => ownRow τ.L.s κ l d v k) (ownVal τ.L κ l d v) τ.L (lRun_ownRow τ.L d v)
  have first : ∀ {β γ : Type} (k : (Fin 4 → Option (Row G)) → LM G β) (q : SM G γ) Q, Both a τ (k (ownVal τ.L κ l d v)) q Q →
      Both a τ (lRun (each 4 fun k => ownRow τ.L.s κ l d v k) >>= k) q Q := by
    intro β γ k q Q c
    unfold Both runL at c ⊢
    have : (lRun (each 4 fun k => ownRow τ.L.s κ l d v k) >>= k).run τ.L = (k (ownVal τ.L κ l d v)).run τ.L := by
      show lRun _ τ.L >>= _ = _
      rw [rows, pure_bind]; rfl
    rw [this]; exact c
  refine first _ _ _ ?_
  by_cases hrow : l ∈ d.base ∨ (τ.L.s.proc κ l).rows.isSome
  swap
  · have : ownVal τ.L κ l d v 0 = none := by
      unfold ownVal
      rw [if_neg fun c => hrow (.inl c), Option.not_isSome_iff_eq_none.1 fun c => hrow (.inr c)]; rfl
    rw [each_four_none this, if_neg fun c => hrow c.2.2.2.2]
    exact refuse
  obtain ⟨r, e4, hr4⟩ := each_four_some (x := ownVal τ.L κ l d v) fun k => by
    unfold ownVal
    split_ifs with hb
    · rfl
    · simpa using hrow.resolve_left hb
  rw [e4, if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hrow⟩]
  have held : heldDeal τ.L.s κ = some d := (heldDeal_iff hG).2 ⟨l, hl, hc.1⟩
  obtain ⟨φ, ρ, w⟩ := h.sessOK hG hr held
  obtain ⟨P, hP, eP⟩ := w.locks v
  have hL : 0 < G.L := hG.2.2.2.2.2.2.2.1
  let col : (Fin 2 → G.F) → G.F → G.F := fun α x => mix α fun k => (τ.L.s.proc κ l).column d v k x
  have hcol : ∀ α x, Views.firstLock (St := G.views) P α x (G.x l) = col α x := fun α x => by
    show mix α (fun k => P k x (G.x l)) = _
    exact congrArg (mix α) (funext fun k => (eP k x _).trans (column_eq hG h.link w sL hl hd v k x).symm)
  have htab := h.link.votes.tabs l (keyOf v) hl
  rw [ht, ← index_div] at htab
  have hv1 : τ.VS.v1 l (G.index κ v) = none := (h.link.votes.v1 l v hl).trans (congrArg _ hc.2.2.2)
  obtain ⟨hview, hbody⟩ := place_named hc.2.2.1
  have hent : (Views.entAt (St := G.views) (G.ents κ ent (G.index κ v / G.views.L)) (G.index κ v)).isSome := by
    rw [index_div, entAt_ents κ ent v hL, Option.isSome_map]; exact hc.2.1
  let f : Dig × (Fin 2 → G.F) × (Party G → G.Tag) × (Fin 32 → Fin 256) →
      (Views.Move.notarize (St := G.views) l (G.index κ v) (Names.named κ M)).Reply × Views.State G.views := fun x =>
    (some ⟨fun y => Views.firstLock (St := G.views) P x.2.1 (G.x l) y, x.2.2.1, x.2.2.2⟩,
      { τ.VS with v1 := update τ.VS.v1 l (update (τ.VS.v1 l) (G.index κ v) (some (Names.named κ M, x.1, x.2.2.2))) })
  have step : bareStep a (.notarize l (G.index κ v) (Names.named κ M)) τ.VS = f <$> voteCalls l tab M col := by
    refine (congrArg (fun x => notarizeAt (St := G.views) x l (G.index κ v) (Names.named κ M) τ.VS) hbody).trans ?_
    simp only [notarizeAt, hP, htab, Option.map_some]
    rw [if_pos ⟨hl, hview, hv1, hent⟩]
    rw [show col = fun α x => Views.firstLock (St := G.views) P α x (G.x l) from funext fun α => funext fun x => (hcol α x).symm]
    simp only [voteCalls, _root_.map_bind, map_pure]
    rfl
  have left : (lRun (do
        let dig ← read (.g (.digest (List.ofFn tab ++ M)))
        let α ← read (.g (.mult dig))
        let tags ← each G.N fun j => read (.g (.tag dig false l j (col α (G.x j))))
        let chk ← read (.g (.check dig l (col α 0)))
        pure (some (⟨fun y => mix α fun k => Locks.evalRow (r k) y, tags, chk⟩ : Views.Vote1 G.views),
          τ.L.s.put κ l { τ.L.s.proc κ l with v1 := update (τ.L.s.proc κ l).v1 v (some (M, dig, chk)) }) :
          O G (Option (Views.Vote1 G.views) × State G)) >>= fun r =>
        (modify (fun st => { st with s := r.2 }) >>= fun _ => pure r.1 : LM G _)) =
      lRun ((voteCalls l tab M col).via emb) >>= fun x =>
        (modify (fun st => { st with s := τ.L.s.put κ l { τ.L.s.proc κ l with
          v1 := update (τ.L.s.proc κ l).v1 v (some (M, x.1, x.2.2.2)) } }) >>= fun _ =>
        pure (some (⟨fun y => mix x.2.1 fun k => Locks.evalRow (r k) y, x.2.2.1, x.2.2.2⟩ : Views.Vote1 G.views))) := by
    have e : (do
        let dig ← read (.g (.digest (List.ofFn tab ++ M)))
        let α ← read (.g (.mult dig))
        let tags ← each G.N fun j => read (.g (.tag dig false l j (col α (G.x j))))
        let chk ← read (.g (.check dig l (col α 0)))
        pure (some (⟨fun y => mix α fun k => Locks.evalRow (r k) y, tags, chk⟩ : Views.Vote1 G.views),
          τ.L.s.put κ l { τ.L.s.proc κ l with v1 := update (τ.L.s.proc κ l).v1 v (some (M, dig, chk)) }) :
          O G (Option (Views.Vote1 G.views) × State G)) = (voteCalls l tab M col).via emb >>= fun x =>
        pure (some (⟨fun y => mix x.2.1 fun k => Locks.evalRow (r k) y, x.2.2.1, x.2.2.2⟩ : Views.Vote1 G.views),
          τ.L.s.put κ l { τ.L.s.proc κ l with v1 := update (τ.L.s.proc κ l).v1 v (some (M, x.1, x.2.2.2)) }) := by
      rw [voteCalls_emb]
      simp only [LawfulMonad.bind_assoc, pure_bind]
    rw [e, lRun_bind, LawfulMonad.bind_assoc]
    rfl
  refine (congrArg (fun p => Both a τ p _ _) left).mpr
    (both_viewsMove hG h.link (fun _ => id) (voteCalls l tab M col) _ f step fun x σ lk rd ev => ?_)
  rw [voteCalls_emb] at ev
  have nd : ∀ z : Point G, NoDraw (read z) := fun _ _ => trivial
  have ev := ev (noDraw_bind (nd _) fun _ => noDraw_bind (nd _) fun _ => noDraw_bind (noDraw_each fun _ => nd _)
    fun _ => noDraw_bind (nd _) fun _ => trivial)
  obtain ⟨dig, e1, ev⟩ := eval_bind.1 ev
  obtain ⟨α, e2, ev⟩ := eval_bind.1 ev
  obtain ⟨tags, -, ev⟩ := eval_bind.1 ev
  obtain ⟨chk, -, ev⟩ := eval_bind.1 ev
  obtain rfl : (dig, α, tags, chk) = x := ev
  replace e1 := eval_call.1 e1
  replace e2 := eval_call.1 e2
  have t1 : σ.TV (.g (.digest (List.ofFn tab ++ M))) = some dig := (lk.tabs.g _).symm.trans ((tab_g σ _).symm.trans e1)
  have t2 : σ.TV (.g (.mult dig)) = some α := (lk.tabs.g _).symm.trans ((tab_g σ _).symm.trans e2)
  show Both a _ _ (ask (.g (.digest (List.ofFn tab ++ M))) >>= _) _
  refine both_ask_g (x := dig) (by exact t1) (both_ask_g (x := α) (by exact t2) ?_)
  refine Both.modify_left (Both.modifyL_right (Both.pure (.inr ⟨?_, ?_⟩)))
  · show some _ = some _
    congr 2; funext y
    show mix α _ = mix α (fun k => P k (G.x l) y) + mix α _
    refine (congrArg (mix α) (funext fun k => ?_)).trans (mix_add α _ _)
    exact (ownVal_eq hG h.link w hl v k (hr4 k) y).trans (congrArg (· + _) (eP k _ y).symm)
  · have := vote_rel hG (rd.rel h lk) (hr.kept rd.kept) (l := l) (rd.kept.s ▸ held) v (M, dig, chk)
    rw [rd.kept.s, rd.VS] at this
    exact this

/-- **A notarize vote.** -/
theorem notarizeStep (hG : G.Fit) (hs : SessionStep G) (v : Fin G.V) (M : Bytes) : AskStep (.notarize v M) := by
  intro a κ l σ hl h hb
  have e : simAct a κ l (.notarize v M) =
      (ensureSessionV κ >>= fun _ => modifyL (syncL κ) >>= fun _ => getL >>= notarizeRest κ l v M) := rfl
  rw [e]
  exact ready_session hs h hb fun σ' r1 r2 => Both.modify_left (Both.get_left (Both.modifyL_right (Both.getL_right
    (notarize_core hG.1 v M hl (r1.sync hG.1) (r2.sync κ) (synced_syncL κ _)))))
end Freshet.Dealing.LazyViews
