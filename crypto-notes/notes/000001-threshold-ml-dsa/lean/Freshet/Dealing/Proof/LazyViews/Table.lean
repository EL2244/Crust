import Freshet.Dealing.Proof.LazyViews.Steps
/-! # The table

An honest party forms its table from two reads, which both sides make alike. The reduction then gives the table to the
views game for each key of the session; its reads meet values that the tables already hold. -/
noncomputable section
namespace Freshet.Dealing.LazyViews
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {G : Setting} {a : Rho × Mat} {σ : Joint G} {κ : Fin G.U} {l : Party G}

/-! ## The views game takes a table that was formed -/
private theorem step_entry {St : Views.Setting} {i : Fin St.N} (hi : i ∉ St.C) (VS : Views.State St)
    (TV : (z : Views.Point St) → Option z.Ans) (κ' : ℕ) (extra : Bytes)
    (ents : ℕ → Fin St.L → Option (Fin St.L × Vec 6 (ZMod 16))) {tab : Dig} (hT : TV (.g (.table extra ents)) = some tab)
    (h1 : (VS.nonces κ' 0).isSome) (h2 : VS.tabs i κ' = none) (h3 : Views.Rising (ents κ')) :
    lawWith (ro Views.Point.law) (Views.step St a (.entry i κ' extra ents) VS) TV =
      PMF.pure ((true, { VS with tabs := update VS.tabs i (update (VS.tabs i) κ' (some (tab, ents κ'))) }), TV) := by
  have c : i ∉ St.C ∧ (VS.nonces κ' 0).isSome ∧ VS.tabs i κ' = none ∧ Views.Rising (ents κ') := ⟨hi, h1, h2, h3⟩
  simp only [Views.step, if_pos c]
  unfold Views.hashG
  erw [lawWith_call_seq, ro_some _ hT]
  rw [PMF.pure_bind]
  rfl
private theorem hV_entry (hl : l ∉ G.C) (VS : Views.State G.views) (TV : TabV G) (κ' : ℕ) (extra : Bytes)
    (ents : ℕ → Fin G.L → Option (Fin G.L × Vec 6 (ZMod 16))) {tab : Dig} (hT : TV (.g (.table extra ents)) = some tab)
    (h1 : (VS.nonces κ' 0).isSome) (h2 : VS.tabs l κ' = none) (h3 : Views.Rising (St := G.views) (ents κ'))
    (h4 : G.Within κ' ents) :
    hV a (.entry l κ' extra ents) (VS, TV) =
      PMF.pure (true, { VS with tabs := update VS.tabs l (update (VS.tabs l) κ' (some (tab, ents κ'))) }, TV) := by
  rw [hV_eq]
  simp only [bareStep, if_pos h4]
  erw [step_entry (St := G.views) (i := l) hl VS TV κ' extra ents hT h1 h2 h3]
  exact PMF.pure_map _ _
/-- The entries of a list of keys, with distinct numbers. -/
private theorem runR_entries (hl : l ∉ G.C) (R : Sim G) (TV : TabV G) (idx : Fin G.K → ℕ) (inj : Injective idx) (extra : Bytes)
    (ents : ℕ → Fin G.L → Option (Fin G.L × Vec 6 (ZMod 16))) {tab : Dig} (hT : TV (.g (.table extra ents)) = some tab)
    (hw : ∀ k, G.Within (idx k) ents) :
    ∀ (ks : List (Fin G.K)), ks.Nodup → ∀ VS : Views.State G.views,
      (∀ k ∈ ks, (VS.nonces (idx k) 0).isSome ∧ VS.tabs l (idx k) = none ∧ Views.Rising (St := G.views) (ents (idx k))) →
      ∃ tabs, runR a (ks.forM fun k => do let _ ← liftV (.entry l (idx k) extra ents); pure ()) R (VS, TV) =
          PMF.pure (((), R), { VS with tabs := tabs }, TV) ∧
        (∀ k ∈ ks, tabs l (idx k) = some (tab, ents (idx k))) ∧
        ∀ (l' : Party G) κ', (l' ≠ l ∨ ∀ k ∈ ks, κ' ≠ idx k) → tabs l' κ' = VS.tabs l' κ' := by
  intro ks
  induction ks with
  | nil => intro _ VS _; exact ⟨VS.tabs, rfl, fun k e => absurd e List.not_mem_nil, fun _ _ _ => rfl⟩
  | cons k ks ih =>
    intro nd VS h
    obtain ⟨hk, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨h1, h2, h3⟩ := h k List.mem_cons_self
    have ne : ∀ k' ∈ ks, idx k' ≠ idx k := fun k' e e' => hk (inj e' ▸ e)
    obtain ⟨tabs, e1, e2, e3⟩ := ih nd
      { VS with tabs := update VS.tabs l (update (VS.tabs l) (idx k) (some (tab, ents (idx k)))) } fun k' e => by
        obtain ⟨g1, g2, g3⟩ := h k' (List.mem_cons_of_mem _ e)
        refine ⟨g1, ?_, g3⟩
        show update VS.tabs l _ l (idx k') = none
        erw [update_self, update_of_ne (ne k' e)]; exact g2
    refine ⟨tabs, ?_, fun k' e => ?_, fun l' κ' e => ?_⟩
    · show runR a ((liftV (.entry l (idx k) extra ents) >>= fun _ => pure ()) >>= fun _ => ks.forM _) R (VS, TV) = _
      rw [runR_bind, runR_bind, runR_liftV]
      erw [hV_entry hl VS TV (idx k) extra ents hT h1 h2 h3 (hw k), PMF.pure_map, PMF.pure_bind, PMF.pure_bind]
      exact e1
    · rcases List.mem_cons.1 e with rfl | e
      · rw [e3 l _ (.inr fun k'' e'' => (ne k'' e'').symm)]
        show update VS.tabs l _ l (idx k') = _
        erw [update_self, update_self]
        rfl
      · exact e2 k' e
    · rw [e3 l' κ' (e.imp id fun e k' e' => e k' (List.mem_cons_of_mem _ e'))]
      show update VS.tabs l _ l' κ' = _
      rcases e with e | e
      · erw [update_of_ne e]
      · by_cases e' : l' = l
        · subst e'; erw [update_self, update_of_ne (e k List.mem_cons_self)]
        · erw [update_of_ne e']

/-! ## The step -/
section Step
variable {entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))} {ex : Bytes} {π : Plan G}
/-- What a party tests before it forms its table. -/
private def MayTable (s : State G) (κ : Fin G.U) (l : Party G) (π : Plan G)
    (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) : Prop :=
  s.HoldsPlan κ l π ∧ (∀ k, (s.proc κ l).keys k ≠ none) ∧ (s.proc κ l).table = none ∧ π.Entries entries
private theorem act_table_pos {s : State G} (h : MayTable s κ l π entries) : act s κ l a (.table entries ex) =
    (read (.tab κ π fun k => ((s.proc κ l).keys k).getD 0) >>= fun pd =>
      read (.g (.table (List.ofFn pd ++ ex) (G.ents κ entries))) >>= fun tab =>
        pure (some (), s.put κ l { s.proc κ l with table := some (tab, entries) })) := by
  simp only [act, h.1.1]
  exact if_pos h
private theorem act_table_neg {s : State G} (h : ∀ π, ¬ MayTable s κ l π entries) : act s κ l a (.table entries ex) = pure (none, s) := by
  rcases e : (s.proc κ l).plan with _ | π
  · simp only [act, e]
  · simp only [act, e]
    exact if_neg (h π)
private theorem Same.mayTable {s s' : State G} (h : Same s s') : MayTable s κ l π entries ↔ MayTable s' κ l π entries := by
  unfold MayTable
  rw [h.holdsPlan, (h.proc κ l).keys, (h.proc κ l).table]
private theorem both_run_read (hG : G.Valid) {m : Marks G} (h : Link κ m σ) (hex : ∀ z, ¬ m.ex z) (z : Point G)
    (hz : isCoins z = false) :
    Both a σ (lRun (read z)) (runO (read z)) fun x y σ' => x = y ∧ Link κ m σ' ∧ Reads σ σ' ∧ σ'.tab z = some x :=
  (both_run hG h hex (read z) ⟨by simp [hz], fun _ => trivial⟩).mono fun _ _ _ r =>
    ⟨r.1, r.2.1, r.2.2.1, eval_call.1 (r.2.2.2 fun _ => trivial)⟩
/-- After the party's step and before the views game gets the table: a refusal, or a table formed from the state `σ₃`. -/
private def Formed (κ : Fin G.U) (l : Party G) (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16)))
    (ex : Bytes) (had : Bool) (σ' : Joint G) : Prop :=
  (Rel κ σ' ∧ (σ'.R.l.s.proc κ l).table.isSome = had) ∨ (had = false ∧ ∃ σ₃ π, ∃ pd tab : Dig, Rel κ σ₃ ∧
    σ₃.R.tabled κ = true ∧ MayTable σ₃.L.s κ l π entries ∧
    σ₃.R.l.own (.tab κ π fun k => ((σ₃.R.l.s.proc κ l).keys k).getD 0) = some pd ∧
    σ₃.TV (.g (.table (List.ofFn pd ++ ex) (G.ents κ entries))) = some tab ∧
    σ' = σ₃.setS (σ₃.L.s.put κ l { σ₃.L.s.proc κ l with table := some (tab, entries) })
      (σ₃.R.l.s.put κ l { σ₃.R.l.s.proc κ l with table := some (tab, entries) }) σ₃.VS)
private theorem both_table (hG : G.Valid) (hl : l ∉ G.C) (r : Rel κ σ) (rd : NoncesReady κ σ) :
    Both a σ (lAct κ a l (.table entries ex)) (runAct a κ l (.table entries ex)) fun x y σ' =>
      x = y ∧ Formed κ l entries ex (σ.R.l.s.proc κ l).table.isSome σ' := by
  refine both_act ?_
  have r₁ := r.sync hG
  have rd₁ := rd.sync κ
  have had : ((σ.sync κ).R.l.s.proc κ l).table = (σ.R.l.s.proc κ l).table := ((same_syncL κ σ.R.l).proc κ l).table.symm
  rw [← had]
  generalize σ.sync κ = σ₁ at r₁ rd₁
  have sm := r₁.link.same
  by_cases h : ∃ π, MayTable σ₁.L.s κ l π entries
  · obtain ⟨π, h⟩ := h
    have h' := sm.mayTable.1 h
    have ek : (fun k => ((σ₁.L.s.proc κ l).keys k).getD 0) = fun k => ((σ₁.R.l.s.proc κ l).keys k).getD 0 := by
      rw [(sm.proc κ l).keys]
    rw [act_table_pos h, act_table_pos h', lRun_bind, runO_bind, ek]
    refine (both_run_read hG r₁.link (fun _ e => e) _ rfl).bind ?_
    rintro pd _ σ₂ ⟨rfl, l₂, d₂, t₂⟩
    rw [lRun_bind, runO_bind]
    refine (both_run_read hG l₂ (fun _ e => e) _ rfl).bind ?_
    rintro tab _ σ₃ ⟨rfl, l₃, d₃, t₃⟩
    have d := d₂.trans d₃
    have eL : σ₃.L.s = σ₁.L.s := d.kept.s
    have eR : σ₃.R.l.s = σ₁.R.l.s := by have := congrArg (fun R : Sim G => R.l.s) d.R; exact this
    have t₂' := d₃.tab _ _ t₂
    refine Both.pure ⟨rfl, .inr ⟨by simp [h'.2.2.1], σ₃, π, pd, tab, d.rel r₁ l₃, ?_, eL ▸ h, ?_, ?_, ?_⟩⟩
    · exact d.kept.tabled κ (rd₁ (by rw [(heldPlan_iff hG).2 ⟨l, hl, h.1⟩]; rfl))
    · rw [eR]
      exact (l₃.tabs.rest (.tab κ π _) trivial).symm.trans ((if_neg not_false).symm.trans t₂')
    · rw [← l₃.tabs.g]
      exact (if_neg not_false).symm.trans t₃
    · rw [eL, eR]
  · push Not at h
    rw [act_table_neg h, act_table_neg fun π e => h π (sm.mayTable.2 e)]
    exact Both.pure ⟨rfl, .inl ⟨r₁, rfl⟩⟩
private theorem runR_afterTable_some {R : Sim G} (w : World G) {tab pd : Dig} (ht : (R.l.s.proc κ l).table = some (tab, entries))
    (hp : (R.l.s.proc κ l).plan = some π) (ho : R.l.own (.tab κ π fun k => ((R.l.s.proc κ l).keys k).getD 0) = some pd) :
    runR a (afterTable κ l ex) R w = runR a ((List.finRange G.K).forM fun k => do
      let _ ← liftV (.entry l (G.offset κ + k) (List.ofFn pd ++ ex) (G.ents κ entries)); pure ()) R w := by
  unfold afterTable
  rw [runR_getL_bind]
  simp only [ht, hp]
  rw [runR_bind]
  have rd : runR a (ask (.tab κ π fun k => ((R.l.s.proc κ l).keys k).getD 0)) R w = PMF.pure ((pd, R), w) := by
    show lawWith (hV a) (ownRead (.tab κ π fun k => ((R.l.s.proc κ l).keys k).getD 0) R) w = _
    simp only [ownRead, ho]; rfl
  rw [rd, PMF.pure_bind]
private theorem runR_afterTable_none {R : Sim G} (w : World G) (ht : (R.l.s.proc κ l).table = none) :
    runR a (afterTable κ l ex) R w = PMF.pure (((), R), w) := by
  unfold afterTable
  rw [runR_getL_bind]
  simp only [ht]
  rfl
/-- The views game gets the table that was formed. -/
private theorem both_afterTable (hG : G.Valid) (hl : l ∉ G.C) (f : Formed κ l entries ex false σ) :
    Both a σ (pure ()) (afterTable κ l ex) fun (_ : Unit) _ σ' => Rel κ σ' := by
  unfold Both
  rcases f with ⟨r, e⟩ | ⟨-, σ₃, π, pd, tab, r, tb, h, o, t, rfl⟩
  · have e' : (σ.R.l.s.proc κ l).table = none := by simpa using e
    rw [runR_afterTable_none _ e']
    exact Cpl.pure r
  have sm := r.link.same
  have h' := sm.mayTable.1 h
  obtain ⟨tabs, e1, e2, e3⟩ := runR_entries (a := a) hl
    (σ₃.setS (σ₃.L.s.put κ l { σ₃.L.s.proc κ l with table := some (tab, entries) })
      (σ₃.R.l.s.put κ l { σ₃.R.l.s.proc κ l with table := some (tab, entries) }) σ₃.VS).R σ₃.TV
    (fun k => G.offset κ + k) (fun k k' e => key_index_inj e) (List.ofFn pd ++ ex) (G.ents κ entries) t (within_ents κ entries)
    (List.finRange G.K) (List.nodup_finRange _) σ₃.VS fun k _ => by
      refine ⟨?_, ?_, rising_ents h.2.2.2 κ k⟩
      · obtain ⟨_, nn, -, e, -⟩ := r.link.nd (slotView k ⟨0, hG.2.2.2.2.2.2.2.1⟩) tb
        rw [keyOf_slotView, slotView_mod] at e
        exact Option.isSome_iff_exists.2 ⟨nn, e⟩
      · rw [r.link.votes.tabs l k hl, h.2.2.1]; rfl
  have p1 : ((σ₃.R.l.s.put κ l { σ₃.R.l.s.proc κ l with table := some (tab, entries) }).proc κ l) =
    { σ₃.R.l.s.proc κ l with table := some (tab, entries) } := put_self _ _ _ _
  have key : Rel κ (σ₃.setS (σ₃.L.s.put κ l { σ₃.L.s.proc κ l with table := some (tab, entries) })
      (σ₃.R.l.s.put κ l { σ₃.R.l.s.proc κ l with table := some (tab, entries) }) { σ₃.VS with tabs := tabs }) := by
    have sp := sm.proc κ l
    have I := r.link.inv
    have cL : ∀ {β : Type} (f : Process G → β), f { σ₃.L.s.proc κ l with table := some (tab, entries) } = f (σ₃.L.s.proc κ l) →
        ∀ κ' l', f ((σ₃.L.s.put κ l { σ₃.L.s.proc κ l with table := some (tab, entries) }).proc κ' l') =
          f (σ₃.L.s.proc κ' l') := fun f e => put_cases f _ κ l _ e
    have cR : ∀ {β : Type} (f : Process G → β), f { σ₃.R.l.s.proc κ l with table := some (tab, entries) } =
        f (σ₃.R.l.s.proc κ l) → ∀ κ' l', f ((σ₃.R.l.s.put κ l { σ₃.R.l.s.proc κ l with table := some (tab, entries) }).proc κ' l') =
          f (σ₃.R.l.s.proc κ' l') := fun f e => put_cases f _ κ l _ e
    have sp' : SameP { σ₃.L.s.proc κ l with table := some (tab, entries) }
        { σ₃.R.l.s.proc κ l with table := some (tab, entries) } :=
      ⟨sp.deal, sp.plan, sp.keys, rfl, sp.v1, sp.v3, sp.gotC, sp.gotH, sp.inbox, sp.rows⟩
    refine r.setS (r.link.setS hG (sm.put sp' κ l) (fun τ e => by (constructor <;> intros <;> first | rfl | assumption | exact update_of_ne e _ _ | exact update_of_ne (key_index_ne e) _ _ | skip); exact e3 _ _ (.inr fun _ _ => key_index_ne e))
      (I.put (fun _ e => e) (fun _ e => e) (I.gotH l) (I.dealOk l) (I.planOk l) (fun tab' ent e => ?_) (I.v3Keys l))
      (fun l' d e => (cL Process.deal rfl κ l').trans e) (fun l' d e => (cL Process.plan rfl κ l').trans e) rfl rfl
      ⟨?_, ?_, ?_, ?_, fun _ _ _ => tb⟩ (fun e => ?_) fun e => ?_)
    · obtain ⟨-, rfl⟩ : tab = tab' ∧ entries = ent := by simpa using e
      exact ⟨π, h.1, h.2.2.2⟩
    · exact fun l' v hl' => (r.link.votes.v1 l' v hl').trans (congrArg (fun u => (u v).map (named1 κ)) (cL Process.v1 rfl κ l')).symm
    · exact fun l' v hl' => (r.link.votes.v3 l' v hl').trans (congrArg (fun u => (u v).map (Names.named κ)) (cL Process.v3 rfl κ l')).symm
    · intro l' k hl'
      show tabs l' _ = ((σ₃.L.s.put κ l _).proc κ l').table.map _
      by_cases c : l' = l
      · subst c
        rw [put_self]
        exact e2 k (List.mem_finRange k)
      · rw [put_proc, if_neg fun e => c e.2, e3 l' _ (.inl c)]
        exact r.link.votes.tabs l' k hl'
    · intro l' k t' hl' e
      exact r.link.votes.keys l' k t' hl' ((congrFun (cL Process.keys rfl κ l') k).symm.trans e)
    · obtain ⟨d, φ, ρ, w⟩ := r.link.sd e
      exact ⟨d, φ, ρ, w.setS rfl (cL Process.deal rfl κ) (fun l' b _ => congrFun (cL Process.got rfl κ l') b)
        (fun l' => ⟨cL Process.inbox rfl κ l', cR Process.inbox rfl κ l'⟩)
        fun l' => ⟨cL Process.rows rfl κ l', cR Process.rows rfl κ l'⟩⟩
    · exact (r.link.sf e).setS rfl (cL Process.inbox rfl κ) (cL Process.rows rfl κ)
  rw [runR_afterTable_some (tab := tab) (pd := pd) (π := π) (entries := entries) _ (congrArg Process.table p1)
    ((congrArg Process.plan p1).trans h'.1.1) (by
      show σ₃.R.l.own (.tab κ π fun k => (((σ₃.R.l.s.put κ l _).proc κ l).keys k).getD 0) = some pd
      rw [p1]; exact o)]
  erw [e1]
  exact Cpl.pure key
/-- **The table.** -/
theorem tableStep (hG : G.Fit) (hs : SessionStep G) (hn : NoncesStep G)
    (entries : Fin G.V → Option (Fin G.V × Vec 6 (ZMod 16))) (ex : Bytes) : AskStep (.table entries ex) := by
  intro a κ l σ hl r hb
  refine ready_nonces hs hn r hb fun σ' r' _ rd => Both.getL_right ?_
  rw [← bind_pure (lAct κ a l (.table entries ex))]
  refine (both_table hG.1 hl r' rd).bind ?_
  rintro x _ σ'' ⟨rfl, f⟩
  rcases had : (σ'.R.l.s.proc κ l).table.isSome with _ | _
  · rw [had] at f
    have := (both_afterTable (a := a) hG.1 hl f).bind (f := fun _ => (pure x : LM G _)) (g := fun _ => (pure x : SM G _))
      (S := Good κ) fun _ _ _ e => Both.pure (.inr ⟨rfl, e⟩)
    exact this
  · rw [had] at f
    rcases f with ⟨e, -⟩ | ⟨e, -⟩
    · exact Both.pure (.inr ⟨rfl, e⟩)
    · simp at e
end Step
end Freshet.Dealing.LazyViews
