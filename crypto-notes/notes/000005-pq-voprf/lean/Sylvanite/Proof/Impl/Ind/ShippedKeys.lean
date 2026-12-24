import Sylvanite.Proof.Impl.Ind.ShippedRel
/-! The calls on keys, Cancel, and the maker of the list. -/
open Aeneas Aeneas.Std sylvanite_bridge Function
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Impl Impl.Hold Tok Tok.Engine Impl.Tok Impl.Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
open scoped Classical
variable {T K St Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk E} {g : Config} {sh : sylvanite_core.scheme.Shape}
  {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {H : ∀ q, R q} {M : Model Q R}
  {short : Bytes → Comp Q R (Option Bytes)} {ρ : Serves I g sh S short H}
  {c c' : S.Clients} {p : Client K St} {d : Ideal g} {out v num} {k : Link} {h h' : holder.Holder K St} {x x' : Seat}

/-- Only the key changes. -/
theorem keyed (a : Here p d out) (q : p.obj v = some (some h)) (q' : d.link v = some (some k))
    (t : Paired ρ c p.job d.period v h k num x) {call e y u n j} (nt : p.note v h.key_ref call y = p.job)
    (act : ∀ a b, d.act v k e a b call = d)
    (o : Mirrors ρ c' k.ref (if x.loaded then num else c.keys.length) h' x') (ph : x'.phase = x.phase) (sp : x'.spent = x.spent)
    (er : h'.era = h.era ∧ h'.spent = h.spent)
    (hk : c.keys <+: c'.keys) (hs : c'.sessions = c.sessions) (hv : c.valid <+: c'.valid) (hn : n = c'.keys.length)
    (hj : j = c.sessions.length) :
    Afterwards ρ c p d out v h k num x call e (some (0, y, h', p.record))
      ((((0, some (shown y)), u, x', j), n, out (jobOf call)), c') := by
  obtain ⟨z, hz⟩ := hk
  refine ⟨0, y, h', _, k, rfl, rfl, ?_⟩
  simp only [nt, act, update_eq_self]
  refine ⟨{ a with names := fun w => ?_, home := fun e w r t f => ?_ }, by rw [← q', update_eq_self], trivial, trivial,
    ⟨o, ph ▸ t.jobs, er.1 ▸ er.2 ▸ t.era, sp ▸ t.due⟩, fun _ _ _ _ _ => trivial, hn, hs ▸ hj,
    ⟨fun i y e => ?_, fun r m => (hv.map _).subset m, by rw [hs], fun _ _ _ e => hs ▸ e, 0,
      fun _ _ e => .inl (by simpa only [Sent, ph] using e)⟩⟩
  · simp only [update_apply]; split
    · subst w; rw [q']; rfl
    · exact a.names w
  · simp only [update_apply]; split
    exacts [⟨_, rfl⟩, a.home _ _ _ _ f]
  · rw [← hz, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

theorem grown (o : Mirrors ρ c k.ref num h x) (hk : c.keys <+: c'.keys) (hs : c'.sessions = c.sessions)
    (hv : c.valid <+: c'.valid) : Mirrors ρ c' k.ref (if x.loaded then num else c.keys.length) h x := by
  obtain ⟨z, hz⟩ := hk
  exact (o.renum _).move (fun r m => (hv.map _).subset m)
    (fun i y e => by rw [← hz, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]) fun _ _ _ _ e => hs ▸ e

theorem added (o : Mirrors ρ c k.ref num h x) (n : h.key.isSome = false) {κ ck} (w : WF { h with key := some κ })
    (hk : c'.keys = c.keys ++ [some ck]) (rk : ρ.ck κ ck) (hs : c'.sessions = c.sessions) (hv : c.valid <+: c'.valid) :
    Mirrors ρ c' k.ref (if x.loaded then num else c.keys.length) { h with key := some κ } { x with loaded := true } := by
  have o' := grown o (c' := c') (by simp [hk]) hs hv
  refine { o' with wf := w, loaded := rfl, key := ?_, sent := fun f j r t e => ?_ }
  · rintro _ ⟨⟩; exact ⟨ck, by simp [o.loaded, n, hk], rk⟩
  · obtain ⟨_, _, _, _, -, z, -⟩ := o.sent f j r t e; simp [z] at n

theorem run_ends (O : Ops I Bridge.once) {y : Call} {e : Host} {rc : V} (w : WF h) (i : h.wait = .Nothing)
    (r : ∀ G, Returns I Bridge.once h G y) {z h'}
    (b : ∀ G rec s h₁ G', Begins I Bridge.once h G rec y s h₁ G' → s = .End z ∧ h₁ = h') :
    WF h' ∧ (run (Q := Q) (R := R) I h rc y e).eval H = PMF.pure (some (0, z, h', rc)) := by
  have one : ∀ G, WF h' ∧ ∃ G', val (begin I Bridge.once h (if e.read then some rc else none) y G) = some (.End z, h', G') :=
    fun G => by
      obtain ⟨s, h₁, G', rec, a, w', -, bg⟩ := begin_ok O (e := e) (rc := rc) w i (r G)
      obtain ⟨rfl, rfl⟩ := b _ _ _ _ _ bg
      exact ⟨w', G', a⟩
  exact ⟨(one none).1, (run_const fun G => (one G).2).trans (by simp only [finish])⟩

theorem steps_load (O : Ops I Bridge.once) (hM : M.Fixed H) (s e) : Matches ρ M (.Load s) e := by
  intro c p d out v h k num x u a q q' t _ _
  have l := t.obj
  obtain ⟨y, ey, rel⟩ := ρ.stored s.deref h.key_ref.deref
  rw [← l.same.1] at ey
  have go := fun z h' => run_ends (Q := Q) (R := R) (H := H) O (y := .Load s) (e := e) (rc := p.record) l.wf l.calm
    (fun _ => ⟨_, ey⟩) (z := z) (h' := h')
  have no := fun y u => keyed (call := .Load s) (e := e) (y := y) (u := u) a q q' t (by cases y <;> rfl) (fun _ _ => rfl)
    (l.renum _) rfl rfl ⟨rfl, rfl⟩ List.prefix_rfl rfl List.prefix_rfl rfl rfl
  simp only [given, Shipped.serve, ← l.same.2.2.2.2.2, l.loaded, Ideal.see]
  cases tr : h.trusted
  · rw [(go (.Fail .Unknown) h fun G rec s h₁ G' bg => by
      cases rec <;> simp only [Begins, tr, if_true] at bg <;> exact ⟨bg.1, bg.2.1⟩).2]
    simp only [Bool.not_false, if_true, pure_def, wrap_pure, serve_pure, run_pure]
    exact Lift.pure ⟨no _ _, rfl⟩
  cases ld : h.key.isSome
  swap
  · rw [(go .Done h fun G rec s h₁ G' bg => by
      cases rec <;> simp only [Begins, tr, ld, if_true, reduceCtorEq, if_false] at bg <;> exact ⟨bg.1, bg.2.1⟩).2]
    simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, pure_def, wrap_pure, serve_pure, run_pure]
    exact Lift.pure ⟨no _ _, rfl⟩
  have vl : k.ref ∈ c.valid.map Prod.fst := l.gate (l.same.2.2.2.2.2 ▸ tr)
  simp only [Holder.simKey, Bool.not_true, Bool.false_eq_true, if_false, wrap_bind, wrap_map, wrap_call, turn, serve_bind,
    serve_map, serve_call, run_bind, run_map, Scheme.clients, if_neg (not_not.2 vl), hM.hon, eval_bind, pure_def, eval_pure,
    bind_pure_map, PMF.map_comp, PMF.bind_map]
  refine Lift.of_forall fun _ e₁ o' ho' => ?_
  obtain ⟨o, ho, ho'⟩ := (PMF.mem_support_bind_iff ..).1 ho'
  have rel := rel o (by simpa only [bv_deref, ← l.named] using ho)
  obtain ⟨lk, o⟩ := o
  cases y <;> cases rel
  · rename_i κ ck rk
    obtain ⟨w', er⟩ := go .Done { h with key := some κ } fun G rec s h₁ G' bg => by
      cases rec <;> simp only [Begins, tr, ld, reduceCtorEq, if_false, Bool.false_eq_true] at bg <;>
        obtain ⟨y, ey', bg⟩ := bg <;> cases Result.ok_injective (ey.symm.trans ey') <;>
        exact ⟨bg.1, by rw [bg.2.1, tr]⟩
    rw [er] at e₁
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 e₁
    simp only [comp_apply, Option.map_some, ρ.loaded _ _ _ _ ho, if_true, wrap_map, wrap_alone, serve_map,
      serve_alone, run_map, hM.hon, eval_pure, PMF.pure_map, PMF.mem_support_pure_iff] at ho'
    subst ho'
    refine ⟨keyed (y := .Done) a q q' t rfl (fun _ _ => rfl) (added l ld w' ?_ rk ?_ ?_) rfl rfl ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ rfl, rfl⟩ <;> simp
  · obtain ⟨-, er⟩ := go (.Fail .Key) h fun G rec s h₁ G' bg => by
      cases rec <;> simp only [Begins, tr, ld, reduceCtorEq, if_false, Bool.false_eq_true] at bg <;>
        obtain ⟨y, ey', bg⟩ := bg <;> cases Result.ok_injective (ey.symm.trans ey') <;> exact ⟨bg.1, bg.2.1⟩
    rw [er] at e₁
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 e₁
    simp only [comp_apply, Option.map_none, reduceCtorEq, if_false, Bool.false_eq_true, wrap_pure,
      serve_pure, run_pure, PMF.mem_support_pure_iff] at ho'
    subst ho'
    refine ⟨keyed (y := .Fail .Key) a q q' t rfl (fun _ _ => rfl) (grown l ?_ ?_ ?_) rfl rfl ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ rfl, rfl⟩ <;> simp

theorem steps_validate (O : Ops I Bridge.once) (hM : M.Fixed H) (pk e) : Matches ρ M (.Validate pk) e := by
  intro c p d out v h k num x u a q q' t _ _
  have l := t.obj
  obtain ⟨y, ey, rel⟩ := ρ.validate pk.deref h.key_ref.deref
  have sr := fun k (q : y = .Ok k) => ρ.shortens pk.deref h.key_ref.deref k (q ▸ ey)
  rw [← l.same.1] at ey sr
  have go := fun z h' => run_ends (Q := Q) (R := R) (H := H) O (y := .Validate pk) (e := e) (rc := p.record) l.wf l.calm
    (fun _ => ⟨_, ey, fun k q => (sr k q).imp fun _ x => x.1⟩) (z := z) (h' := h')
  simp only [given, Shipped.serve, ← l.same.2.2.2.2.2, l.loaded, Ideal.see]
  cases ld : h.key.isSome
  swap
  · rw [(go .Done h fun G rec s h₁ G' bg => by
      cases rec <;> simp only [Begins, ld, if_true] at bg <;> exact ⟨bg.1, bg.2.1⟩).2]
    simp only [if_true, pure_def, wrap_pure, serve_pure, run_pure]
    exact Lift.pure ⟨keyed (y := .Done) a q q' t rfl (fun _ _ => rfl)
      (l.renum _) rfl rfl ⟨rfl, rfl⟩ List.prefix_rfl rfl List.prefix_rfl rfl rfl, rfl⟩
  simp only [Holder.simKey, Bool.false_eq_true, if_false, wrap_bind, wrap_map, wrap_call, turn, serve_bind, serve_map, serve_call,
    run_bind, run_map, Scheme.clients, hM.hon, eval_bind, pure_def, eval_pure, bind_pure_map, PMF.map_comp, PMF.bind_map]
  refine Lift.of_forall fun _ e₁ o' ho' => ?_
  obtain ⟨o, ho, ho'⟩ := (PMF.mem_support_bind_iff ..).1 ho'
  have rel := rel o (by simpa only [bv_deref, ← l.named] using ho)
  obtain ⟨lk, o⟩ := o
  cases y <;> cases rel
  · rename_i κ ck rk
    have cr := ρ.validated _ _ _ _ ho
    obtain ⟨z, ez, sz⟩ := sr κ rfl
    rw [bv_deref] at sz
    obtain ⟨w', er⟩ := go (if h.trusted then .Key z else .Done) { h with key := some κ } fun G rec s h₁ G' bg => by
      cases rec <;> simp only [Begins, ld, if_false, Bool.false_eq_true] at bg <;>
        obtain ⟨y, ey', bg⟩ := bg <;> cases Result.ok_injective (ey.symm.trans ey') <;> dsimp only at bg <;> split at bg
      all_goals first
        | (rw [if_neg ‹_›]; exact ⟨bg.1, bg.2.1⟩)
        | (rw [if_pos ‹_›]; obtain ⟨z', ez', bg⟩ := bg; cases Result.ok_injective (ez.symm.trans ez'); exact ⟨bg.1, bg.2.1⟩)
    rw [er] at e₁
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 e₁
    by_cases tr : h.trusted = true
    all_goals
      simp only [tr, comp_apply, Option.map_some, cr, if_true, wrap_map, wrap_alone, serve_map, serve_alone, run_map, hM.hon,
        eval_map, eval_pure, b, sz, PMF.pure_map, PMF.mem_support_pure_iff, Bool.false_eq_true, if_false] at ho'
      subst ho'
    · rw [if_pos tr, Option.toList_map]
      refine ⟨keyed (y := .Key z) a q q' t rfl (fun _ _ => rfl) (added l ld w' ?_ rk ?_ ?_) rfl rfl ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ rfl, rfl⟩ <;> simp
    · rw [if_neg tr]
      refine ⟨keyed (y := .Done) a q q' t rfl (fun _ _ => rfl) (added l ld w' ?_ rk ?_ ?_) rfl rfl ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ rfl, rfl⟩ <;> simp
  · obtain ⟨-, er⟩ := go (.Fail .Key) h fun G rec s h₁ G' bg => by
      cases rec <;> simp only [Begins, ld, if_false, Bool.false_eq_true] at bg <;>
        obtain ⟨y, ey', bg⟩ := bg <;> cases Result.ok_injective (ey.symm.trans ey') <;> exact ⟨bg.1, bg.2.1⟩
    rw [er] at e₁
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 e₁
    simp only [comp_apply, Option.map_none, reduceCtorEq, if_false, Bool.false_eq_true, wrap_pure,
      serve_pure, run_pure, PMF.mem_support_pure_iff] at ho'
    subst ho'
    refine ⟨keyed (y := .Fail .Key) a q q' t rfl (fun _ _ => rfl) (grown l ?_ ?_ ?_) rfl rfl ⟨rfl, rfl⟩ ?_ ?_ ?_ ?_ rfl, rfl⟩ <;> simp

theorem steps_cancel (O : Ops I Bridge.once) (f e) : Matches ρ M (.Cancel f) e := by
  intro c p d out v h k num x u a q q' t _ _
  have l := t.obj
  simp only [given, Shipped.serve]
  cases z : (x.phase f.val).isSent
  · rw [(run_ends (Q := Q) (R := R) (H := H) O (y := .Cancel f) (e := e) (rc := p.record) l.wf l.calm (fun _ => trivial)
      (z := .Fail .Unknown) (h' := h) fun G rec s h₁ G' bg => by
        cases rec <;> simp only [Begins, l.idle f z, if_true] at bg <;> exact ⟨bg.1, bg.2.1⟩).2]
    simp only [Bool.not_false, if_true, pure_def, wrap_pure, serve_pure, run_pure]
    refine Lift.pure ⟨keyed (y := .Fail .Unknown) a q q' t rfl (fun _ _ => ?_)
      (l.renum _) rfl rfl ⟨rfl, rfl⟩ List.prefix_rfl rfl List.prefix_rfl rfl rfl, rfl⟩
    have : (d.job f.val).close v = d.job f.val := by
      rw [a.job]
      cases j : p.job f.val <;> simp only [Stage.forget, Stage.close]
      rw [if_neg]; rintro rfl
      obtain ⟨_, j⟩ := (t.jobs _ _ _).1 j; rw [j] at z; cases z
    simp only [Ideal.act, this, ← q', update_eq_self]
  have jn : job h f ≠ none := by rw [l.isSent] at z; exact Option.isSome_iff_ne_none.1 z
  simp only [run, eval_map, eval_coin, Bool.not_true, Bool.false_eq_true, if_false, pure_def, wrap_pure, serve_pure, run_pure]
  refine Lift.of_forall fun _ e₁ _ e₂ => ?_
  obtain ⟨cs, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 e₁
  obtain rfl := (PMF.mem_support_pure_iff ..).1 e₂
  obtain ⟨s, h', G', rec, eb, w', -, bg⟩ := begin_ok O (y := .Cancel f) (e := e) (rc := p.record)
    (G := if e.coins then some cs else none) l.wf l.calm trivial
  obtain ⟨rfl, ⟨e₁, jb, op⟩, -⟩ : s = .End .Done ∧ Puts h f none h' ∧ G' = if e.coins then some cs else none := by
    cases rec <;> simpa only [Begins, jn, if_false] using bg
  obtain ⟨j, r, tg, ph⟩ : ∃ j r t, x.phase f.val = .sent j r t := by
    revert z; cases x.phase f.val <;> simp [Phase.isSent]
  have pj : p.job f.val = .sent v r tg := (t.jobs _ _ _).2 ⟨j, ph⟩
  have ne : ∀ d' : U64, d'.val = f.val ↔ d' = f := fun d' => ⟨UScalar.eq_of_val_eq, fun e => e ▸ rfl⟩
  have back : ∀ {α} {m : ℕ → α} {o y w}, update m f.val o w = y → y ≠ o → w ≠ f.val ∧ m w = y := fun {_ m o y w} e n => by
    rw [update_apply] at e; split at e
    exacts [(n e.symm).elim, ⟨‹_›, e⟩]
  obtain ⟨fi, sn⟩ := sent_set l.fin f.val .over
  have l' := l.renum c.keys.length
  refine ⟨⟨0, .Done, h', p.record, k, by simp only [eb, Option.bind_some, finish], rfl, ?_⟩, rfl⟩
  simp only [Ideal.act, Client.note, jobOf, update_eq_self, a.job, pj, Stage.forget, Stage.close, if_true]
  refine ⟨{ a with
      job := fun w => ?_, names := fun w => ?_, home := fun e w r t m => ?_, out := fun w r t y m => a.out w r t y (back m nofun).2 },
    trivial, trivial, trivial, ⟨{ l' with
      wf := w', same := by rw [e₁]; exact l.same, calm := by rw [e₁]; exact l.calm, named := by rw [e₁]; exact l.named
      loaded := by rw [e₁]; exact l.loaded, key := by rw [e₁]; exact l'.key, sent := fun d' j r t m => ?_, idle := fun d' m => ?_
      fin := fi, opened := ?_, spent := by rw [e₁]; exact l.spent }, fun w r t' => ?_, by rw [e₁]; exact t.era, t.due⟩,
    fun w v' r t' n => ⟨fun m => (back m nofun).2, fun m => ?_⟩, trivial, trivial,
    ⟨fun _ _ e => e, fun _ e => e, le_rfl, fun _ _ _ e => e, 0, fun _ _ ⟨_, _, m⟩ => .inl ⟨_, _, (back m nofun).2⟩⟩⟩
  · simp only [update_apply]; split
    exacts [rfl, a.job w]
  · simp only [update_apply]; split
    exacts [rfl, a.names w]
  · simp only [update_apply]; split
    exacts [⟨_, rfl⟩, a.home _ _ _ _ (back m nofun).2]
  · obtain ⟨n, m⟩ := back m nofun
    obtain ⟨y, κ, ac, σ, a₁, a₂, a₃⟩ := l.sent d' j r t m
    exact ⟨y, κ, ac, σ, by rw [jb, if_neg (mt (ne _).2 n)]; exact a₁, by rw [e₁]; exact a₂, a₃⟩
  · rw [jb]; split
    · rfl
    · exact l.idle d' (by dsimp only at m; rwa [update_of_ne (mt (ne _).1 ‹_›)] at m)
  · have := l.opened
    obtain ⟨y, ey⟩ := Option.ne_none_iff_exists'.1 jn
    rw [z] at sn
    simp only [ey, Phase.isSent, Bool.toNat_true, Bool.toNat_false, Option.toList_some, Option.toList_none, List.length_cons,
      List.length_nil] at op sn
    dsimp only; omega
  · simp only [update_apply]; split
    · simp
    · exact t.jobs w r t'
  · rw [update_of_ne, m]; rintro rfl; cases pj.symm.trans m; exact n rfl

theorem vouches (hM : M.Fixed H) : Vouches ρ M := by
  intro pk r c u
  obtain ⟨y, ey, rel⟩ := ρ.validate pk.deref r.deref
  simp only [ey, val_ok, Option.bind_some, serve_call, Scheme.clients, hM.hon, eval_bind, eval_pure, pure_def, bind_pure_map,
    PMF.map_comp]
  refine Lift.map_right (Lift.of_forall fun _ e₁ o ho => ?_)
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 e₁
  have rel := rel o (by simpa only [bv_deref] using ho)
  obtain ⟨lk, o⟩ := o
  have up : ∀ {x} (i : ℕ) y, c.keys[i]? = some y → (c.keys ++ x)[i]? = some y := fun i y e => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]
  cases y <;> cases rel
  · have cr := ρ.validated _ _ _ _ ho
    exact ⟨by simp [okOf, cr], by simp, rfl, up, by simp +contextual, by simp [cr], rfl⟩
  · exact ⟨by simp [okOf], by simp, rfl, up, by simp, by simp [okOf], rfl⟩

end Sylvanite.Ind.Shipped
