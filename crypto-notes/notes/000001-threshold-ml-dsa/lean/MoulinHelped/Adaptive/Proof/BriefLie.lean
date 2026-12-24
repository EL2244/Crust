import MoulinHelped.Adaptive.Proof.BriefPlan
/-! # A lie that passes shows in the state of the game, and stays there -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Queue
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (X)
open Moulin.Proof.Up (fixed_bind fixed_pure)
open MoulinHelped.Adaptive.Brief (stage back)
open MoulinHelped.Adaptive.Gap
variable {G : Setup} {g : Oracles} {s s' s'' : State G} {c : ℕ} {a a' : OnlineRun G}

/-! ## Runs go on -/
theorem Onward.trans (h : Onward s s') (h' : Onward s' s'') : Onward s s'' := ⟨fun b hb =>
  let ⟨b', m, f1, e1, p, l⟩ := h.runs b hb; let ⟨b'', m', f2, e2, p', l'⟩ := h'.runs b' m
  ⟨b'', m', f2.trans f1, e2.trans e1, p.trans p', List.Subset.trans l l'⟩, fun _ _ m => h'.marks _ _ (h.marks _ _ m)⟩
theorem onward_more (e : s.runs ⊆ s'.runs) (m : ∀ j d, s.Marked j d → s'.Marked j d) : Onward s s' :=
  ⟨fun b hb => ⟨b, e hb, rfl, rfl, .refl _, fun _ => id⟩, m⟩
theorem onward_set (h : s.runs[c]? = some a) {l : List (OnlineRun G)} (e : s'.runs = s.runs.set c a' ++ l) (no : a'.party = a.party ∧ a'.own.1 = a.own.1)
    (p : a.transcript.Pre a'.transcript) (log : a.log ⊆ a'.log) (m : ∀ j d, s.Marked j d → s'.Marked j d) : Onward s s' := by
  refine ⟨fun b hb => ?_, m⟩
  rw [e]
  rcases mem_set_or h hb a' with rfl | hb
  exacts [⟨a', List.mem_append_left _ (set_has h _), no.1, no.2, p, log⟩, ⟨b, List.mem_append_left _ hb, rfl, rfl, .refl _, fun _ => id⟩]
theorem onward_called {β : Type} (p : PostCommit G β) : Onward s (s.called g a p) :=
  onward_more (called_runs g s a p ▸ fun _ => id) fun j d m => by unfold State.Marked at m ⊢; rwa [called_side]
theorem onward_ends (h : s.runs[c]? = some a) (p : PostCommit G (Option ReadyBatch)) : Onward s (s.ends g c a p).2 := by
  have h' : (s.called g a p).runs[c]? = some a := called_runs g s a p ▸ h
  refine (onward_called (g := g) (a := a) p).trans ?_
  unfold State.ends; dsimp only; split
  · exact onward_set h' (List.append_nil _).symm ⟨rfl, rfl⟩ (.refl _) (List.subset_cons_self ..) fun _ _ => id
  · rename_i b _
    exact onward_set (a' := a.ready b) h' (by rw [List.append_nil, List.modify_eq_set_getElem?, h']; rfl) ⟨rfl, rfl⟩ (.refl _)
      (fun _ => id) fun _ _ => id
  · exact .refl _
theorem onward_briefly (h : s.runs[c]? = some a) {p : PostCommit G Unit} {y} (hy : s.Briefly g c a p y) : Onward s y.2 := by
  have h' : (s.called g a p).runs[c]? = some a := called_runs g s a p ▸ h
  refine (onward_called (g := g) (a := a) p).trans ?_
  unfold State.Briefly at hy
  split at hy
  · obtain ⟨v, _, ⟨pads, notes, extra, m, -, rfl⟩, rfl⟩ := hy
    refine onward_set h' (List.append_nil _).symm ⟨rfl, rfl⟩ (.refl _) (List.subset_cons_self ..) fun j d e => ?_
    show (j, d) ∈ List.map _ (_ ++ _)
    rw [List.map_append]; exact List.mem_append_right _ e
  · exact hy ▸ .refl _

theorem lasts : Lasts := by
  intro G g s wide pad fits
  have same {β : Type} {y : β} {s' : State G} (h : Onward s s') :
      ∀ r ∈ (fixed g (pure (y, s') : X _)).support, Onward s r.2 := fun r hr => by
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]; exact h
  have goes {c a p} {s' : State G} (h : Onward s s') (ha : s'.runs[c]? = some a) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide pad) c p s')).support, Onward s r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.trans (onward_ends ha p)
  refine ⟨fun x => ?_, fun e r hr => ?_⟩
  swap
  · rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, -, hr⟩ := hr
    exact goes (onward_more (s' := s.add _) (List.subset_append_left ..) fun _ _ => id) (add_get ..) r hr
  cases x with
  | ora z => exact same (.refl _)
  | look => exact same (.refl _)
  | peek c r => rw [fixed_peek]; exact same (.refl _)
  | next c r p =>
    rw [answer_next]; split
    · exact same (.refl _)
    · rename_i a ha
      have o : Onward s (s.put c (a.took r)) :=
        onward_set ha (List.append_nil _).symm ⟨rfl, rfl⟩ (a.transcript.pre_cons r) (fun _ => id) fun _ _ => id
      split
      exacts [same (.refl _), same o, goes o (put_get ha _)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same (.refl _)
    · rename_i a ha; split
      · rename_i pool _; split_ifs
        exacts [goes (onward_set (a' := a.left pool ts) ha rfl ⟨rfl, rfl⟩ (.refl _) (fun _ => id) fun _ _ => id) (waved_get ..), same (.refl _)]
      · exact same (.refl _)
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same (.refl _)
    · rename_i a ha; split
      · rename_i pool _; split_ifs
        · exact fun r hr => (onward_set (s' := s.briefed c a pool ts msg) (a' := a.left pool ts) ha rfl ⟨rfl, rfl⟩ (.refl _) (fun _ => id)
            fun _ _ => id).trans (onward_briefly (briefed_get ..) (briefly_of g wide fits (briefed_get ..) x _ r hr))
        · exact same (.refl _)
      · exact same (.refl _)
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _
      exact fun y hy => (onward_set (s' := s.onward c a r) (a' := a.on r) ha (List.append_nil _).symm ⟨rfl, rfl⟩ (a.transcript.pre_cons r) (fun _ => id)
        fun _ _ => id).trans (onward_briefly (onward_get ha r) (briefly_of g wide fits (onward_get ha r) x _ y hy))
    · exact same (.refl _)

/-! ## The lie in the terms of the state -/
omit [Bad] in
theorem Lie.congr {key : KeyInfo} {d : Transcript G} {r : ℕ} {x : Step} {c mk} {o o' : OutputShares} (h : Lie g key d r x c mk o)
    (e : ∀ x, x ≠ .wideMask → x ≠ .part → o' x = o x) : Lie g key d r x c mk o' := by
  unfold Lie imaged macOf testShare at h ⊢
  simpa only [fun τ => e (.nonce τ) nofun nofun, fun τ => e (.cross τ) nofun nofun, fun τ => e (.noise τ) nofun nofun, e .key nofun nofun,
    e .macKeys nofun nofun] using h
theorem shows : Shows := by
  rintro G g w s ds - W ⟨C, hC, S, key, K, ht, a, ha, na, r, hr, d, u, n, p, m, y, hy, y', hy', c, hc, l⟩
  have F := W.tidy.fine hC ha na
  have hb : C.t matches .batch .. := by rw [ht]
  have arm : Armed s C.no a.party := W.tidy.ready_of hC ha na (.inl ⟨hb, le_trans (by omega) (Crowd.at_mono p)⟩)
  replace l := l.congr (o' := secretOf d.task.parties d.task.f (s.sharesOf a.own.1)) fun x h1 h2 => by
    rw [u.t, na]
    exact total_congr fun j hj => held_points W.tidy hC arm j hj x h1 h2
  obtain ⟨b, mb, -, nb, q, hq⟩ := arm
  obtain ⟨-, -, -, S', key', K', ht', -, -, mk, -⟩ := (W.tidy.fine hC mb nb).kept q hq
  obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
  refine ⟨a, ha, (mem_sdiff.1 F.under.2.1).2, S, key, K, F.under.1.t.trans ht, r, hr, d, p.t,
    (congrArg Transcript.past p.2).symm ▸ List.drop_suffix .., fun k hk => ?_, fun e => ?_, y, hy, ?_⟩
  · show s.Marked a.party (back d k)
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · exact m
    · rw [back_eq u (by omega)]; exact W.tidy.mark_before hC W.shorts m u (by omega) (by omega)
  · change s.Marked a.party (back d (r + 1)) at e
    rw [back_eq u (by omega)] at e
    obtain ⟨-, -, -, -, -, -, -, -, -, f, -⟩ := W.tidy.mark_run hC W.shorts e (u.upto _)
    have := f.1.2
    rw [Crowd.at_upto (by omega)] at this
    omega
  · obtain ⟨τ, hτ, l⟩ := l
    refine ⟨τ, hτ, ?_⟩
    revert l
    generalize y.1.step = x
    cases x with
    | accept v => exact id
    | release v =>
      exact fun l => ⟨l.1, l.2.1, l.2.2.imp_right fun l => ⟨l.1, y', hy', c, hc, b, mb, nb.trans na.symm, q, by rw [hq]; rfl, mk ▸ l.2⟩⟩
    | _ => exact id

/-! ## Logs -/
theorem logged_heard {w : World G} {ds y F} (hG : G.Ok) (W : Well w g s ds) (hF : flightOf g s y = some F) (r : Option Vals) (j d)
    (m : (F.heard r).2.Marked j d) : s.Marked j d ∨ InLog g (F.heard r).2 (w.crowds ds) j d := by
  obtain ⟨C, hC', key, L⟩ := flights G g w s ds y F hG W hF
  obtain ⟨S, K, ht⟩ := L.batch
  have runs : (marked F.a F.f r F.s).runs = F.s.runs := by unfold marked; split_ifs <;> rfl
  have : (j = F.a.party ∧ d = F.a.transcript) ∨ s.Marked j d := by
    change (marked F.a F.f r F.s).Marked j d at m
    unfold marked State.Marked at m; unfold State.Marked; rw [← L.side.1]
    split_ifs at m
    exacts [(List.mem_cons.1 m).imp_left Prod.mk.inj, .inr m]
  rcases this with ⟨rfl, rfl⟩ | m
  · exact .inr ⟨C, L.no ▸ hC', L.under.1, S, key, K, ht, _, set_has (runs ▸ L.run) _, rfl, L.no, .refl _, _, List.mem_cons_self, L.sent⟩
  · exact .inl m

/-! ## The call that raises the flag -/
theorem caught : Caught := by
  rintro G g w s ds p γ b b' y F v hG W J lg hF ⟨-, last, τ, hτ, st⟩
  obtain ⟨C, hC', key, L⟩ := flights G g w s ds y F hG W hF
  have hC : (w.crowds ds)[C.no]? = some C := L.no ▸ hC'
  obtain ⟨S, K, ht⟩ := L.batch
  obtain ⟨low, noted⟩ := J.batch C (List.mem_of_getElem? hC) S key K ht
  have can : Canon g false C key (F.call false) := L.canon W.tidy hC J.extra
  have u := L.under.1
  have h6 : C.at F.a.transcript ≤ 6 := can.short.2
  have sg : stage F.f.step = C.at F.a.transcript - 3 := can.stage_eq
  have ts : ((F.less γ).call true).ts = C.ts F.a.transcript := can.ts_eq
  have st' : stage F.f.step = 2 ∨ stage F.f.step = 3 := st.imp And.left And.left
  have lv : ((F.less γ).call true).live = C.live' g F.a.transcript key := can.live_eq (show 4 ≤ C.at F.a.transcript by omega)
  have others : ∀ j ∈ (C.t.signers \ G.corrupt).erase F.a.party, s.Marked j F.a.transcript := fun j hj =>
    (J.keys _ _).1 (J.tables.2 ▸ last j (by rw [← u.t] at hj; exact hj))
  have early {n} (h3 : 3 ≤ n) (hn : n < C.at F.a.transcript) (j) (hj : j ∈ C.t.signers \ G.corrupt) : s.Marked j (F.a.transcript.upto (C.len + n)) := by
    have m := (L.last W hC others j hj).2 (by omega)
    rw [back_eq u (by omega)] at m
    rcases Nat.lt_or_ge n (C.at F.a.transcript - 1) with e | e
    · have := W.tidy.mark_before hC W.shorts m (u.upto _) h3 (by rw [Crowd.at_upto (by omega)]; omega)
      rwa [Transcript.upto_upto _ (by omega)] at this
    · rwa [show C.at F.a.transcript - 1 = n by omega] at m
  have at' {n} (hn : n ≤ C.at F.a.transcript) : C.at (F.a.transcript.upto (C.len + n)) = n := Crowd.at_upto hn
  have note {n} (h3 : 3 ≤ n) (hn : n < C.at F.a.transcript) := noted _ (u.upto n)
    (can.short.1.pre_of (F.a.transcript.pre_upto _) ⟨can.is_batch, h3.trans (at' hn.le).ge⟩) fun j hj => J.tables.2 ▸ (J.keys _ _).2 (early h3 hn j hj)
  have hτ' := Brief.live_ts hτ
  have cp := Crowd.c'_pre (C := C) (g := g) (key := key) (F.a.transcript.pre_upto (C.len + 4)) (at' (n := 4) (by omega)).ge
  have logged : ∃ y' ∈ F.a.log, y'.1.step = .testValue (C.c' g F.a.transcript key) := by
    obtain ⟨C', hC₁, u', S', key', K', ht', a, ha, pa, na, pre, y', hy', e⟩ := lg _ _ (early (n := 4) (by omega) (by omega) _ L.under.2.2)
    obtain ⟨-, rfl⟩ := W.tidy.crowd_eq hC₁ hC u' (u.upto 4)
    obtain ⟨-, rfl, -⟩ := Task.batch.inj (ht.symm.trans ht')
    rcases L.before with ⟨h3, -⟩ | ⟨x, r, hx, ea, sh, -⟩
    · omega
    have nx : x.own.1 = C'.no := (congrArg (·.own.1) ea).symm.trans L.no
    have px : x.transcript.Pre F.a.transcript := ea ▸ x.transcript.pre_cons r
    have a4 := at' (n := 4) (by omega)
    obtain rfl := W.tidy.run_eq hC ha (List.mem_of_getElem? hx) (pa.trans (congrArg (·.party) ea)) na nx
      (.inr ⟨Crowd.Wave.of_pre ⟨can.is_batch, by omega⟩ pre, sh.1, τ, by
        rw [← Crowd.ts_pre pre (by omega), Crowd.ts_pre (F.a.transcript.pre_upto _) (by omega), ← ts]; exact hτ', by
        rw [Crowd.ts_pre px sh.1.2, ← ts]; exact hτ'⟩)
    refine ⟨y', ea ▸ hy', ?_⟩
    rw [e, ← cp.1]
    rcases sent_cases g C' F.a.party _ key (a4.ge.trans' (by decide)) (a4.le.trans (by decide)) with ⟨n, -⟩ | ⟨-, e⟩ | ⟨n, -⟩ | ⟨n, -⟩
    exacts [by omega, e ▸ rfl, by omega, by omega]
  obtain ⟨y', hy', ey⟩ := logged
  have mk : marked F.a F.f (some v) F.s = { F.s with fast.marks := ((F.a.party, F.a.transcript), 0) :: F.s.fast.marks } :=
    if_pos (.inl rfl)
  have lie (k : ¬ b'.True ((F.less γ).call true) τ) : ∃ n < 1536, ((F.a.transcript.past.getD (stage F.f.step - 1) {}).sum
      (1536 * (F.a.transcript.past.getD (stage F.f.step) {}).request.1.idxOf τ + n)).2 ≠ imaged (g (.a key.rho)) τ C.tot n := by
    have note := (note le_rfl (by omega)).1 (at' (by omega)) τ
    rw [Crowd.ts_pre (F.a.transcript.pre_upto _) (at' (n := 3) (by omega)).ge, ← ts] at note
    by_contra all
    refine k fun n hn => ?_
    have e : back F.a.transcript (stage F.f.step - 1 + 1) = F.a.transcript.upto (C.len + 3) := by
      rw [back_eq u (by omega)]; congr 2; omega
    show ((F.a.transcript.past.getD (stage F.f.step - 1) {}).sum _ - b'.notes (back F.a.transcript (stage F.f.step - 1 + 1)) _).2 = 0
    rw [e, Prod.snd_sub, note hτ' n hn]
    exact sub_eq_zero.2 (by_contra fun ne => all ⟨n, hn, ne⟩)
  have nm : Brief.names F.f.step τ := of_decide_eq_true (List.mem_filter.1 hτ).2
  have lt : τ < C.t.attempts := (W.tidy.crowds.2 _ C hC).2.2.2.2 τ (Option.isSome_iff_ne_none.2 (can.tries.2.2 τ (ts ▸ hτ')))
  have cg : cut C.t.macCount (C.tot .macKeys) = cut C.t.macCount (b'.guards C.no) := by rw [low.total, cut_cut, min_self, min_self]
  have small : MacField.wide (macOf F.a.transcript.task τ C.tot) = Brief.elt #F.a.transcript.task.signers τ 0 (b'.guards F.a.own.1) := by
    have := congrArg (fun y => MacField.wide (cut (4, 8) y)) (guardOf_guards C.t cg lt)
    simp only [cut_cut, MacField.wide_cut (n := (4, 8)) le_rfl le_rfl, show min 4 1284 = 4 from rfl, min_eq_left (Nat.le_add_right 8 _)] at this
    rw [u.t, L.no]
    exact this.trans (Brief.wide_guard _)
  have hot : ((F.less γ).call true).hot τ = fun n => (C.tot (.noise τ) (1 + n)).1 :=
    funext fun n => congrArg (fun v : Vals => (v (1 + n)).1) (L.totals_less W J hC (x := .noise τ) nofun nofun nofun nofun)
  refine ⟨C, hC, S, key, K, ht, { F.a with log := (F.f, { sum := v }) :: F.a.log }, ?_, L.no, stage F.f.step, mem_Icc.2 (by omega),
    F.a.transcript, u, by omega, .refl _, ?_, _, List.mem_cons_self, y', List.mem_cons_of_mem _ hy', _, ey, τ, hτ', ?_⟩
  · rw [Flying.heard, mk]; exact set_has L.run _
  · rw [Flying.heard, mk]; exact List.mem_cons_self
  have idx (gv : ℕ → Option Moulin.Fp) (e : ∀ τ, Brief.names F.f.step τ ↔ gv τ ≠ none) :
      (F.a.transcript.past.getD (stage F.f.step) {}).request.1.filter (gv · ≠ none) = ((F.less γ).call true).live :=
    List.filter_congr fun τ _ => decide_eq_decide.2 (e τ).symm
  rcases sent_cases g C F.a.party F.a.transcript key (by omega) h6 with ⟨n, -⟩ | ⟨n, -⟩ | ⟨n, e⟩ | ⟨n, e⟩
  · omega
  · omega
  · have sx : F.f.step = .accept (gvOf (C.live' g F.a.transcript key) (C.rep F.a.transcript 5).sum) := by rw [L.sent, e]; rfl
    obtain ⟨k, tr, z⟩ := st.resolve_right fun k => by have : stage F.f.step = 3 := k.1; omega
    replace lie := lie tr
    replace idx := idx _ fun τ => by rw [sx]; rfl
    dsimp only
    rw [sx] at nm lie idx ⊢
    refine ⟨rfl, nm, lie, ?_⟩
    rw [small, idx]
    exact z
  · have sx : F.f.step = .release (gvOf (C.live' g F.a.transcript key) (C.rep F.a.transcript 5).sum) := by rw [L.sent, e]; rfl
    obtain ⟨k, z⟩ := st.resolve_left fun k => by have : stage F.f.step = 2 := k.1; omega
    replace idx := idx _ fun τ => by rw [sx]; rfl
    have sc : ((F.less γ).call true).step = _ := sx
    dsimp only
    rw [sx] at nm lie idx ⊢
    refine ⟨rfl, nm, z.imp lie fun z => ⟨?_, fun q => z.2 ⟨?_, ?_⟩⟩⟩
    · rw [small, idx]
      exact z.1
    · have note := (note (n := 4) (by omega) (by omega)).2 (at' (by omega)) τ
      rw [cp.1, cp.2] at note
      have m : τ ∈ C.live' g F.a.transcript key := lv ▸ hτ
      have q1 := q.1
      rw [gvOf, List.idxOf?_eq_some_iff.2 ⟨List.idxOf_lt_length_of_mem m, List.getElem_idxOf _, fun _ h => beq_eq_false_iff_ne.1 (List.not_of_lt_findIdx h)⟩,
        Option.map_some, u.t, ← note m] at q1
      show ((F.a.transcript.past.getD 1 {}).sum _ - b'.notes (back F.a.transcript 2) _).1 = 0
      rw [back_eq u (by omega), past_get u (by omega), n, lv, Prod.fst_sub]
      exact sub_eq_zero.2 (Option.some.inj q1)
    · rw [Brief.Call.acc, sc, hot]
      exact q.2
end MoulinHelped.Adaptive.Queue
