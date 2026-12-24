import MoulinMajority.Strong.Proof.Simulated
/-! # No more releases than attempts spent -/
open Common Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Finset Function Shared.Games
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {cs cs' : List (Crowd G)} {a : OnlineRun G} {c : ℕ}

/-- A step that shows a share of b names attempts of a phase that has reached this step. -/
def Fair (cs : List (Crowd G)) (s : State G) (no : ℕ) (dg : Transcript G) (x : Step) : Prop := ∀ tv τ, x = .accept tv → tv τ ≠ none →
  ∃ C ∈ cs, C.no = no ∧ C.t matches .batch .. ∧ s.Came C τ 7 (·.Pre dg)
def Logged (cs : List (Crowd G)) (s : State G) : Prop := ∀ a ∈ s.runs, ∀ e ∈ a.log, Fair cs s a.own.1 a.transcript e.1.step
theorem Fair.more {no dg x} (h : Fair cs s no dg x) (m : cs ⊆ cs') (t : s.tags ⊆ s'.tags) : Fair cs' s' no dg x := fun tv τ e n =>
  let ⟨C, hC, a, b, c⟩ := h tv τ e n; ⟨C, m hC, a, b, c.more t⟩
theorem Fair.later {no dg dg' x} (h : Fair cs s no dg x) (p : dg.Pre dg') : Fair cs s no dg' x := fun tv τ e n =>
  let ⟨C, hC, a, b, j, d, r, h7, m, q⟩ := h tv τ e n; ⟨C, hC, a, b, j, d, r, h7, m, q.trans p⟩
theorem Logged.more (h : Logged cs s) (m : cs ⊆ cs') : Logged cs' s := fun a ha e he => (h a ha e he).more m fun _ => id
theorem Logged.put (h : Logged cs s) (t : s.tags ⊆ s'.tags) {b : OnlineRun G} (r : ∀ x ∈ s'.runs, x ∈ s.runs ∨ x = b)
    (hb : ∀ e ∈ b.log, Fair cs s b.own.1 b.transcript e.1.step) : Logged cs s' := fun x hx e he =>
  ((r x hx).elim (fun m => h x m e he) fun q => by subst q; exact hb e he).more (fun _ => id) t
theorem Logged.ends (h : Logged cs s) (ha : s.runs[c]? = some a) {P} (hP : ∀ f k, P.head g = .send f k → Fair cs s a.own.1 a.transcript f.step) :
    Logged cs (s.ends g c a P).2 := by
  have t := (grows_ends (g := g) ha P).1
  have r := called_runs g s a P
  have own := h a (List.mem_of_getElem? ha)
  revert t
  unfold State.ends; dsimp only; split
  · rename_i f k e
    refine fun t => h.put t (b := (a.send f (f.body a.own.2) k (s.called g a P).tags).1) (fun x hx => ?_) fun y hy => ?_
    · exact (List.mem_or_eq_of_mem_set hx).imp_left (r ▸ id)
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [hP f k e, own y hy]
  · rename_i b e
    refine fun t => h.put t (b := { a with result := b }) (fun x hx => ?_) own
    dsimp only at hx; rw [List.modify_eq_set_getElem?, r, ha] at hx
    exact List.mem_or_eq_of_mem_set hx
  · exact fun t => h.put t (b := a) (fun x hx => .inl (r ▸ hx)) own
theorem Fair.other {no dg} : Fair cs s no dg .other := fun _ _ => nofun
theorem logged_enter (wide) (e : Entry G) (h : Logged cs s) : ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, Logged cs r.2 := by
  intro r hr
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  refine hr ▸ Logged.ends (h.put (s' := s.add _) (fun _ => id) (fun x hx => (List.mem_append.1 hx).imp_right List.mem_singleton.1) fun _ h => (List.not_mem_nil h).elim)
    (add_get ..) fun f k e' => ?_
  unfold Entry.flow at e'; split at e' <;> cases e' <;> exact .other
theorem logged_answer (hG : G.Ok) (W : Well w g s ds) (wide) (x : OnlineMove G) (h : Logged (w.crowds ds) s) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, Logged (w.crowds ds) r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Logged (w.crowds ds) s') : ∀ r ∈ (fixed g (pure (y, s') : Box.X _)).support, Logged (w.crowds ds) r.2 :=
    fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  have goes {c a P} {s' : State G} (h : Logged (w.crowds ds) s') (ha : s'.runs[c]? = some a)
      (hP : ∀ f k, P.head g = .send f k → Fair (w.crowds ds) s' a.own.1 a.transcript f.step) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c P s')).support, Logged (w.crowds ds) r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.ends ha hP
  cases x with
  | ora z => exact same h
  | look => exact same h
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same h
    · rename_i a ha; split
      · split_ifs
        · refine goes (fun x hx e he => ?_) (waved_get ..) fun f k e => by cases e; exact .other
          rcases List.mem_append.1 hx with hx | hx
          · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
            exacts [(h x hx e he).more (fun _ => id) fun _ => id, (h a (List.mem_of_getElem? ha) e he).more (fun _ => id) fun _ => id]
          · cases List.mem_singleton.1 hx; cases he
        · exact same h
      · exact same h
  | next c y q =>
    rw [answer_next]; split
    · exact same h
    rename_i a ha
    have hm := List.mem_of_getElem? ha
    have took : Logged (w.crowds ds) (s.put c (a.took y)) := h.put (fun _ => id) (fun x hx => List.mem_or_eq_of_mem_set hx)
      fun e he => (h a hm e he).later (a.transcript.pre_cons y)
    split
    · exact same h
    · exact same took
    rename_i P ht
    refine goes took (put_get ha _) fun f k e tv τ st hτ => ?_
    obtain ⟨C, hC, hC', hn, -⟩ := W.crowd hm
    rcases (truth G g s _ hG W.tidy a hm C hC).1 y q P ht with rfl | ⟨rfl, re⟩
    · cases e
    have does := Crowd.does_fly e
    generalize (C.flow g a.party _).asks g = x at does
    cases does with
    | @wave7 S key K ht h7 =>
      cases st
      refine ⟨C, List.mem_of_getElem? hC, hn.symm, by rw [ht], _, _, re.more fun _ => id, h7, live_ts (g := g) (key := key) ?_, .refl _⟩
      by_contra lv
      exact hτ (by rw [gvOf, List.idxOf?_eq_none_iff.2 lv]; rfl)
    | _ => cases st
theorem released_le (hG : G.Ok) (T : s.Tidy g cs) (h : Logged cs s) : {x | ∃ d, Released s d x}.encard ≤ s.attemptsSpent := by
  let F (b : OnlineRun G) : List (ℕ × ℕ) :=
    cs[b.own.1]?.elim [] fun C => if C.t.IsLeader b.party ∧ C.Wave b.transcript then (C.ts b.transcript).map (b.own.1, ·) else []
  have len : (s.runs.flatMap F).length = (s.runs.map (spends cs)).sum := by
    rw [List.length_flatMap]; congr 2; funext b
    simp only [F, spends]; cases cs[b.own.1]? with
    | none => rfl
    | some C => simp only [Option.elim]; split_ifs <;> simp
  refine (Set.encard_le_encard (t := ((s.runs.flatMap F).toFinset : Set (ℕ × ℕ))) ?_).trans ?_
  · rintro x ⟨d₀, a, ha, e1, -, -, e, he, tv, v, st, hv, -⟩
    obtain ⟨C, hC, no, hb, j, d, re, h7, hτ, -⟩ := h a ha e he tv x.2 st (by rw [hv]; nofun)
    obtain ⟨n, hC⟩ := List.mem_iff_getElem?.1 hC
    obtain ⟨i, hi, lead⟩ := exists_lead hG (T.ok hC)
    obtain ⟨-, b, hb', e, nb, -, w, r⟩ := T.wave_run (T.at_no hC) hb re (by omega) hi
    refine mem_coe.2 (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨b, hb', ?_⟩))
    simp only [F, nb, T.at_no hC, Option.elim, if_pos (And.intro (e ▸ lead) w), List.mem_map]
    exact ⟨x.2, Crowd.ts_congr r ▸ hτ, by rw [no, e1]⟩
  · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans (len.trans_le T.met.1)
theorem points_eq (T : s.Tidy g cs) {a b : OnlineRun G} (ha : a ∈ s.runs) (hb : b ∈ s.runs) (p : a.party = b.party) (n : a.own.1 = b.own.1) (τ : ℕ) :
    a.own.2 (.noise τ) = b.own.2 (.noise τ) := by
  obtain ⟨C, hC, F⟩ := T.runs a ha
  obtain ⟨C', hC', F'⟩ := T.runs b hb
  cases (n ▸ hC : cs[b.own.1]? = some C).symm.trans hC'
  obtain ⟨u, e⟩ := F.own; obtain ⟨u', e'⟩ := F'.own
  simp [e, e', p]

/-! ## Each session begins a phase of its batch -/
def Starts (cs : List (Crowd G)) (no : ℕ) (d : Transcript G) (m : Bytes) : Prop :=
  ∃ C ∈ cs, ∃ S key K, C.t = .batch S key K ∧ C.Under d ∧ C.at d = 3 ∧ no = key.keyNo ∧ m = C.msg d
def Begun (cs : List (Crowd G)) (s : State G) : Prop := ∀ y ∈ s.sessions, Starts cs y.1 y.2.1 y.2.2.1
theorem Begun.more (h : Begun cs s) (m : cs ⊆ cs') : Begun cs' s := fun y hy => let ⟨C, hC, r⟩ := h y hy; ⟨C, m hC, r⟩
theorem begun_did : ∀ (x : List Ask) (s : State G), Begun cs s → (∀ key A m, .spend key A m ∈ x → Starts cs key.keyNo a.transcript m) →
    Begun cs (x.foldl (State.did g a) s)
  | [], _, h, _ => h
  | x :: l, s, h, n => begun_did l _ (by
      cases x <;> first | exact h | exact List.forall_mem_cons.2 ⟨n _ _ _ List.mem_cons_self, h⟩) fun _ _ _ m => n _ _ _ (List.mem_cons_of_mem _ m)
theorem Begun.ends (h : Begun cs s) {P} (hP : ∀ key A m, .spend key A m ∈ P.asks g → Starts cs key.keyNo a.transcript m) :
    Begun cs (s.ends g c a P).2 := by
  have := begun_did (g := g) _ s h hP
  unfold State.ends; dsimp only; split <;> exact this
theorem begun_enter (wide) (e : Entry G) (h : Begun cs s) : ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, Begun cs r.2 := by
  intro r hr
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  refine hr ▸ Begun.ends (s := s.add _) h fun key A m e' => ?_
  unfold Entry.flow at e'; split at e' <;> cases e'
theorem begun_answer (hG : G.Ok) (W : Well w g s ds) (wide) (x : OnlineMove G) (h : Begun (w.crowds ds) s) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, Begun (w.crowds ds) r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Begun (w.crowds ds) s') : ∀ r ∈ (fixed g (pure (y, s') : Box.X _)).support, Begun (w.crowds ds) r.2 :=
    fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  have goes {c a P} {s' : State G} (h : Begun (w.crowds ds) s') (ha : s'.runs[c]? = some a)
      (hP : ∀ key A m, .spend key A m ∈ P.asks g → Starts (w.crowds ds) key.keyNo a.transcript m) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c P s')).support, Begun (w.crowds ds) r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.ends hP
  cases x with
  | ora z => exact same h
  | look => exact same h
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same h
    · rename_i a ha; split
      · rename_i pool hp
        split_ifs
        · refine goes (s' := s.waved c a pool ts msg) h (waved_get ..) fun key A m e => ?_
          cases List.mem_singleton.1 e
          obtain ⟨C, hC, F⟩ := W.tidy.runs a (List.mem_of_getElem? ha)
          obtain ⟨-, h2, -, S, key, K, ht, k, -⟩ := F.kept pool hp
          refine ⟨C, List.mem_of_getElem? hC, S, key, K, ht, F.under.1.cons _, (F.under.1.at_cons _).trans (by omega), by rw [k], ?_⟩
          have := F.under.1.rep_cons { request := (ts, msg) }
          rw [h2] at this
          exact (congrArg (·.request.2) this).symm
        · exact same h
      · exact same h
  | next c y q =>
    rw [answer_next]; split
    · exact same h
    rename_i a ha
    have hm := List.mem_of_getElem? ha
    split
    · exact same h
    · exact same (s' := s.put c _) h
    rename_i P ht
    refine goes (s' := s.put c _) h (put_get ha _) fun key A m e => ?_
    obtain ⟨C, hC, -⟩ := W.crowd hm
    rcases (truth G g s _ hG W.tidy a hm C hC).1 y q P ht with rfl | ⟨rfl, re⟩
    · cases e
    have does := C.does g a.party ⟨a.transcript.task, y :: a.transcript.past⟩
    generalize (C.flow g a.party _).asks g = x at does e
    generalize (C.flow g a.party _).head g = p at does
    cases does with
    | @wave3 S key K ht h3 => cases List.mem_singleton.1 e; exact ⟨C, List.mem_of_getElem? hC, S, _, K, ht, re.under, h3, rfl, rfl⟩
    | fail h => cases h _ e
    | _ => simp at e
theorem phase_of (T : s.Tidy g cs) (h : Logged cs s) (b : Begun cs s) {y} (hy : y ∈ s.sessions) {x} (r : Released s y.2.1 x) :
    ∃ C S key K j d, cs[x.1]? = some C ∧ C.t = .batch S key K ∧ s.Reached C j d ∧ C.at d = 7 ∧ x.2 ∈ C.ts d ∧
      (y.1, y.2.1, y.2.2.1) = (key.keyNo, d.upto (C.len + 3), C.msg (d.upto (C.len + 3))) := by
  obtain ⟨a, ha, e1, ta, sf, e, he, tv, v, st, hv, -⟩ := r
  obtain ⟨C, hC, no, -, j, d, re, h7, hτ, pre⟩ := h a ha e he tv x.2 st (by rw [hv]; nofun)
  obtain ⟨C', hC', S, key, K, ht, u, h3, kn, m⟩ := b y hy
  obtain ⟨n, hC⟩ := List.mem_iff_getElem?.1 hC
  obtain ⟨n', hC'⟩ := List.mem_iff_getElem?.1 hC'
  have p : y.2.1.Pre a.transcript := ⟨sf.length_le, by
    rw [Transcript.upto, ← List.suffix_iff_eq_drop.1 sf, ta]⟩
  obtain ⟨-, rfl⟩ := T.crowd_eq hC hC' (re.under.of_pre pre) (u.of_pre p)
  have q : y.2.1 = d.upto (C.len + 3) := p.eq ((d.pre_upto _).trans pre) (by
    rw [u.length, Transcript.upto_size, re.under.length]; omega)
  exact ⟨C, S, key, K, j, d, e1 ▸ no ▸ T.at_no hC, ht, re, h7, hτ, by rw [kn, m, q]⟩
theorem counted (hG : G.Ok) (T : s.Tidy g cs) (h : Logged cs s) (b : Begun cs s) : ¬ Miscounted s := by
  rintro (n | ⟨a, ha, b, hb, p, n, τ, e⟩ | ⟨y, hy, y', hy', x, r, r', n⟩)
  · exact not_lt.2 (released_le hG T h) n
  · exact e (points_eq T ha hb p n τ)
  obtain ⟨C, S, key, K, j, d, hC, ht, re, h7, hτ, e⟩ := phase_of T h b hy r
  obtain ⟨C', S', key', K', j', d', hC', ht', re', h7', hτ', e'⟩ := phase_of T h b hy' r'
  cases hC.symm.trans hC'
  cases ht.symm.trans ht'
  exact n (by rw [e, e', T.same_first hG (T.at_no hC) (by rw [ht]) re re' (by omega) (by omega) hτ hτ'])

variable {α : Type}
def beyond (_ : α) (s : State G) : Box.X Bool := pure (decide (Miscounted s))
theorem mid_zero (hG : G.Ok) (A : Prog (Move G) Move.Reply α) :
    worth Task.plan (midMode g) (fun o z => paid g beyond o z) A (GameState.init.2, false) = 0 := by
  have kept := kept_holds G g hG
  let Inv (z : World G × State G × Bool) : Prop := z.2.2 = true ∨ z.2.2 = false ∧ ∃ ds, Well z.1 g z.2.1 ds ∧ Logged (z.1.crowds ds) z.2.1 ∧ Begun (z.1.crowds ds) z.2.1
  have enter {w₁ : World G} {s b e} (i : b = true ∨ b = false ∧ ∃ ds a κ I, e = w₁.entryAt I a κ ∧ Ready w₁ g s ds a κ I ∧
      Logged (w₁.crowds ds) s ∧ Begun (w₁.crowds ds) s) :
      ∀ r ∈ ((laterOn G g midWide).enter e (s, b)).support, Inv (w₁, r.2) := fun r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact i.imp_right fun ⟨h, ds, a, κ, I, e, R, L⟩ => ⟨h, ds, (kept.2 w₁ _ ds R.well).2.2.1 a κ I _ R _ (e ▸ hy), logged_enter _ _ L.1 y hy,
      begun_enter _ _ L.2 y hy⟩
  have stays (x : Move G) (z) (i : Inv z) : ∀ r ∈ (step Task.plan (midMode g) x z).support, Inv r.2 := by
    intro r hr
    obtain ⟨w, s, b⟩ := z
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (midMode g) x w (s, b) link_mid_plain ▸ hr)
    cases y with
    | said r w₁ =>
      cases (PMF.mem_support_pure_iff ..).1 hr
      refine i.imp_right fun ⟨h, ds, W, L⟩ => ?_
      have fr := (fronts_holds G w s.takes x hG W.sane).2 _ hy
      exact ⟨h, ds, (kept.2 w s ds W).1 w₁ fr.1 fr.2.1, crowds_congr fr.2.1.passed ▸ L⟩
    | late y f =>
      obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      exact i.imp_right fun ⟨h, ds, W, L⟩ => ⟨h, ds, (kept.2 w s ds W).2.2.2 y _ _ hy', logged_answer hG W _ y L.1 _ hy',
        begun_answer hG W _ y L.2 _ hy'⟩
    | pass w₁ a κ f =>
      rcases i with (rfl : b = true) | ⟨(rfl : b = false), ds, W, L⟩
      · simp only [MoveOutcome.rest] at hr
        cases hI : a.transcript.sid with
        | none => rw [hI] at hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact .inl rfl
        | some I =>
          rw [hI] at hr
          obtain ⟨⟨w₂, s₂, b₂⟩, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
          obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
          refine enter (.inl ?_) r h3
          split_ifs at h1
          · cases (PMF.mem_support_pure_iff ..).1 h1; rfl
          · obtain ⟨⟨v, z⟩, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h1
            have := mid_first_state w₁ a κ _ _ hy
            cases e; split_ifs at this <;> exact congrArg Prod.snd this
      obtain ⟨I, ps⟩ := (fronts_holds G w s.takes x hG W.sane).2 _ hy
      have R := (kept.2 w s ds W).2.1 w₁ a κ I ps
      have L₁ : Logged (w₁.crowds ds) s ∧ Begun (w₁.crowds ds) s := crowds_congr ps.grows.passed ▸ L
      simp only [MoveOutcome.rest, ps.run.2.2, Option.elim, ps.grows.passed] at hr
      obtain ⟨⟨w₂, s₂, b₂⟩, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      refine enter ?_ r h3
      split_ifs at R h1 with c
      · cases (PMF.mem_support_pure_iff ..).1 h1
        exact .inr ⟨rfl, ds, a, κ, I, rfl, R, L₁⟩
      obtain ⟨⟨v, z⟩, hy', e⟩ := (PMF.mem_support_map_iff ..).1 h1
      have st := mid_first_state w₁ a κ _ _ hy'
      cases e
      by_cases sd : w₁.Sound Task.plan a.transcript
      swap; · exact .inl (congrArg Prod.snd (st.trans (if_neg sd)))
      cases st.trans (if_pos sd)
      have sane := ps.sane; rw [if_neg c] at sane
      have ix := (firsts_holds G w₁ ds a κ I s hG sane (by
        unfold World.Owes; rw [ps.grows.passed]; exact List.Forall₂.imp (fun D y h => ⟨h.1, ps.grows.pays D h.2⟩) W.owes) ps.run.1 ps.run.2.1 ps.run.2.2).2.2.1
      have form : ∃ aim π u, v = w₁.added a κ aim π + midOwn a.transcript.task u := by
        by_contra n
        have := mid_first (g := g) (κ := κ) sd ix (s, false) fun v' => ind (v' = v)
        have z : avg ((midMode g).firstCommit w₁ a κ (s, false)) (fun r => ind (r.1 = v)) = 0 := by
          rw [this]
          exact le_zero_iff.1 (Up.mean_le _ fun aim _ => Up.mean_le _ fun π _ => Up.mean_le _ fun u _ =>
            (ind_neg fun e => n ⟨aim, π, u, e.symm⟩).le)
        have := ENNReal.tsum_eq_zero.1 z (v, s, false)
        exact hy' (by simpa [ind] using this)
      obtain ⟨aim, π, u, rfl⟩ := form
      have sub : w₁.crowds ds ⊆ (w₁.with I (w₁.added a κ aim π + midOwn a.transcript.task u)).crowds (ds ++ [w₁.due a κ s]) := by
        rw [crowds_with (ps.grows.passed ▸ W.owes.length)]; exact List.subset_append_left ..
      exact .inr ⟨rfl, _, a, κ, I, rfl, R sd aim π _, L₁.1.more sub, L₁.2.more sub⟩
  suffices k : ∀ z, Inv z → Hop.val (step Task.plan (midMode g)) (fun o z => paid g beyond o z.2) A z = 0 from
    k _ (.inr ⟨rfl, [], kept.1, nofun, nofun⟩)
  induction A with
  | ret o =>
    rintro ⟨w, s, b⟩ i
    refine (val_ret ..).trans ?_
    rcases i with (rfl : b = true) | ⟨(rfl : b = false), ds, W, L⟩
    · rfl
    · simp only [paid, beyond, decide_eq_false (counted hG W.tidy L.1 L.2)]
      simp [PMF.pure_apply]
  | draw q k ih => exact fun z i => (val_draw ..).trans (le_zero_iff.1 (Up.mean_le _ fun b _ => (ih b z i).le))
  | ask x k ih => exact fun z i => (val_ask ..).trans (le_zero_iff.1 (Up.mean_le _ fun r hr => (ih r.1 r.2 (stays x z i r hr)).le))
theorem bounded : Bounded := by
  intro G α A ok
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game beyond).play A) true ≤ 0 * fixed g (pure false : Box.X Bool) true + fixed g (pure false : Box.X Bool) true + d := by
    rw [ends]
    refine (earlyOpenings G _ (later G g) (paid g beyond) (A ()) _ ok (later_ok g _)).trans (add_le_add ?_ le_add_self)
    refine ((wides_of keeps planned G _ g _ _ _ ok).trans (mul_le_mul_right ((Round.sums_of keeps planned passed G _ g _ _ _ ok).trans
      (mul_le_mul_right (mid_zero ok _).le _)) _)).trans (by simp)
  have l := lazy_le Ora.law _ _ _ _ d fix
  have lf : lazy Ora.law (pure false : Box.X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : Box.X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, mul_zero, add_zero, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  change (game beyond).chance A ≤ _
  rw [chance_eq]
  exact (ENNReal.toReal_mono dt l).trans (terms_le G.maxRuns)
end MoulinMajority.Strong
