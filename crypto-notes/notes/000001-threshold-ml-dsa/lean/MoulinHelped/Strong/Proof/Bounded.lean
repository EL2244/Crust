import MoulinHelped.Strong.Proof.Simulated
/-! # No more releases than attempts spent -/
open Common Common.Hop Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority (Vals)
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Classical Finset Function Shared.Games
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {cs cs' : List (Crowd G)} {a : OnlineRun G} {c : ℕ}

/-- A step that names a test value names an attempt of the run's phase. -/
def Fair (cs : List (Crowd G)) (s : State G) (no : ℕ) (dg : Transcript G) (x : Step) : Prop := ∀ tv τ, x = .accept tv ∨ x = .release tv → tv τ ≠ none →
  ∃ C ∈ cs, C.no = no ∧ C.t matches .batch .. ∧ ∃ d, d.Pre dg ∧ C.Under d ∧ 4 ≤ C.at d ∧ τ ∈ C.ts d ∧ ((C.rep d 3).fast ∨ ∃ j, s.Reached C j d)
def Starts (cs : List (Crowd G)) (no : ℕ) (d : Transcript G) (m : Bytes) : Prop :=
  ∃ C ∈ cs, ∃ S key K, C.t = .batch S key K ∧ C.Under d ∧ C.at d = 3 ∧ no = key.keyNo ∧ m = C.msg d
/-- The logs name attempts of their phases, and each session begins a phase of its batch. -/
def Logged (cs : List (Crowd G)) (s : State G) : Prop :=
  (∀ a ∈ s.runs, ∀ e ∈ a.log, Fair cs s a.own.1 a.transcript e.1.step) ∧ ∀ y ∈ s.sessions, Starts cs y.1 y.2.1 y.2.2.1
theorem Fair.more {no dg dg' x} (h : Fair cs s no dg x) (m : cs ⊆ cs') (t : s.tags ⊆ s'.tags) (p : dg.Pre dg') : Fair cs' s' no dg' x := fun tv τ e n =>
  let ⟨C, hC, a, b, d, q, u, h4, hτ, r⟩ := h tv τ e n; ⟨C, m hC, a, b, d, q.trans p, u, h4, hτ, r.imp_right fun ⟨j, r⟩ => ⟨j, r.more t⟩⟩
theorem Fair.other {no dg} : Fair cs s no dg .other := fun _ _ => nofun
theorem Logged.more (h : Logged cs s) (m : cs ⊆ cs') : Logged cs' s :=
  ⟨fun a ha e he => (h.1 a ha e he).more m (fun _ => id) (.refl _), fun y hy => let ⟨C, hC, r⟩ := h.2 y hy; ⟨C, m hC, r⟩⟩
theorem Logged.put (h : Logged cs s) (t : s.tags ⊆ s'.tags) (ss : s'.sessions = s.sessions) {b b' : OnlineRun G} (r : ∀ x ∈ s'.runs, x ∈ s.runs ∨ x = b ∨ x = b')
    (hb : ∀ e ∈ b.log, Fair cs s b.own.1 b.transcript e.1.step) (hb' : b'.log = []) : Logged cs s' := ⟨fun x hx e he =>
  ((r x hx).elim (fun m => h.1 x m e he) fun q => by
    rcases q with rfl | rfl
    exacts [hb e he, by rw [hb'] at he; cases he]).more (fun _ => id) t (.refl _), ss ▸ h.2⟩
theorem Logged.set (h : Logged cs s) (t : s.tags ⊆ s'.tags) (ss : s'.sessions = s.sessions) {b : OnlineRun G} (r : s'.runs = s.runs.set c b)
    (hb : ∀ e ∈ b.log, Fair cs s b.own.1 b.transcript e.1.step) : Logged cs s' :=
  h.put t ss (b' := { b with log := [] }) (fun _ hx => (List.mem_or_eq_of_mem_set (r ▸ hx)).imp_right .inl) hb rfl
theorem Logged.did : ∀ (x : List Ask) {s : State G}, Logged cs s → (∀ key A m, .spend key A m ∈ x → Starts cs key.keyNo a.transcript m) →
    Logged cs (x.foldl (State.did g a) s)
  | [], _, h, _ => h
  | x :: l, s, h, n => Logged.did l (by
      refine ⟨fun b hb e he => (h.1 b (did_runs g s a x ▸ hb) e he).more (fun _ => id) (by cases x <;> exact fun _ => id) (.refl _), ?_⟩
      cases x <;> first | exact h.2 | exact List.forall_mem_cons.2 ⟨n _ _ _ List.mem_cons_self, h.2⟩) fun _ _ _ m => n _ _ _ (List.mem_cons_of_mem _ m)
/-- What a program asks and sends next fits the phase. -/
def Fits {β : Type} (g : Oracles) (cs : List (Crowd G)) (s : State G) (a : OnlineRun G) (P : PostCommit G β) : Prop :=
  (∀ f k, P.head g = .send f k → Fair cs s a.own.1 a.transcript f.step) ∧ ∀ key A m, .spend key A m ∈ P.asks g → Starts cs key.keyNo a.transcript m
theorem Logged.ends (h : Logged cs s) (ha : s.runs[c]? = some a) {P} (hP : Fits g cs s a P) : Logged cs (s.ends g c a P).2 := by
  have h₁ : Logged cs (s.called g a P) := h.did _ hP.2
  have t := (grows_called (g := g) (s := s) (a := a) P).1
  have ha₁ : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  have own := h₁.1 a (List.mem_of_getElem? ha₁)
  unfold State.ends; dsimp only; split
  · rename_i f k e
    refine h₁.set (fun τ m => ?_) rfl rfl fun y hy => ?_
    · show τ ∈ if _ then _ else _
      split_ifs; exacts [List.mem_cons_of_mem _ m, m]
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [(hP.1 f k e).more (fun _ => id) t (.refl _), own y hy]
  · rename_i b e
    exact h₁.set (b := a.ready b) (fun _ => id) rfl ((List.modify_eq_set_getElem? ..).trans (by rw [ha₁]; rfl)) own
  · exact h₁
theorem Logged.briefly (h : Logged cs s) (ha : s.runs[c]? = some a) {P y} (hP : Fits g cs s a P) (hy : s.Briefly g c a P y) : Logged cs y.2 := by
  have h₁ : Logged cs (s.called g a P) := h.did _ hP.2
  have ha₁ : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  unfold State.Briefly at hy; split at hy
  · rename_i f k e
    obtain ⟨v, s', ⟨_, _, _, _, -, rfl⟩, rfl⟩ := hy
    refine h₁.set (fun _ => id) rfl rfl fun y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [(hP.1 f k e).more (fun _ => id) (grows_called (g := g) (s := s) (a := a) P).1 (.refl _), h₁.1 a (List.mem_of_getElem? ha₁) y hy]
  · exact hy ▸ h₁
theorem logged_enter (wide) {pad} (e : Entry G) (h : Logged cs s) : ∀ r ∈ (fixed g (State.enter (plainHooks wide pad) e s)).support, Logged cs r.2 := by
  intro r hr
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  refine hr ▸ Logged.ends (h.put (s' := s.add _) (b := e.run s u) (fun _ => id) rfl
    (fun x hx => (List.mem_append.1 hx).imp_right fun m => .inr (List.mem_singleton.1 m)) nofun rfl) (add_get ..) ⟨fun f k e' => ?_, fun key A m e' => ?_⟩
  · unfold Entry.flow at e'; split at e' <;> cases e' <;> exact .other
  · unfold Entry.flow at e'; split at e' <;> cases e'
theorem fits_brief {C : Crowd G} (hC : C ∈ cs) {S key K} (ht : C.t = .batch S key K) (na : a.own.1 = C.no) (u : C.Under a.transcript)
    (sh : C.Short a.transcript) : Fits g cs s a (C.brief g a.party a.transcript key) := by
  refine ⟨fun f k e tv τ st hτ => ?_, fun key' A m e => ?_⟩
  · obtain ⟨h3, h6, k', hd⟩ := (UpBrief.brief_cases (g := g) (C := C) (i := a.party) (d := a.transcript) (key := key)).2.resolve_left (by rw [e]; nofun)
    obtain ⟨rfl, -⟩ := PartySteps.send.inj (e.symm.trans hd)
    have lv (h : gvOf (C.live' g a.transcript key) (C.rep a.transcript 5).sum τ ≠ none) : τ ∈ C.ts a.transcript :=
      (UpBrief.live'_ts (g := g) (key := key) (by_contra fun n => h (by rw [gvOf, List.idxOf?_eq_none_iff.2 n]; rfl))).1
    unfold Crowd.briefSent at st
    obtain e | e | e | e : C.at a.transcript = 3 ∨ C.at a.transcript = 4 ∨ C.at a.transcript = 5 ∨ C.at a.transcript = 6 := by omega
    all_goals rw [e] at st; rcases st with st | st <;> cases st
    all_goals exact ⟨C, hC, na.symm, sh.1.1, _, .refl _, u, by omega, lv hτ, .inl sh.2⟩
  · unfold Crowd.brief at e
    rcases hn : C.at a.transcript with _ | _ | _ | _ | _ | _ | _ | n <;> rw [hn] at e
    iterate 3 cases e
    · change _ ∈ PartySteps.asks g (fastSigning ..) at e; rw [short_eq] at e
      cases List.mem_singleton.1 e; exact ⟨C, hC, S, _, K, ht, u, hn, rfl, rfl⟩
    · change _ ∈ _ :: PartySteps.asks g (if C.live' g a.transcript key ≠ [] then _ else _) at e
      split_ifs at e <;> simp [PartySteps.asks] at e
    all_goals cases e
theorem logged_answer (hG : G.Ok) (W : Well w g s ds) (wide) {pad} (fits : Pad.Fits g pad) (x : OnlineMove G) (h : Logged (w.crowds ds) s) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide pad) x s)).support, Logged (w.crowds ds) r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Logged (w.crowds ds) s') : ∀ r ∈ (fixed g (pure (y, s') : Box.X _)).support, Logged (w.crowds ds) r.2 :=
    fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  have goes {c a P} {s' : State G} (h : Logged (w.crowds ds) s') (ha : s'.runs[c]? = some a) (hP : Fits g (w.crowds ds) s' a P) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide pad) c P s')).support, Logged (w.crowds ds) r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.ends ha hP
  have opens {c : ℕ} {a : OnlineRun G} {pool ts b} {s' : State G} (ha : s.runs[c]? = some a) (e : s'.runs = s.runs.set c (a.left pool ts) ++ [b])
      (t : s'.tags = s.tags) (ss : s'.sessions = s.sessions) (hb : b.log = []) : Logged (w.crowds ds) s' :=
    h.put (t ▸ fun _ => id) ss (b := a.left pool ts) (fun x hx => (List.mem_append.1 (e ▸ hx)).elim
      (fun m => (List.mem_or_eq_of_mem_set m).imp_right .inl) fun m => .inr (.inr (List.mem_singleton.1 m))) (h.1 a (List.mem_of_getElem? ha)) hb
  cases x with
  | ora z => exact same h
  | look => exact same h
  | peek c r => rw [fixed_peek]; exact same h
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same h
    · rename_i a ha; split
      · rename_i pool hp
        split_ifs
        · refine goes (s' := s.waved c a pool ts msg) (opens ha rfl rfl rfl rfl) (waved_get ..) ⟨fun f k e => by cases e; exact .other, fun key A m e => ?_⟩
          cases List.mem_singleton.1 e
          obtain ⟨C, hC, F⟩ := W.tidy.runs a (List.mem_of_getElem? ha)
          obtain ⟨-, h2, -, S, key, K, ht, k, -⟩ := F.kept pool hp
          refine ⟨C, List.mem_of_getElem? hC, S, key, K, ht, F.under.1.cons _, (F.under.1.at_cons _).trans (by omega), by rw [k], ?_⟩
          have := F.under.1.rep_cons { request := (ts, msg) }
          rw [h2] at this
          exact (congrArg (·.request.2) this).symm
        · exact same h
      · exact same h
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same h
    · rename_i a ha; split
      · rename_i pool hp
        split_ifs with ho
        swap; · exact same h
        obtain ⟨C, hC, F⟩ := W.tidy.runs a (List.mem_of_getElem? ha)
        obtain ⟨-, h2, -, S, key, K, ht, k1, k2, k3, k4, -⟩ := F.kept pool hp
        obtain ⟨e, a3, sh⟩ := UpBrief.brief_open (i := a.party) (msg := msg) F.under.1 h2 k1 k2 k3 k4 ho.1.2.2.1
        exact fun r hr => (opens (s' := s.briefed c a pool ts msg) ha rfl rfl rfl rfl).briefly (briefed_get ..) (e ▸ fits_brief (a := a.short ts msg)
          (List.mem_of_getElem? hC) ht (W.tidy.no_eq hC).symm (F.under.1.cons _) ⟨⟨by rw [ht], a3.ge⟩, sh⟩) (briefly_of g wide fits (briefed_get ..) x _ r hr)
      · exact same h
  | fastNext c r x =>
    rw [answer_onward]; split
    swap; · exact same h
    rename_i a k ha hw
    obtain ⟨a', ha', C, hC, ⟨sh, S, key, K, ht, hd⟩, -⟩ := W.shorts.waits c k (pair_of_lookup hw)
    obtain rfl := Option.some.inj (ha.symm.trans ha')
    have u := (W.tidy.fine (W.tidy.at_no hC) (List.mem_of_getElem? ha) (W.tidy.no_eq hC).symm).under.1
    refine fun y hy => Logged.briefly (h.set (s' := s.onward c a r) (fun _ => id) rfl rfl fun e he => (h.1 a (List.mem_of_getElem? ha) e he).more
      (fun _ => id) (fun _ => id) (a.transcript.pre_cons r)) (onward_get ha r) ?_ (briefly_of g wide fits (onward_get ha r) x _ y hy)
    rw [UpBrief.brief_next u hd]
    exact fits_brief (a := a.on r) (List.mem_of_getElem? hC) ht (W.tidy.no_eq hC).symm (u.cons r) ⟨sh.1.of_pre (a.transcript.pre_cons r),
      (congrArg (·.fast) (Crowd.rep_pre (a.transcript.pre_cons r) sh.1.2 (by decide))).symm.trans sh.2⟩
  | next c y q =>
    rw [answer_next]; split
    · exact same h
    rename_i a ha
    have hm := List.mem_of_getElem? ha
    have took : Logged (w.crowds ds) (s.put c (a.took y)) := h.set (fun _ => id) rfl rfl
      fun e he => (h.1 a hm e he).more (fun _ => id) (fun _ => id) (a.transcript.pre_cons y)
    split
    · exact same h
    · exact same took
    rename_i P ht
    obtain ⟨C, hC, hC', hn, -⟩ := W.crowd hm
    rcases (truth G g s _ hG W.tidy a hm C hC).1 y q P ht with rfl | ⟨rfl, re⟩
    · exact goes took (put_get ha _) ⟨nofun, nofun⟩
    refine goes took (put_get ha _) ⟨fun f k e tv τ st hτ => ?_, fun key A m e => ?_⟩
    · have does := Crowd.does_fly e
      generalize (C.flow g a.party _).asks g = x at does
      cases does with
      | @wave7 S key K ht h7 =>
        rcases st with st | st <;> cases st
        refine ⟨C, List.mem_of_getElem? hC, hn.symm, by rw [ht], _, .refl _, re.under, h7.ge.trans' (by decide), live_ts (g := g) (key := key) ?_,
          .inr ⟨_, re.more fun _ => id⟩⟩
        by_contra lv
        exact hτ (by rw [gvOf]; erw [List.idxOf?_eq_none_iff.2 lv]; rfl)
      | _ => rcases st with st | st <;> cases st
    · have does := C.does g a.party ⟨a.transcript.task, y :: a.transcript.past⟩
      generalize (C.flow g a.party _).asks g = x at does e
      generalize (C.flow g a.party _).head g = p at does
      cases does with
      | @wave3 S key K ht h3 => cases List.mem_singleton.1 e; exact ⟨C, List.mem_of_getElem? hC, S, _, K, ht, re.under, h3, rfl, rfl⟩
      | fail h => cases h _ e
      | _ => simp at e
/-- A released attempt belongs to the signed phase of its session. -/
theorem phase_of (W : Well w g s ds) (h : Logged (w.crowds ds) s) {y} (hy : y ∈ s.sessions) {x} (r : Released s y.2.1 x) :
    ∃ C key, (w.crowds ds)[C.no]? = some C ∧ C.no = x.1 ∧ Begins C x.2 y.2.1 key ∧ s.Signed y.2.1 ∧ y.1 = key.keyNo ∧ y.2.2.1 = C.msg y.2.1 := by
  obtain ⟨C', hC', S, key, K, ht, u, h3, kn, m⟩ := h.2 y hy
  have hd : y.2.1.past.headD {} = C'.rep y.2.1 3 := by
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD, UpBrief.past_rep u (by omega), h3]
  obtain ⟨a, ha, e1, ta, sf, e, he, tv, v, st, hv⟩ : ∃ a ∈ s.runs, a.own.1 = x.1 ∧ a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧
      ∃ e ∈ a.log, ∃ tv v, (e.1.step = .accept tv ∨ e.1.step = .release tv) ∧ tv x.2 = some v := by
    obtain ⟨-, _, -, this⟩ := r; dsimp only at this; split_ifs at this
    · obtain ⟨_, _, _, -, _, -, ⟨a, ha, h1, h2, h3, e, he, tv, st, hv⟩, -⟩ := this
      exact ⟨a, ha, h1, h2, .trans ⟨[_, _, _], rfl⟩ h3, e, he, tv, _, .inr st, hv⟩
    · obtain ⟨_, ⟨a, ha, h1, h2, h3, e, he, tv, st, hv⟩, -⟩ := this; exact ⟨a, ha, h1, h2, h3, e, he, tv, _, .inl st, hv⟩
  obtain ⟨C, hC, no, hb, d, pre, ud, h4, hτ, kind⟩ := h.1 a ha e he tv x.2 st (by rw [hv]; nofun)
  have p : y.2.1.Pre a.transcript := ⟨sf.length_le, by rw [Transcript.upto, ← List.suffix_iff_eq_drop.1 sf, ta]⟩
  obtain ⟨-, rfl⟩ := W.tidy.crowd_eq (crowd_at hC) (crowd_at hC') (ud.of_pre pre) (u.of_pre p)
  have q : y.2.1 = d.upto (C.len + 3) := p.eq ((d.pre_upto _).trans pre) (by rw [u.length, Transcript.upto_size, ud.length]; omega)
  have e3 : C.rep y.2.1 3 = C.rep d 3 := Crowd.rep_pre (q ▸ d.pre_upto _) h3.ge (by decide)
  refine ⟨C, key, crowd_at hC, no.trans e1, ⟨u, h3, Crowd.ts_congr e3 ▸ hτ, S, K, ht⟩, fun j hj => ?_, kn, m⟩
  obtain ⟨-, _, -, this⟩ := r
  dsimp only at this
  rw [hd, e3] at this
  split_ifs at this with f
  · obtain ⟨r₁, r₂, r₃, dn, -⟩ := this
    have u₃ := ((u.cons r₁).cons r₂).cons r₃
    have a6 := (((u.cons r₁).cons r₂).at_cons r₃).trans (congrArg (· + 1) (((u.cons r₁).at_cons r₂).trans (congrArg (· + 1) (u.at_cons r₁))))
    have := UpBrief.done_upto W (crowd_at hC) (n := 3) (d := ⟨y.2.1.task, r₃ :: r₂ :: r₁ :: y.2.1.past⟩) dn u₃ (by decide) (by rw [a6]; omega) j hj
    rw [Transcript.upto, show (r₃ :: r₂ :: r₁ :: y.2.1.past).length - (C.len + 3) = 3 by
      have := u.length; simp only [List.length_cons]; omega] at this
    exact .inr this
  · obtain ⟨i, re⟩ := kind.resolve_left f
    exact .inl (q ▸ (W.tidy.wave_run (crowd_at hC) hb re h4 (sdiff_subset_sdiff C.t.keepers_old Subset.rfl (u.t ▸ hj))).1)
theorem counts (hG : G.Ok) (W : Well w g s ds) (h : Logged (w.crowds ds) s) : ¬ Miscounted s := by
  have T := W.tidy
  rintro (n | ⟨a, ha, b, hb, p, n, x, x1, x2, e⟩ | ⟨y, hy, y', hy', x, r, r', n⟩)
  · refine not_le.2 n ?_
    let F (b : OnlineRun G) : List (ℕ × ℕ) :=
      (w.crowds ds)[b.own.1]?.elim [] fun C => if C.t.IsSpender b.party ∧ C.Wave b.transcript then (C.ts b.transcript).map (b.own.1, ·) else []
    have len : (s.runs.flatMap F).length = (s.runs.map (spends (w.crowds ds))).sum := by
      rw [List.length_flatMap]; congr 2; funext b
      simp only [F, spends]; cases (w.crowds ds)[b.own.1]? with
      | none => rfl
      | some C => simp only [Option.elim]; split_ifs <;> simp
    refine (Set.encard_le_encard (t := ((s.runs.flatMap F).toFinset : Set (ℕ × ℕ))) ?_).trans ?_
    · rintro x ⟨y, hy, r⟩
      obtain ⟨C, key, hC, no, b, sg, -⟩ := phase_of W h hy r
      obtain ⟨S, K, ht⟩ := b.2.2.2
      obtain ⟨i, lead⟩ := min_of_nonempty (keepers_card hG (T.ok hC) ht).2.2.2
      obtain ⟨a, ha, e, na, -, wv, hτ⟩ := signed_run W hC b sg (mem_of_min lead)
      refine mem_coe.2 (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨a, ha, ?_⟩))
      simp only [F, na, hC, Option.elim, if_pos (And.intro (show C.t.IsSpender a.party from e ▸ lead) wv), List.mem_map]
      exact ⟨x.2, hτ, by rw [no]⟩
    · rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans (len.trans_le T.met.1)
  · obtain ⟨C, -, hC, na, -⟩ := W.crowd ha
    exact e (by rw [UpBrief.own_at W hC ha na x1 x2, UpBrief.own_at W hC hb (n ▸ na) x1 x2, p])
  obtain ⟨C, key, hC, no, b, sg, e1, e2⟩ := phase_of W h hy r
  obtain ⟨C', key', hC', no', b', sg', e1', e2'⟩ := phase_of W h hy' r'
  obtain rfl : C = C' := Option.some.inj (hC.symm.trans ((no'.trans no.symm) ▸ hC'))
  obtain ⟨_, _, ht⟩ := b.2.2.2; obtain ⟨_, _, ht'⟩ := b'.2.2.2
  cases ht.symm.trans ht'
  exact n (by rw [e1, e1', e2, e2', first_eq hG W hC b b' sg sg'])

variable {α : Type}
def beyond (_ : α) (s : State G) : Box.X Bool := pure (decide (Miscounted s))
theorem left_zero (hG : G.Ok) (A : Prog (Move G) Move.Reply α) :
    worth Task.plan (leftMode g) (fun o z => paid g beyond o z) A (GameState.init.2, false) = 0 := by
  have kept := kept_holds G g hG
  let Inv (z : World G × State G × Bool) : Prop := z.2.2 = true ∨ z.2.2 = false ∧ ∃ ds, Well z.1 g z.2.1 ds ∧ Logged (z.1.crowds ds) z.2.1
  have enter {w₁ : World G} {s b e} (i : b = true ∨ b = false ∧ ∃ ds a κ I, e = w₁.entryAt I a κ ∧ Ready w₁ g s ds a κ I ∧
      Logged (w₁.crowds ds) s) :
      ∀ r ∈ ((later G g).enter e (s, b)).support, Inv (w₁, r.2) := fun r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact i.imp_right fun ⟨h, ds, a, κ, I, e, R, L⟩ => ⟨h, ds, (kept.2 w₁ _ ds R.well).2.2.1 a κ I _ _ R _ (e ▸ hy), logged_enter _ _ L y hy⟩
  have stays (x : Move G) (z) (i : Inv z) : ∀ r ∈ (step Task.plan (leftMode g) x z).support, Inv r.2 := by
    intro r hr
    obtain ⟨w, s, b⟩ := z
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 ((parts G).1 _ (leftMode g) x w (s, b) ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩ ▸ hr)
    cases y with
    | said r w₁ =>
      cases (PMF.mem_support_pure_iff ..).1 hr
      refine i.imp_right fun ⟨h, ds, W, L⟩ => ?_
      have fr := (fronts_holds G w s.takes x hG W.sane).2 _ hy
      exact ⟨h, ds, (kept.2 w s ds W).1 w₁ fr.1 fr.2.1, crowds_congr fr.2.1.passed ▸ L⟩
    | late y f =>
      obtain ⟨r, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      exact i.imp_right fun ⟨h, ds, W, L⟩ => ⟨h, ds, (kept.2 w s ds W).2.2.2 y _ _ (fits_padded g) _ hy', logged_answer hG W _ (fits_padded g) y L _ hy'⟩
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
            have := Gap.first_cases (g := g) World.ideal w₁ a κ I _ _ ((PMF.mem_support_map_iff ..).2 ⟨_, hy, rfl⟩)
            cases e; split_ifs at this
            exacts [congrArg Prod.snd this.1, this]
      obtain ⟨I, ps⟩ := (fronts_holds G w s.takes x hG W.sane).2 _ hy
      have R := (kept.2 w s ds W).2.1 w₁ a κ I ps
      have L₁ : Logged (w₁.crowds ds) s := crowds_congr ps.grows.passed ▸ L
      simp only [MoveOutcome.rest, ps.run.2.2, Option.elim, ps.grows.passed] at hr
      obtain ⟨⟨w₂, s₂, b₂⟩, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨r, h3, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
      refine enter ?_ r h3
      split_ifs at R h1 with c
      · cases (PMF.mem_support_pure_iff ..).1 h1
        exact .inr ⟨rfl, ds, a, κ, I, rfl, R, L₁⟩
      obtain ⟨⟨v, z⟩, hy', e⟩ := (PMF.mem_support_map_iff ..).1 h1
      have st := Gap.first_cases (g := g) World.ideal w₁ a κ I _ _ ((PMF.mem_support_map_iff ..).2 ⟨_, hy', rfl⟩)
      cases e
      by_cases sd : w₁.Sound Task.plan a.transcript
      swap; · rw [if_neg sd] at st; exact .inl st
      rw [if_pos sd] at st
      cases st.1
      have sane := ps.sane; rw [if_neg c] at sane
      have ix := (firsts_holds G w₁ ds a κ I s hG sane (by
        unfold World.Owes; rw [ps.grows.passed]; exact List.Forall₂.imp (fun D y h => ⟨h.1, ps.grows.pays D h.2⟩) W.owes) ps.run.1 ps.run.2.1 ps.run.2.2).2.2.1
      obtain ⟨aim, -, π, e⟩ := st.2 ix
      have R' := R sd aim π 0
      rw [show (fun j => Pi.single .wideMask ((0 : Party G → Vals) j) : Party G → OutputShares) = 0 from funext fun _ => Pi.single_zero _, add_zero] at R'
      have e' : w₁.with I v = w₁.with I (w₁.added a κ aim π) := e
      refine .inr ⟨rfl, _, a, κ, I, rfl, e' ▸ R', L₁.more ?_⟩
      rw [show World.crowds _ _ = (w₁.with I v).crowds (ds ++ [w₁.due a κ s]) from rfl, crowds_with (ps.grows.passed ▸ W.owes.length)]
      exact List.subset_append_left ..
  suffices k : ∀ z, Inv z → Hop.val (step Task.plan (leftMode g)) (fun o z => paid g beyond o z.2) A z = 0 from
    k _ (.inr ⟨rfl, [], kept.1, nofun, nofun⟩)
  induction A with
  | ret o =>
    rintro ⟨w, s, b⟩ i
    refine (val_ret ..).trans ?_
    rcases i with (rfl : b = true) | ⟨(rfl : b = false), ds, W, L⟩
    · rfl
    · simp only [paid, beyond, decide_eq_false (counts hG W L)]
      simp [PMF.pure_apply]
  | draw q k ih => exact fun z i => (val_draw ..).trans (le_zero_iff.1 (Up.mean_le _ fun b _ => (ih b z i).le))
  | ask x k ih => exact fun z i => (val_ask ..).trans (le_zero_iff.1 (Up.mean_le _ fun r hr => (ih r.1 r.2 (stays x z i r hr)).le))
theorem bounded : Bounded := by
  intro G α A ok
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := ((G.maxRuns : ℝ≥0∞) / 2 ^ 335 + G.maxRuns / 2 ^ 169) + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game beyond).play A) true ≤ 0 * fixed g (pure false : Box.X Bool) true + fixed g (pure false : Box.X Bool) true + d := by
    rw [ends]
    refine (earlyOpenings G _ (later G g) (paid g beyond) (A ()) _ ok (later_ok g _)).trans (add_le_add ?_ le_add_self)
    exact (left_zero ok _).le.trans (by simp)
  have l := lazy_le Ora.law _ _ _ _ d fix
  have lf : lazy Ora.law (pure false : Box.X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : Box.X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, mul_zero, add_zero, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)⟩,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  change (game beyond).chance A ≤ _
  rw [chance_eq]
  exact (ENNReal.toReal_mono dt l).trans (terms_le G.maxRuns)
end MoulinHelped.Strong
