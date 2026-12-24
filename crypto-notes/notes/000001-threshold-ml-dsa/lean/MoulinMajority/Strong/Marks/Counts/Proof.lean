import MoulinMajority.Strong.Marks.Counts.Statement
import MoulinMajority.Strong.Marks.Proof.Forms
import MoulinMajority.Proof.CleanBoundOnBytes
/-! # A released attempt excuses one mark -/
open Common Common.Hop Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong.Marks
open Classical Finset Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (Ora)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s' : State G} {ds : List (Due G)} {cs cs' : List (Crowd G)} {a : OnlineRun G} {c : ℕ}

/-- A step that shows shares of the commitments or of b was taken at its place in the run's own phase. -/
def Fair (g : Oracles) (cs : List (Crowd G)) (s : State G) (no : ℕ) (past : List (Broadcast G)) (x : Step) : Prop :=
  (∀ A part, x = .w A part → ∃ C ∈ cs, ∃ S key K j d, C.no = no ∧ C.t = .batch S key K ∧ s.Reached C j d ∧ C.at d = 4 ∧ d.past <:+ past ∧
    A = g (.a key.rho) ∧ part = (C.pool g key).on (C.ts d)) ∧
  ∀ tv τ, x = .accept tv → tv τ ≠ none → ∃ C ∈ cs, ∃ j d, C.no = no ∧ s.Reached C j d ∧ C.at d = 7 ∧ d.past <:+ past ∧ τ ∈ C.ts d
def Logged (g : Oracles) (cs : List (Crowd G)) (s : State G) : Prop :=
  (∀ a ∈ s.runs, ∀ e ∈ a.log, Fair g cs s a.own.1 a.transcript.past e.1.step) ∧ ∀ y ∈ s.sessions, ∃ C ∈ cs, C.Under y.2.1 ∧ C.at y.2.1 = 3
theorem Fair.more {no p p' x} (h : Fair g cs s no p x) (m : cs ⊆ cs') (t : s.tags ⊆ s'.tags) (l : p <:+ p') : Fair g cs' s' no p' x :=
  ⟨fun A part e => let ⟨C, hC, S, key, K, j, d, a, b, c, u, v, r⟩ := h.1 A part e; ⟨C, m hC, S, key, K, j, d, a, b, c.more t, u, v.trans l, r⟩,
    fun tv τ e n => let ⟨C, hC, j, d, a, b, c, u, r⟩ := h.2 tv τ e n; ⟨C, m hC, j, d, a, b.more t, c, u.trans l, r⟩⟩
theorem Logged.more (h : Logged g cs s) (m : cs ⊆ cs') : Logged g cs' s :=
  ⟨fun a ha e he => (h.1 a ha e he).more m (fun _ => id) List.suffix_rfl, fun y hy => let ⟨C, hC, r⟩ := h.2 y hy; ⟨C, m hC, r⟩⟩
theorem Logged.put (h : Logged g cs s) (t : s.tags ⊆ s'.tags) {b : OnlineRun G} (r : ∀ x ∈ s'.runs, x ∈ s.runs ∨ x = b)
    (hb : ∀ e ∈ b.log, Fair g cs s b.own.1 b.transcript.past e.1.step) (y : ∀ y ∈ s'.sessions, ∃ C ∈ cs, C.Under y.2.1 ∧ C.at y.2.1 = 3) :
    Logged g cs s' := ⟨fun x hx e he =>
  ((r x hx).elim (fun m => h.1 x m e he) fun q => by subst q; exact hb e he).more (fun _ => id) t List.suffix_rfl, y⟩
theorem did_sessions : ∀ (x : List Ask) (s : State G), ∀ y ∈ (x.foldl (State.did g a) s).sessions,
    y ∈ s.sessions ∨ y.2.1 = a.transcript ∧ ∃ key A m, .spend key A m ∈ x
  | [], _, _, h => .inl h
  | x :: l, s, y, h => by
    rcases did_sessions l _ y h with h | ⟨e, key, A, m, h⟩
    · cases x <;> first | exact .inl h | skip
      rcases List.mem_cons.1 h with rfl | h
      exacts [.inr ⟨rfl, _, _, _, List.mem_cons_self⟩, .inl h]
    · exact .inr ⟨e, key, A, m, List.mem_cons_of_mem _ h⟩
theorem Logged.ends (h : Logged g cs s) (ha : s.runs[c]? = some a) {P}
    (hP : ∀ f k, P.head g = .send f k → Fair g cs s a.own.1 a.transcript.past f.step)
    (hS : ∀ key A m, .spend key A m ∈ P.asks g → ∃ C ∈ cs, C.Under a.transcript ∧ C.at a.transcript = 3) : Logged g cs (s.ends g c a P).2 := by
  have t := (grows_ends (g := g) ha P).1
  have r := called_runs g s a P
  have own := h.1 a (List.mem_of_getElem? ha)
  have ses : ∀ y ∈ (s.called g a P).sessions, ∃ C ∈ cs, C.Under y.2.1 ∧ C.at y.2.1 = 3 := fun y hy =>
    (did_sessions _ _ y hy).elim (h.2 y) fun ⟨e, key, A, m, x⟩ => e ▸ hS key A m x
  revert t
  unfold State.ends; dsimp only; split
  · rename_i f k e
    refine fun t => h.put t (b := (a.send f (f.body a.own.2) k (s.called g a P).tags).1) (fun x hx => ?_) (fun y hy => ?_) ses
    · exact (List.mem_or_eq_of_mem_set hx).imp_left (r ▸ id)
    · rcases List.mem_cons.1 hy with rfl | hy
      exacts [hP f k e, own y hy]
  · rename_i b e
    refine fun t => h.put t (b := { a with result := b }) (fun x hx => ?_) own ses
    dsimp only at hx; rw [List.modify_eq_set_getElem?, r, ha] at hx
    exact List.mem_or_eq_of_mem_set hx
  · exact fun t => h.put t (b := a) (fun x hx => .inl (r ▸ hx)) own ses
theorem Fair.other {no p} : Fair g cs s no p .other := ⟨fun _ _ => nofun, fun _ _ => nofun⟩
theorem logged_enter (wide) (e : Entry G) (h : Logged g cs s) : ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, Logged g cs r.2 := by
  intro r hr
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  refine hr ▸ Logged.ends (h.put (s' := s.add _) (fun _ => id) (fun x hx => (List.mem_append.1 hx).imp_right List.mem_singleton.1)
    (fun _ h => (List.not_mem_nil h).elim) h.2) (add_get ..) (fun f k e' => ?_) fun key A m e' => ?_
  · unfold Entry.flow at e'; split at e' <;> cases e' <;> exact .other
  · unfold Entry.flow at e'; split at e' <;> cases e'
theorem logged_answer (hG : G.Ok) (W : Well w g s ds) (wide) (x : OnlineMove G) (h : Logged g (w.crowds ds) s) :
    ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, Logged g (w.crowds ds) r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Logged g (w.crowds ds) s') :
      ∀ r ∈ (fixed g (pure (y, s') : Box.X _)).support, Logged g (w.crowds ds) r.2 := fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  have goes {c a P} {s' : State G} (h : Logged g (w.crowds ds) s') (ha : s'.runs[c]? = some a)
      (hP : ∀ f k, P.head g = .send f k → Fair g (w.crowds ds) s' a.own.1 a.transcript.past f.step)
      (hS : ∀ key A m, .spend key A m ∈ P.asks g → ∃ C ∈ w.crowds ds, C.Under a.transcript ∧ C.at a.transcript = 3) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c P s')).support, Logged g (w.crowds ds) r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.ends ha hP hS
  cases x with
  | ora z => exact same h
  | look => exact same h
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same h
    · rename_i a ha; split
      · rename_i pool hp
        split_ifs with o
        · have hm := List.mem_of_getElem? ha
          refine goes ⟨fun x hx e he => ?_, h.2⟩ (waved_get ..) (fun f k e => by cases e; exact .other) fun _ _ _ _ => ?_
          · rcases List.mem_append.1 hx with hx | hx
            · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
              exacts [(h.1 x hx e he).more (fun _ => id) (fun _ => id) List.suffix_rfl, (h.1 a hm e he).more (fun _ => id) (fun _ => id) List.suffix_rfl]
            · cases List.mem_singleton.1 hx; cases he
          · obtain ⟨C, hC, -⟩ := W.crowd hm
            obtain ⟨-, re, h3, -⟩ := (truth G g s _ hG W.tidy a hm C hC).2 pool ts msg hp o.1 o.2.1 o.2.2.1
            exact ⟨C, List.mem_of_getElem? hC, re.under, h3⟩
        · exact same h
      · exact same h
  | next c y q =>
    rw [answer_next]; split
    · exact same h
    rename_i a ha
    have hm := List.mem_of_getElem? ha
    have took : Logged g (w.crowds ds) (s.put c (a.took y)) := h.put (fun _ => id) (fun x hx => List.mem_or_eq_of_mem_set hx)
      (fun e he => (h.1 a hm e he).more (fun _ => id) (fun _ => id) (List.suffix_cons ..)) h.2
    split
    · exact same h
    · exact same took
    rename_i P ht
    obtain ⟨C, hC, hC', hn, -⟩ := W.crowd hm
    have mem := List.mem_of_getElem? hC
    rcases (truth G g s _ hG W.tidy a hm C hC).1 y q P ht with rfl | ⟨rfl, re⟩
    · exact goes took (put_get ha _) nofun nofun
    refine goes took (put_get ha _) (fun f k e => ?_) fun key A m e => ⟨C, mem, re.under, ?_⟩
    · have does := Crowd.does_fly e
      generalize (C.flow g a.party _).asks g = x at does
      cases does with
      | @wave4 S key K ht h4 =>
        exact ⟨fun _ _ st => by cases st; exact ⟨C, mem, S, key, K, _, _, hn.symm, ht, re.more fun _ => id, h4, List.suffix_rfl, rfl, rfl⟩,
          fun _ _ => nofun⟩
      | @wave7 S key K ht h7 =>
        refine ⟨fun _ _ => nofun, fun tv τ st hτ => ?_⟩
        cases st
        refine ⟨C, mem, _, _, hn.symm, re.more fun _ => id, h7, List.suffix_rfl, live_ts (g := g) (key := key) ?_⟩
        by_contra lv
        exact hτ (by rw [gvOf, List.idxOf?_eq_none_iff.2 lv]; rfl)
      | _ => exact ⟨fun _ _ => nofun, fun _ _ => nofun⟩
    · have does := C.does g a.party ⟨a.transcript.task, y :: a.transcript.past⟩
      generalize (C.flow g a.party _).asks g = x at does e
      generalize (C.flow g a.party _).head g = z at does
      cases does with
      | wave3 _ h => exact h
      | fail h => cases h _ e
      | _ => simp at e
theorem pre_of {d d' : Transcript G} (t : d'.task = d.task) (h : d.past <:+ d'.past) : d.Pre d' := by
  refine ⟨h.length_le, ?_⟩
  obtain ⟨l, e⟩ := h
  rw [Transcript.upto, t, ← e, List.length_append, Nat.add_sub_cancel, List.drop_left]
/-- A pick behind an excused mark is the pick on the true commitment of its phase. -/
theorem pick_of (T : s.Tidy g cs) (L : Logged g cs s) {mu y τ p} (hy : y ∈ s.sessions) (m : (a, τ, p) ∈ picksAt g s mu)
    (t : a.transcript.task = y.2.1.task) (x : y.2.1.past <:+ a.transcript.past) (r : Released s y.2.1 (a.own.1, τ)) :
    ∃ C S key K j d, cs[a.own.1]? = some C ∧ C.t = .batch S key K ∧ s.Reached C j d ∧ C.at d = 4 ∧ τ ∈ C.ts d ∧ p = Up.Table.pick g C.t.row
      (g (.a key.rho)) mu (enc' 14 (imageOf (g (.a key.rho)) (fun k => (C.tot (.nonce τ) k).2) + (C.pool g key).on (C.ts d) τ)) := by
  obtain ⟨⟨a', A, part, τ'⟩, ho, e⟩ := List.mem_map.1 m
  cases e
  obtain ⟨b, ha, ho⟩ := List.mem_flatMap.1 ho
  obtain ⟨f, hf, ho⟩ := List.mem_flatMap.1 ho
  split at ho
  swap; · cases ho
  rename_i st
  obtain ⟨_, -, ⟨⟩⟩ := List.mem_map.1 ho
  obtain ⟨C, hC, S, key, K, j, d, no, ht, re, h4, sf, rfl, rfl⟩ := (L.1 _ ha f hf).1 _ _ st
  obtain ⟨n, hC'⟩ := List.mem_iff_getElem?.1 hC
  replace hC' := T.at_no hC'
  have F := T.fine hC' ha no.symm
  obtain ⟨C₁, h₁, u₁, a3⟩ := L.2 y hy
  obtain ⟨n₁, h₁⟩ := List.mem_iff_getElem?.1 h₁
  obtain ⟨-, rfl⟩ := T.crowd_eq h₁ hC' (u₁.of_pre (pre_of t x)) F.under.1
  have one {e e' : Transcript G} (l : 3 ≤ C₁.at e) (p : e.Pre e') (q : y.2.1.Pre e') : C₁.ts e = C₁.ts y.2.1 :=
    Crowd.ts_congr ((Crowd.rep_pre p l (by omega)).trans (Crowd.rep_pre q a3.ge (by omega)).symm)
  obtain ⟨b, hb, nb, tb, sb, e, he, tv, v, sv, hv, -⟩ := r
  obtain ⟨C₂, h₂, j₂, d₂, no₂, re₂, h7, sf₂, hτ⟩ := (L.1 b hb e he).2 tv _ sv (by rw [hv]; nofun)
  obtain ⟨n₂, h₂⟩ := List.mem_iff_getElem?.1 h₂
  obtain rfl : C₂ = C₁ := Option.some.inj ((T.at_no h₂).symm.trans ((no₂.trans (nb.trans no.symm)) ▸ hC'))
  rw [one (by omega) (pre_of (tb.trans (u₁.t.trans re₂.under.t.symm)) sf₂) (pre_of tb sb),
    ← one (e := d) (by omega) (pre_of (F.under.1.t.trans re.under.t.symm) sf) (pre_of t x)] at hτ
  refine ⟨C₂, S, key, K, j, d, no ▸ hC', ht, re, h4, hτ, ?_⟩
  dsimp only
  rw [secrets_eq T hC (fun i hi => let ⟨_, b, hb, p, q, _⟩ := T.wave_run hC' (by rw [ht]) re h4.ge hi; ⟨b, hb, p, q⟩) no.symm F.under.1.t
    (x := .nonce _) nofun, F.under.1.t]
theorem beats_of (hG : G.Ok) (T : s.Tidy g cs) (L : Logged g cs s) {keyNo m mu} {l : List Sig} (nd : l.Nodup)
    (more : releases false s keyNo m mu < l.length) : Beats (Excused false s keyNo m mu (picksAt g s mu)) l := by
  refine ⟨nd, by_contra fun c => more.not_ge ?_⟩
  simp only [not_or, not_exists, not_and, not_not] at c
  have : Nonempty (OnlineRun G × ℕ) := by
    rcases l with _ | ⟨σ, l⟩
    · exact absurd more (by simp)
    · obtain ⟨-, -, -, -, -, a, τ, -⟩ := c.1 σ List.mem_cons_self; exact ⟨a, τ⟩
  have ex : ∀ σ ∈ l, ∃ x : OnlineRun G × ℕ, ∃ y ∈ s.sessions, y.1 = keyNo ∧ y.2.2.1 = m ∧ s.Signed y.2.1 ∧ ∃ p, (x.1, x.2, some p) ∈ picksAt g s mu ∧
      p.ct = σ.ct ∧ x.1.transcript.task = y.2.1.task ∧ y.2.1.past <:+ x.1.transcript.past ∧ Released s y.2.1 (x.1.own.1, x.2) := fun σ h =>
    let ⟨y, hy, e1, e2, e3, a, τ, p, r⟩ := c.1 σ h; ⟨(a, τ), y, hy, e1, e2, e3, p, r⟩
  choose! x hx using ex
  rw [← List.toFinset_card_of_nodup nd, ← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard_of_injOn (f := fun σ => ((x σ).1.own.1, (x σ).2)) (fun σ h => ?_) fun σ h σ' h' e => ?_
  · obtain ⟨y, hy, e1, e2, e3, p, -, -, -, -, r⟩ := hx σ (List.mem_toFinset.1 h)
    exact ⟨y, hy, e1, e2, e3, r⟩
  replace h := List.mem_toFinset.1 h; replace h' := List.mem_toFinset.1 h'
  obtain ⟨y, hy, -, -, -, p, m1, c1, t1, s1, r1⟩ := hx σ h
  obtain ⟨y', hy', -, -, -, p', m2, c2, t2, s2, r2⟩ := hx σ' h'
  obtain ⟨C, S, key, K, j, d, hC, ht, re, h4, hτ, q⟩ := pick_of T L hy m1 t1 s1 r1
  obtain ⟨C', S', key', K', j', d', hC', ht', re', h4', hτ', q'⟩ := pick_of T L hy' m2 t2 s2 r2
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  cases (e1 ▸ hC : cs[(x σ').1.own.1]? = some C).symm.trans hC'
  cases ht.symm.trans ht'
  rw [← e2] at hτ' q'
  rw [Crowd.ts_congr (T.same_wave hG (T.at_no hC) (by rw [ht]) re re' h4.ge h4'.ge hτ hτ'), ← q'] at q
  cases q
  exact by_contra fun ne => c.2 σ h σ' h' ne (c1.symm.trans c2)

theorem fixed_both (o : ℕ × Many) (s : State G) : ∃ a b : Bool, fixed g (Strong.wins false o s) = .pure a ∧ fixed g (wins false o s) = .pure b ∧
    ∀ cs, G.Ok → s.Tidy g cs → Logged g cs s → a = true → b = true := by
  have e (y : Bytes) : fixed g (hash y) = .pure (g (.h y)) := rfl
  simp only [Strong.wins, wins]
  cases s.stored[o.1]? with
  | none => exact ⟨false, false, rfl, rfl, fun _ _ _ _ => id⟩
  | some x =>
    simp only [Option.elim, Up.fixed_bind, Up.fixed_call, PMF.pure_bind, fixed_outnumber e, fixed_mapM (fixed_accepts e _ _), fixed_mu e,
      fixed_picks, Up.fixed_pure, List.forall_mem_map]
    refine ⟨_, _, rfl, rfl, fun cs hG T L h => ?_⟩
    obtain ⟨ok, nd, more⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨ok, beats_of hG T L nd more⟩
theorem beyond_zero (hG : G.Ok) (T : s.Tidy g cs) (L : Logged g cs s) (o) : paid g beyond o (s, false) = 0 := by
  obtain ⟨a, b, ea, eb, h⟩ := fixed_both (g := g) o s
  simp only [paid, beyond, Up.fixed_bind, ea, eb, PMF.pure_bind, Up.fixed_pure, Bool.false_eq_true, if_false]
  cases a
  · simp [PMF.pure_apply]
  · simp [h cs hG T L rfl, PMF.pure_apply]
theorem twice_zero (hG : G.Ok) (T : s.Tidy g cs) (L : Logged g cs s) (o) : paid g twice o (s, false) = 0 := by
  simp only [paid, twice, Bool.false_eq_true, if_false, Up.fixed_map, fixed_picks, PMF.pure_map]
  rw [decide_eq_false, PMF.pure_apply, if_neg (by decide)]
  rintro ⟨x, ⟨a, τ, p⟩, m1, ⟨a', τ', p'⟩, m2, ⟨rfl, y, hy, t1, s1, r1⟩, ⟨e, y', hy', t2, s2, r2⟩, ne⟩
  obtain ⟨C, S, key, K, j, d, hC, ht, re, h4, hτ, q⟩ := pick_of T L hy m1 t1 s1 r1
  obtain ⟨C', S', key', K', j', d', hC', ht', re', h4', hτ', q'⟩ := pick_of T L hy' m2 t2 s2 (e ▸ r2)
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  dsimp only at e1 e2 ne
  cases (e1 ▸ hC' : cs[a.own.1]? = some C').symm.trans hC
  cases ht.symm.trans ht'
  subst e2
  rw [Crowd.ts_congr (T.same_wave hG (T.at_no hC) (by rw [ht]) re re' h4.ge h4'.ge hτ hτ'), ← q'] at q
  exact ne q
section
variable {α : Type} {last : α → State G → Box.X Bool}
  (zero : ∀ {g : Oracles} {s : State G} {cs}, s.Tidy g cs → Logged g cs s → ∀ o, paid g last o (s, false) = 0)
include zero
theorem mid_zero (hG : G.Ok) (A : Prog (Move G) Move.Reply α) :
    worth Task.plan (midMode g) (fun o z => paid g last o z) A (GameState.init.2, false) = 0 := by
  have kept := kept_holds G g hG
  let Inv (z : World G × State G × Bool) : Prop := z.2.2 = true ∨ z.2.2 = false ∧ ∃ ds, Well z.1 g z.2.1 ds ∧ Logged g (z.1.crowds ds) z.2.1
  have enter {w₁ : World G} {s b e} (i : b = true ∨ b = false ∧ ∃ ds a κ I, e = w₁.entryAt I a κ ∧ Ready w₁ g s ds a κ I ∧ Logged g (w₁.crowds ds) s) :
      ∀ r ∈ ((laterOn G g midWide).enter e (s, b)).support, Inv (w₁, r.2) := fun r hr => by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact i.imp_right fun ⟨h, ds, a, κ, I, e, R, L⟩ => ⟨h, ds, (kept.2 w₁ _ ds R.well).2.2.1 a κ I _ R _ (e ▸ hy), logged_enter _ _ L y hy⟩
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
      exact i.imp_right fun ⟨h, ds, W, L⟩ => ⟨h, ds, (kept.2 w s ds W).2.2.2 y _ _ hy', logged_answer hG W _ y L _ hy'⟩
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
      have L₁ : Logged g (w₁.crowds ds) s := crowds_congr ps.grows.passed ▸ L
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
      exact .inr ⟨rfl, _, a, κ, I, rfl, R sd aim π _, L₁.more (by
        rw [crowds_with (ps.grows.passed ▸ W.owes.length)]; exact List.subset_append_left ..)⟩
  suffices k : ∀ z, Inv z → Hop.val (step Task.plan (midMode g)) (fun o z => paid g last o z.2) A z = 0 from
    k _ (.inr ⟨rfl, [], kept.1, nofun, nofun⟩)
  induction A with
  | ret o =>
    rintro ⟨w, s, b⟩ i
    refine (val_ret ..).trans ?_
    rcases i with (rfl : b = true) | ⟨(rfl : b = false), ds, W, L⟩
    · rfl
    · exact zero W.tidy L o
  | draw q k ih => exact fun z i => (val_draw ..).trans (le_zero_iff.1 (Up.mean_le _ fun b _ => (ih b z i).le))
  | ask x k ih => exact fun z i => (val_ask ..).trans (le_zero_iff.1 (Up.mean_le _ fun r hr => (ih r.1 r.2 (stays x z i r hr)).le))
theorem never_le (ok : G.Ok) (A : Adversary G α) : (game last).chance A ≤ G.maxRuns / 2 ^ 329 := by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  set d : ℝ≥0∞ := (G.maxRuns : ℝ≥0∞) / 2 ^ 690 + G.maxRuns * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) with hd
  have fix (g : Oracles) : fixed g ((game last).play A) true ≤ 0 * fixed g (pure false : Box.X Bool) true + fixed g (pure false : Box.X Bool) true + d := by
    rw [ends]
    refine (earlyOpenings G _ (later G g) (paid g last) (A ()) _ ok (later_ok g _)).trans (add_le_add ?_ le_add_self)
    refine ((wides_of keeps planned G _ g _ _ _ ok).trans (mul_le_mul_right ((Round.sums_of keeps planned passed G _ g _ _ _ ok).trans
      (mul_le_mul_right (mid_zero zero ok _).le _)) _)).trans (by simp)
  have l := lazy_le Ora.law _ _ _ _ d fix
  have lf : lazy Ora.law (pure false : Box.X Bool) (fun _ => none) true = 0 := by
    rw [show (pure false : Box.X Bool) = .ret false from rfl, lazy_ret, PMF.pure_apply, if_neg (by decide)]
  rw [lf, mul_zero, add_zero, zero_add] at l
  have dt : d ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity),
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  rw [chance_eq]
  exact (ENNReal.toReal_mono dt l).trans (terms_le G.maxRuns)
end
theorem beyond_le (ok : G.Ok) (A : Adversary G (ℕ × Many)) : (game beyond).chance A ≤ G.maxRuns / 2 ^ 329 := never_le (beyond_zero ok) ok A
theorem twice_le (ok : G.Ok) (A : Adversary G Bytes) : (game twice).chance A ≤ G.maxRuns / 2 ^ 329 := never_le (twice_zero ok) ok A
theorem on_bytes : JointOnBytes := fun G k A n M ok hA hM =>
  ⟨_, beyond_le ok.1 (reduced (k := k) A), (ManyKeys.linked G k _ _ ok).2.1 A n M hA hM⟩
theorem counts : ImpliesCount := fun G A ok => by
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have split (g : Oracles) (o) (s : State G) : fixed g (Strong.wins false o s) true ≤ fixed g (wins false o s) true + fixed g (beyond o s) true := by
    obtain ⟨a, b, ea, eb, -⟩ := fixed_both (g := g) o s
    simp only [beyond, Up.fixed_bind, ea, eb, PMF.pure_bind, Up.fixed_pure]
    cases a <;> cases b <;> simp [PMF.pure_apply]
  have k : (game (Strong.wins false)).chance A ≤ (game (wins false)).chance A + (game beyond).chance A :=
    last_le'' (P := fun _ => True) (E := fun _ => True) _ (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
      (fun g o z _ _ => split g o z.2) fun _ => tidy_any' _
  exact k.trans (add_le_add le_rfl (beyond_le ok A))
end MoulinMajority.Strong.Marks
