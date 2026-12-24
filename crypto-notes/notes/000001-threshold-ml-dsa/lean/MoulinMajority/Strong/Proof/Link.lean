import MoulinMajority.Strong.Statement
import MoulinMajority.Strong.Proof.Book
import MoulinMajority.Proof.Simulation.All
/-! # Each release of the ideal signer is a release in the protocol -/
open Common Moulin.Proof
noncomputable section
namespace MoulinMajority.Strong
open Classical Finset Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (Ora KeyState Attempt)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open scoped ENNReal
variable {G : Setup} {α : Type}

/-! ## Runs only go on -/
def Later (a a' : OnlineRun G) : Prop := a'.party = a.party ∧ a'.own.1 = a.own.1 ∧ a'.transcript.task = a.transcript.task ∧
  a.transcript.past <:+ a'.transcript.past ∧ a.log ⊆ a'.log
def Grows (s s' : State G) : Prop := s.tags ⊆ s'.tags ∧ s.sessions ⊆ s'.sessions ∧ ∀ a ∈ s.runs, ∃ a' ∈ s'.runs, Later a a'
variable {g : Oracles} {s s' s'' : State G} {a a' : OnlineRun G} {c : ℕ}
theorem Later.refl (a : OnlineRun G) : Later a a := ⟨rfl, rfl, rfl, List.suffix_rfl, fun _ => id⟩
theorem Grows.refl (s : State G) : Grows s s := ⟨fun _ => id, fun _ => id, fun a h => ⟨a, h, .refl a⟩⟩
theorem Grows.trans (h : Grows s s') (h' : Grows s' s'') : Grows s s'' := ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2.1 h'.2.1, fun a ha =>
  let ⟨b, hb, x⟩ := h.2.2 a ha; let ⟨e, he, y⟩ := h'.2.2 b hb
  ⟨e, he, y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, x.2.2.2.1.trans y.2.2.2.1, List.Subset.trans x.2.2.2.2 y.2.2.2.2⟩⟩
theorem later_set {x : List (OnlineRun G)} (h : x[c]? = some a) (l : Later a a') : ∀ b ∈ x, ∃ b' ∈ x.set c a', Later b b' := fun b hb => by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  by_cases e : c = n
  · subst e; cases h.symm.trans hn
    exact ⟨a', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1), l⟩
  · exact ⟨b, List.mem_of_getElem? ((List.getElem?_set_ne e).trans hn), .refl b⟩
theorem grows_ends (h : s.runs[c]? = some a) (P) : Grows s (s.ends g c a P).2 := by
  have r := called_runs g s a P
  have one : Grows s (s.called g a P) := ⟨(foldl_did_tags _ _).1 ▸ fun _ => id, (foldl_did_tags _ _).2, r ▸ (Grows.refl s).2.2⟩
  refine one.trans ?_
  unfold State.ends; dsimp only; split
  · refine ⟨fun τ m => ?_, fun _ => id, later_set (a := a) (r ▸ h) ⟨rfl, rfl, rfl, List.suffix_rfl, List.subset_cons_self ..⟩⟩
    show τ ∈ if _ then _ else _
    split_ifs; exacts [List.mem_cons_of_mem _ m, m]
  · refine ⟨fun _ => id, fun _ => id, ?_⟩
    dsimp only; rw [List.modify_eq_set_getElem?, r, h]; exact later_set h ⟨rfl, rfl, rfl, List.suffix_rfl, fun _ => id⟩
  · exact .refl _
theorem grows_took (h : s.runs[c]? = some a) (r) : Grows s (s.put c (a.took r)) :=
  ⟨fun _ => id, fun _ => id, later_set h ⟨rfl, rfl, rfl, List.suffix_cons .., fun _ => id⟩⟩
theorem grows_enter (wide) (e : Entry G) (s : State G) : ∀ r ∈ (fixed g (State.enter (plainHooks wide) e s)).support, Grows s r.2 := by
  intro r hr
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  rw [fixed_settle g wide _ _ (add_get ..), PMF.mem_support_pure_iff] at hr
  exact hr ▸ Grows.trans (s' := s.add _) ⟨fun _ => id, fun _ => id, fun a h => ⟨a, List.mem_append_left _ h, .refl a⟩⟩ (grows_ends (add_get ..) _)
theorem grows_answer (wide) (x : OnlineMove G) (s : State G) : ∀ r ∈ (fixed g (State.answer (plainHooks wide) x s)).support, Grows s r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Grows s s') : ∀ r ∈ (fixed g (pure (y, s') : Box.X _)).support, Grows s r.2 :=
    fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  have goes {c a p} {s' : State G} (h : Grows s s') (ha : s'.runs[c]? = some a) :
      ∀ r ∈ (fixed g (State.settle (plainHooks wide) c p s')).support, Grows s r.2 := fun r hr => by
    rw [fixed_settle g wide _ _ ha, PMF.mem_support_pure_iff] at hr; exact hr ▸ h.trans (grows_ends ha _)
  cases x with
  | ora z => exact same (.refl _)
  | look => exact same (.refl _)
  | next c r p =>
    rw [answer_next]; split
    · exact same (.refl _)
    · rename_i a ha; split
      exacts [same (.refl _), same (grows_took ha r), goes (grows_took ha r) (put_get ha _)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same (.refl _)
    · rename_i a ha; split
      · split_ifs
        · exact goes ⟨fun _ => id, fun _ => id, fun b hb => let ⟨b', m, l⟩ := later_set ha (a' := a.left _ ts) (.refl a) b hb
            ⟨b', List.mem_append_left _ m, l⟩⟩ (waved_get ..)
        · exact same (.refl _)
      · exact same (.refl _)

/-! ## What the list stands for -/
def Opened (g : Oracles) (cs : List (Crowd G)) (s : State G) (of b : ℕ) (i : Fin 4) (mu : Bytes) : Prop := ∃ C ∈ cs, ∃ S key K τ, C.t = .batch S key K ∧ key.keyNo = of ∧ τ < 32 ∧
  b = 8 * C.no + τ / 4 ∧ i = .ofNat 4 τ ∧ s.Came C τ 4 fun d => C.mu g d key = mu
def Shown (cs : List (Crowd G)) (s : State G) (of : ℕ) (mu : Bytes) (x : ℕ × ℕ) : Prop := ∃ y ∈ s.sessions, y.1 = of ∧ y.2.2.2 = mu ∧ s.Signed y.2.1 ∧ ∃ C ∈ cs, C.no = x.1 ∧
  C.t = y.2.1.task ∧ (∀ j ∈ C.t.parties \ G.corrupt, ∃ b ∈ s.runs, b.party = j ∧ b.own.1 = C.no) ∧ ∃ a ∈ s.runs, a.own.1 = x.1 ∧
    a.transcript.task = y.2.1.task ∧ y.2.1.past <:+ a.transcript.past ∧ ∃ e ∈ a.log, ∃ testVal v, e.1.step = .accept testVal ∧
      testVal x.2 = some v ∧ ∑ j ∈ range 120 with Admitted C.t.row v j, (C.tot (.noise x.2) (1 + j)).1 = 1
abbrev Booked (g : Oracles) (cs : List (Crowd G)) (s : State G) (σ : Kept) : Prop := Noted (Opened g cs s) (Shown cs s) σ
variable {cs cs' : List (Crowd G)} {σ : Kept}
theorem Booked.grow (h : Booked g cs s σ) (m : cs ⊆ cs') (r : Grows s s') : Booked g cs' s' σ := h.mono
  (fun _ _ _ _ ⟨C, hC, S, key, K, τ, a, b, c, d, e, f⟩ => ⟨C, m hC, S, key, K, τ, a, b, c, d, e, f.more r.1⟩)
  fun _ _ _ ⟨y, hy, e1, e2, sg, C, hC, e3, e4, all, a, ha, h1, h2, h3, e, he, rest⟩ =>
    let ⟨a', ha', _, l2, l3, l4, l5⟩ := r.2.2 a ha
    ⟨y, r.2.1 hy, e1, e2, fun j hj => State.Tagged.more (sg j hj) r.1, C, m hC, e3, e4, fun j hj => let ⟨b, hb, p, q⟩ := all j hj; let ⟨b', hb', l⟩ := r.2.2 b hb
      ⟨b', hb', l.1.trans p, l.2.1.trans q⟩, a', ha', l2.trans h1, l3.trans h2, h3.trans l4, e, l5 he, rest⟩
theorem Shown.released (Y : s.Tidy g cs) {of mu x} (h : Shown cs s of mu x) : ∃ y ∈ s.sessions, y.1 = of ∧ y.2.2.2 = mu ∧ s.Signed y.2.1 ∧ Released s y.2.1 x := by
  obtain ⟨y, hy, e1, e2, sg, C, hC, e3, e4, all, a, ha, h1, h2, h3, e, he, tv, v, p, q, r⟩ := h
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hC
  have : Nonempty (OnlineRun G) := ⟨a⟩
  choose! b hb b1 b2 using all
  refine ⟨y, hy, e1, e2, sg, a, ha, h1, h2, h3, e, he, tv, v, p, q, fun j => (b j).own.2, fun j hj => ?_, ?_⟩
  · rw [← e4] at hj; exact ⟨b j, hb j hj, b1 j hj, Prod.ext ((b2 j hj).trans e3) rfl⟩
  rw [← e4, ← r, Crowd.tot, total_congr (v' := C.E) (x' := .noise x.2) fun j hj => ?_]
  obtain ⟨u, hu⟩ := (Y.fine (Y.at_no hn) (hb j hj) (b2 j hj)).own
  rw [hu, b1 j hj, Pi.add_apply, Pi.single_eq_of_ne (show Output.noise x.2 ≠ .wideMask from nofun), add_zero]

/-! ## The simulator's steps, with the list -/
variable {M : ℕ → ℕ → Fin 4 → Bytes → Prop} {R : ℕ → Bytes → ℕ × ℕ → Prop}
theorem onBook_boxed (p : Box.X α) (σ) : onBook G.caps g (viaIdeal p) σ = (fixed g p).map (·, σ) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, σ) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem settle_support (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, s.runs[c]? = some a →
    ∀ r ∈ (onBook G.caps g (State.settle Sim.hooks c p s) σ).support, r.2 = σ ∨ ∃ f k, p.head g = .send f k ∧
      ∃ y ∈ (onBook G.caps g (Sim.before a f.step (s.called g a p)) σ).support, r.2 = y.2 := by
  induction p with
  | done b => intro s _ r hr; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  | fail => intro s _ r hr; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  | send f k _ =>
    intro s h r hr
    simp only [State.settle, h, Option.elim, onBook_bind, PMF.mem_support_bind_iff, onBook_pure, PMF.mem_support_pure_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact .inr ⟨f, k, rfl, y, hy, rfl⟩
  | ask x k ih =>
    intro s h r hr
    simp only [State.settle, h, Option.elim] at hr
    change r ∈ (onBook G.caps g (viaIdeal (s.serve a x) >>= _) σ).support at hr
    rw [onBook_bind, onBook_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind] at hr
    exact ih _ _ (by rw [did_runs]; exact h) r hr
attribute [local irreducible] each in
theorem calm_other (a : OnlineRun G) (s : State G) : Tidy' Calm (fun _ => True) (Sim.before a .other s) := by
  rcases h : a.transcript.task with _ | _ | _
  · rw [before_other (by rw [h]; nofun)]; trivial
  · have e (r key no ts msg tot) := calm_each 32 (fun τ : Fin 32 => Sim.one r key no ts msg tot .other τ) fun _ => trivial
    rw [before_batch h]; exact tidy_map' (E' := fun _ => True) (e _ _ _ _ _ _) fun _ _ => trivial
  · rw [before_other (by rw [h]; nofun)]; trivial
theorem settle_plain {p : PostCommit G (Option ReadyBatch)} (ha : s.runs[c]? = some a) (hp : ∀ f k, p.head g = .send f k → f.step = .other)
    (h : Noted M R σ) : ∀ r ∈ (onBook G.caps g (State.settle Sim.hooks c p s) σ).support, Noted M R r.2 := fun r hr => by
  rcases settle_support p s ha r hr with e | ⟨f, k, e, y, hy, e'⟩
  · exact e ▸ h
  · rw [hp f k e] at hy; exact e' ▸ calm_keeps (calm_other ..) h y hy
theorem enter_noted (e : Entry G) (s : State G) (h : Noted M R σ) :
    ∀ r ∈ (onBook G.caps g (State.enter Sim.hooks e s) σ).support, Noted M R r.2 := fun r hr => by
  rw [enter_eq, onBook_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  refine settle_plain (add_get ..) (fun f k e' => ?_) (calm_keeps ?_ h u hu) r hr
  · unfold Entry.flow at e'; split at e' <;> cases e' <;> rfl
  · unfold Entry.draw; split
    · show Tidy' _ _ (if _ then _ else _); split_ifs; exacts [trivial, calm_via _]
    · trivial
theorem calm_first (w : World G) (a κ) : Tidy' Calm (fun _ => True) (Sim.firstCommit w a κ) := by
  unfold Sim.firstCommit; dsimp only; split
  swap; · trivial
  refine tidy_bind' (E := fun _ => True) (fun _ => trivial) fun _ _ => ?_
  split
  · exact ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩⟩⟩⟩
  · refine tidy_bind' (E := fun _ => True) (fun _ => trivial) fun _ _ => tidy_bind' (E := fun _ => True) ?_ fun _ _ => trivial
    exact calm_each _ _ fun _ => And.intro trivial fun _ => trivial
  · trivial
theorem first_noted (w : World G) (a κ) (h : Noted M R σ) : ∀ r ∈ (onBook G.caps g (Sim.firstCommit w a κ) σ).support, Noted M R r.2 :=
  calm_keeps (p := Sim.firstCommit w a κ) (by exact calm_first w a κ) h

variable {w : World G} {ds : List (Due G)} {p : Passed' G} {γ : Gap G} {l : List KeyState} {B : List (ℕ × Bytes)} {C : Crowd G}
theorem before_noted (hG : G.Ok) (W : Well w g s ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C) {a₀ : OnlineRun G} {r}
    (h₀ : a₀ ∈ s.runs) (hn : a₀.own.1 = C.no) (re : s.Reached C a₀.party (a₀.took r).transcript) {f k}
    (hf : (C.flow g a₀.party (a₀.took r).transcript).head g = .send f k) (gr : Grows s s') (W' : s'.Tidy g (w.crowds ds)) {a₁ : OnlineRun G} (h₁ : a₁ ∈ s'.runs)
    (l₁ : Later (a₀.took r) a₁) {b} (lg : (f, b) ∈ a₁.log) (h : Booked g (w.crowds ds) s' (l, B)) (ta : a.transcript = (a₀.took r).transcript)
    (na : a.own.1 = C.no) (s₁ : State G) :
    ∀ y ∈ (onBook G.caps g (Sim.before a f.step s₁) (l, B)).support, Booked g (w.crowds ds) s' y.2 := by
  set d := (a₀.took r).transcript with hd
  have does := Crowd.does_fly hf
  generalize (C.flow g a₀.party d).asks g = x at does
  have mem := List.mem_of_getElem? hC
  have loop {S key K} (ht : C.t = .batch S key K) (x : Step) (one : ∀ τ < 32, ∀ ts msg tot, (C.at d = 4 → ts = C.ts d ∧ msg = C.msg d) → ∀ σ : Kept,
      Booked g (w.crowds ds) s' σ → (∀ k', σ.1[key.keyNo]? = some k' → ∃ k, l[key.keyNo]? = some k ∧ k.cls = k'.cls ∧ k.live = k'.live ∧
        k'.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ)) →
      ∀ y ∈ (onBook G.caps g (Sim.one C.t.row key C.no ts msg tot x τ) σ).support,
        Booked g (w.crowds ds) s' y.2 ∧ Others key.keyNo (8 * C.no + τ / 4) (.ofNat 4 τ) σ.1 y.2.1) :
      ∀ y ∈ (onBook G.caps g (Sim.before a x s₁) (l, B)).support, Booked g (w.crowds ds) s' y.2 := by
    intro y hy
    have t : a.transcript.task = C.t := ta ▸ re.under.t
    rw [before_batch (t.trans ht), onBook_map, PMF.mem_support_map_iff, t, na, ta] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    refine (each_keeps _ g 32 _ (fun n σ => Booked g (w.crowds ds) s' σ ∧ ∀ k', σ.1[key.keyNo]? = some k' → ∃ k, l[key.keyNo]? = some k ∧
      k.cls = k'.cls ∧ k.live = k'.live ∧ ∀ τ < 32, n ≤ τ → k'.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ))
      _ ⟨h, fun k' e => ⟨k', e, rfl, rfl, fun _ _ _ => rfl⟩⟩ (fun i σ ⟨n, m⟩ z hz => ?_) y hy).1
    obtain ⟨n', bs⟩ := one i i.2 _ _ _ (fun h4 => by rw [re.under.opening h4]; exact ⟨rfl, rfl⟩) σ n
      (fun k' e => let ⟨k, a, b, c, d⟩ := m k' e; ⟨k, a, b, c, d i i.2 le_rfl⟩) z hz
    refine ⟨n', fun k' e => ?_⟩
    obtain ⟨k₁, e₁, a₁, b₁, c₁⟩ := bs _ k' e
    obtain ⟨k, a, b, c, d⟩ := m k₁ e₁
    exact ⟨k, a, b.trans a₁, c.trans b₁, fun τ h32 le => (c₁ _ _ fun q => by have := (place_inj i.2 h32 q.2.1 q.2.2).2; omega).trans (d τ h32 (by omega))⟩
  have still {σ : Kept} {of b i} (n : Booked g (w.crowds ds) s' σ) : ∀ y ∈ (onBook G.caps g (pure (0 : OutputShares)) σ).support,
      Booked g (w.crowds ds) s' y.2 ∧ Others of b i σ.1 y.2.1 := fun y hy => (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨n, .refl _ _ _ _⟩
  have mapped {β : Type} {q : Over β} {e : β → OutputShares} {σ} {E : Kept → Prop} (h : ∀ y ∈ (onBook G.caps g q σ).support, E y.2) :
      ∀ y ∈ (onBook G.caps g (e <$> q) σ).support, E y.2 := fun y hy => by
    rw [onBook_map, PMF.mem_support_map_iff] at hy; obtain ⟨z, hz, rfl⟩ := hy; exact h z hz
  cases does with
  | @wave4 S key K ht h4 =>
    refine loop ht _ fun τ h32 ts msg tot e σ n m => ?_
    obtain ⟨rfl, rfl⟩ := e h4
    unfold Sim.one; dsimp only [spreadSent]; split_ifs with hτ
    swap; · exact still n
    refine mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (commit_call n fun k' pk t T hk hl _ => ?_)
    obtain ⟨k, a, -, c, -⟩ := m k' hk
    obtain ⟨k₀, a', -, lv, -⟩ := J.has_key hG W hC (.inl ⟨K, ht⟩)
    cases a.symm.trans a'
    cases (hl.symm.trans c.symm).trans lv
    exact ⟨C, mem, S, key, K, τ, ht, rfl, h32, rfl, rfl, _, d, re.more gr.1, h4, hτ, rfl⟩
  | @wave6 S key K ht h6 =>
    refine loop ht _ fun τ h32 ts msg tot e σ n m => ?_
    unfold Sim.one; dsimp only [upList]
    cases C.c g d key τ
    exacts [still n, mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (test_call n)]
  | @wave7 S key K ht h7 =>
    refine loop ht _ fun τ h32 ts msg tot e σ n m => ?_
    unfold Sim.one; dsimp only [upList]
    by_cases lv : τ ∈ C.live g d key
    swap; · rw [gvOf, List.idxOf?_eq_none_iff.2 lv]; exact still n
    have val := gvOf_live lv (t := C.t) (C.pool g key).maskedKey (C.c g d key) C.tot
    rw [Crowd.gv, val, Option.elim]
    refine mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (release_call n fun k' T mu v q y hk hT st acc => ?_)
    have hτ := live_ts lv
    obtain ⟨k, a, cl, -, e⟩ := m k' hk
    obtain ⟨k₀, a', row, -⟩ := J.has_key hG W hC (.inl ⟨K, ht⟩)
    cases a.symm.trans a'
    obtain ⟨σ', -, H⟩ := J.batch hC ht
    obtain ⟨k₀, a', T', hT', H⟩ := H.tries τ (told_of_ts ht re hτ (by omega))
    cases a.symm.trans a'
    cases (hT.symm.trans e).trans hT'
    obtain ⟨hy, -, cm⟩ := H.gated _ _ _ _ _ st
    obtain ⟨d', e', -, hc⟩ := came_same hG W.tidy hC ht re (by omega) hτ (by decide) cm
    rw [Crowd.c_congr g key e'] at hc
    obtain ⟨C', m', S', key', K', τ', ht', kn, h32', e1, e2, cm'⟩ := n.mus _ _ _ _ mu ⟨k', hk, hT⟩ (by rw [st]; rfl)
    obtain ⟨no, rfl⟩ := place_inj h32' h32 e1 e2
    obtain rfl : C = C' := (Option.some.inj ((no ▸ crowd_at m').symm.trans hC)).symm
    cases ht.symm.trans ht'
    obtain ⟨d₁, e₁, hm⟩ := came_same hG W'  hC ht (re.more gr.1) (by omega) hτ le_rfl cm'
    have F := W.tidy.fine hC h₀ hn
    have a6 : C.at a₀.transcript = 6 := by have := F.under.1.at_cons r; change C.at d = _ at this; omega
    have pre : a₀.transcript.Pre d := a₀.transcript.pre_cons r
    refine ⟨_, gr.2.1 (F.spent _ _ _ ht ⟨by rw [ht], by omega⟩), rfl, ?_, fun j hj => ?_, C, mem, rfl, F.under.1.t.symm, fun j hj => ?_, a₁, h₁, l₁.2.1.trans hn,
      l₁.2.2.1, ((List.drop_suffix ..).trans (List.suffix_cons ..)).trans l₁.2.2.2.1, _, lg, _, _, rfl, val, ?_⟩
    · exact (Crowd.mu_congr g key ((Crowd.rep_pre pre (by omega) (by omega)).trans e₁.symm)).trans hm
    · show s'.Tagged j _
      rw [pre.upto (by rw [F.under.1.length]; omega)]
      exact (W.tidy.wave_run hC (by rw [ht]) re (by omega) (by rwa [Transcript.upto_t, F.under.1.t] at hj)).1.more gr.1
    · obtain ⟨b, hb, p, q⟩ := all_in W hC ht re (by omega) j hj
      obtain ⟨b', hb', l⟩ := gr.2.2 b hb
      exact ⟨b', hb', l.1.trans p, l.2.1.trans q⟩
    · rw [hc, Option.getD_some, H.gvTrue, ← hy, sum_congr rfl fun j _ => H.hotTrue j, sum_hot, if_pos]
      rwa [← cl, row, ← show C.t.row = (G.params key.committee).row by rw [ht]; rfl] at acc
  | load0 _ h | load1 _ h | wave3 _ h | wave5 _ h | wave8 _ h | key0 _ h | key1 _ h | key2 _ h | key3 _ h | key4 _ h | hand0 _ h | hand1 _ h
    | hand2 _ h | hand3 _ h => exact calm_keeps (calm_other ..) ‹_›
end MoulinMajority.Strong
