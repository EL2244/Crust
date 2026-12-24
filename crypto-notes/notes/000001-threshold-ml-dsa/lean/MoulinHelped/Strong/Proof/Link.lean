import MoulinHelped.Strong.Statement
import MoulinHelped.Strong.Proof.Book
import MoulinHelped.Proof.Simulation.All
/-! # Each release of the ideal signer is a release in the protocol -/
open Common Moulin.Proof
noncomputable section
namespace MoulinHelped.Strong
open MoulinMajority (Vals)
open MoulinMajority.Strong (Many outnumber idealGame oneKey twin keyLoss)
open Classical Finset Function Shared.Games Shared.Gauss.Tidy
open Moulin.Proof.Box (Ora KeyState Attempt)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure)
open Shared.Gauss (Chal)
open scoped ENNReal
variable {G : Setup} {α : Type}

/-! ## Runs only go on -/
def Later (a a' : OnlineRun G) : Prop := a'.own.1 = a.own.1 ∧ a'.transcript.task = a.transcript.task ∧
  a.transcript.past <:+ a'.transcript.past ∧ a.log ⊆ a'.log
def Grows (s s' : State G) : Prop := s.tags ⊆ s'.tags ∧ s.sessions ⊆ s'.sessions ∧ (∀ j d, s.Marked j d → s'.Marked j d) ∧
  ∀ a ∈ s.runs, ∃ a' ∈ s'.runs, Later a a'
variable {g : Oracles} {s s' s'' : State G} {a a' : OnlineRun G} {c : ℕ}
theorem Later.refl (a : OnlineRun G) : Later a a := ⟨rfl, rfl, List.suffix_rfl, fun _ => id⟩
theorem Grows.refl (s : State G) : Grows s s := ⟨fun _ => id, fun _ => id, fun _ _ => id, fun a h => ⟨a, h, .refl a⟩⟩
theorem Grows.trans (h : Grows s s') (h' : Grows s' s'') : Grows s s'' := ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2.1 h'.2.1,
  fun j d m => h'.2.2.1 j d (h.2.2.1 j d m), fun a ha => let ⟨b, hb, x⟩ := h.2.2.2 a ha; let ⟨e, he, y⟩ := h'.2.2.2 b hb
    ⟨e, he, y.1.trans x.1, y.2.1.trans x.2.1, x.2.2.1.trans y.2.2.1, List.Subset.trans x.2.2.2 y.2.2.2⟩⟩
theorem later_set {x : List (OnlineRun G)} (h : x[c]? = some a) (l : Later a a') : ∀ b ∈ x, ∃ b' ∈ x.set c a', Later b b' := fun b hb => by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
  by_cases e : c = n
  · subst e; cases h.symm.trans hn
    exact ⟨a', List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1), l⟩
  · exact ⟨b, List.mem_of_getElem? ((List.getElem?_set_ne e).trans hn), .refl b⟩
theorem grows_called {β : Type} (P : PostCommit G β) : Grows s (s.called g a P) := ⟨(foldl_did_tags _ _).1 ▸ fun _ => id, (foldl_did_tags _ _).2,
  fun j d m => by rwa [State.Marked, State.called, foldl_did_side], (called_runs g s a P).symm ▸ (Grows.refl s).2.2.2⟩
theorem grows_retagging (x : Step) : ∀ s' ∈ (fixed g (retagging a x s)).support, Grows s s' ∧ s'.runs.length = s.runs.length := by
  intro s' h
  have same (h : s' ∈ (fixed g (pure s : Box.X _)).support) : Grows s s' ∧ s'.runs.length = s.runs.length := by
    rw [fixed_pure, PMF.mem_support_pure_iff] at h; exact h ▸ ⟨.refl _, rfl⟩
  cases x
  case tag k of y z =>
    by_cases d : UpTag.Draws s a.own.1 k
    · rw [retagging, UpTag.fixed_retag d] at h
      obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨⟨fun _ => id, fun _ => id, fun _ _ => id, fun b hb => let e := UpTag.lifted_seat (a := a) (b := b) _
        ⟨_, List.mem_map_of_mem hb, e.2.1, congrArg _ e.2.2.1, e.2.2.1 ▸ List.suffix_rfl, e.2.2.2.1 ▸ fun _ => id⟩⟩, List.length_map _⟩
    · exact same (by rwa [retagging, UpTag.retag_still d] at h)
  all_goals exact same h
theorem grows_settle (h : s.runs[c]? = some a) (P : PostCommit G (Option ReadyBatch)) :
    ∀ r ∈ (fixed g (State.settle midHooks c P s)).support, Grows s r.2 := by
  intro r hr
  rw [UpTag.fixed_settle_tag P s h] at hr
  have h' : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  refine (grows_called (g := g) (a := a) P).trans ?_
  cases e : P.head g with
  | send f k =>
    rw [e] at hr
    obtain ⟨s₁, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨m, len⟩ := grows_retagging _ s₁ h1
    have lt : c < s₁.runs.length := len ▸ (List.getElem?_eq_some_iff.1 h').1
    refine m.trans ?_
    rw [List.getElem?_eq_getElem lt]
    refine ⟨fun τ m => ?_, fun _ => id, fun _ _ => id, later_set (List.getElem?_eq_getElem lt) ⟨rfl, rfl, List.suffix_rfl, List.subset_cons_self ..⟩⟩
    show τ ∈ if _ then _ else _
    split_ifs; exacts [List.mem_cons_of_mem _ m, m]
  | done b =>
    rw [e, PMF.mem_support_pure_iff, State.ends, e] at hr
    subst hr
    refine ⟨fun _ => id, fun _ => id, fun _ _ => id, ?_⟩
    dsimp only; rw [List.modify_eq_set_getElem?, h']; exact later_set h' ⟨rfl, rfl, List.suffix_rfl, fun _ => id⟩
  | _ => rw [e, PMF.mem_support_pure_iff, State.ends, e] at hr; exact hr ▸ .refl _
theorem grows_brief (h : s.runs[c]? = some a) (x : Vals) (P : PostCommit G Unit) :
    ∀ r ∈ (fixed g (State.fastSettle midHooks c x P s)).support, Grows s r.2 := by
  intro r hr
  rw [fixed_brief g (fun _ => rfl) x P s h] at hr
  refine (grows_called (g := g) (a := a) P).trans ?_
  have h' : (s.called g a P).runs[c]? = some a := by rwa [called_runs]
  cases e : P.head g with
  | send f k =>
    rw [e] at hr
    obtain ⟨y, h1, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨_, _, _, _, -, e'⟩ := fits_ideal g a f x _ y h1
    rw [e']
    exact ⟨fun _ => id, fun _ => id, fun _ _ m => by rw [State.Marked, State.flew, List.map_append]; exact List.mem_append_right _ m,
      later_set h' ⟨rfl, rfl, List.suffix_rfl, List.subset_cons_self ..⟩⟩
  | _ => rw [e, PMF.mem_support_pure_iff] at hr; exact hr ▸ .refl _
theorem grows_enter {e : Entry G} {r} (hr : r ∈ (fixed g (State.enter midHooks e s)).support) : Grows s r.2 := by
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, -, hr⟩ := hr
  exact Grows.trans (s' := s.add _) ⟨fun _ => id, fun _ => id, fun _ _ => id, fun a h => ⟨a, List.mem_append_left _ h, .refl a⟩⟩
    (grows_settle (add_get ..) _ r hr)
theorem grows_answer (x : OnlineMove G) : ∀ r ∈ (fixed g (State.answer midHooks x s)).support, Grows s r.2 := by
  have same {β : Type} {y : β} {s' : State G} (h : Grows s s') : ∀ r ∈ (fixed g (pure (y, s') : Box.X _)).support, Grows s r.2 :=
    fun r hr => (PMF.mem_support_pure_iff ..).1 hr ▸ h
  have opens {c : ℕ} {a : OnlineRun G} {pool ts} (ha : s.runs[c]? = some a) (b) : ∀ x ∈ s.runs, ∃ x' ∈ s.runs.set c (a.left pool ts) ++ [b], Later x x' :=
    fun x hx => let ⟨x', m, l⟩ := later_set ha (a' := a.left pool ts) (.refl a) x hx; ⟨x', List.mem_append_left _ m, l⟩
  cases x with
  | ora z => exact same (.refl _)
  | look => exact same (.refl _)
  | peek c r => rw [fixed_peek_of g (η := midHooks) fun _ => rfl]; exact same (.refl _)
  | next c r p =>
    rw [answer_next]; split
    · exact same (.refl _)
    · rename_i a ha
      have put : Grows s (s.put c (a.took r)) := ⟨fun _ => id, fun _ => id, fun _ _ => id, later_set ha ⟨rfl, rfl, List.suffix_cons .., fun _ => id⟩⟩
      split
      exacts [same (.refl _), same put, fun y hy => put.trans (grows_settle (put_get ha _) _ y hy)]
  | sign c ts msg =>
    rw [answer_wave]; split
    · exact same (.refl _)
    · rename_i a ha; split
      · split_ifs
        exacts [fun y hy => Grows.trans (s' := s.waved ..) ⟨fun _ => id, fun _ => id, fun _ _ => id, opens ha _⟩ (grows_settle (waved_get ..) _ y hy),
          same (.refl _)]
      · exact same (.refl _)
  | fastSign c ts msg x =>
    rw [answer_brief]; split
    · exact same (.refl _)
    · rename_i a ha; split
      · split_ifs
        exacts [fun y hy => Grows.trans (s' := s.briefed ..) ⟨fun _ => id, fun _ => id, fun _ _ => id, opens ha _⟩ (grows_brief (briefed_get ..) _ _ y hy),
          same (.refl _)]
      · exact same (.refl _)
  | fastNext c r x =>
    rw [answer_onward]; split
    · rename_i a k ha _
      exact fun y hy => Grows.trans (s' := s.onward c a r) ⟨fun _ => id, fun _ => id, fun _ _ => id,
        later_set ha ⟨rfl, rfl, List.suffix_cons .., fun _ => id⟩⟩ (grows_brief (onward_get ha r) _ _ y hy)
    · exact same (.refl _)

/-! ## What the list stands for -/
theorem test_congr {t : Task G} {e c τ} {o o' : OutputShares} (h : ∀ y, y ≠ .wideMask → y ≠ .macKeys → y ≠ .pad → y ≠ .part → o y = o' y) :
    testShare t e c τ o = testShare t e c τ o' := by
  unfold testShare; rw [h (.nonce τ), h (.cross τ), h (.noise τ), h .key] <;> nofun
theorem value_congr {t : Task G} {c τ} {o o' : OutputShares} (h : ∀ y, y ≠ .wideMask → y ≠ .macKeys → y ≠ .pad → y ≠ .part → o y = o' y) :
    trueValue t c τ o = trueValue t c τ o' := by
  unfold trueValue; rw [test_congr h, h .key, h .keyMask] <;> nofun
/-- The transcript d begins a phase on attempt τ of the crowd C, whose task is a batch under key. -/
def Begins (C : Crowd G) (τ : ℕ) (d : Transcript G) (key : KeyInfo) : Prop := C.Under d ∧ C.at d = 3 ∧ τ ∈ C.ts d ∧ ∃ S K, C.t = .batch S key K
def Begun (ds : List (Due G)) (s : State G) (of : ℕ) (mu : Bytes) (x : ℕ × ℕ) (d : Transcript G) : Prop := ∃ D key m, ds[x.1]? = some D ∧
  Begins ⟨x.1, 0, D.base.afterCommit, fun _ => none, 0⟩ x.2 d key ∧ key.keyNo = of ∧ (of, d, m, mu) ∈ s.sessions ∧ s.Signed d
def Tested (τ : ℕ) (c : Chal) (y : Step) : Prop := ∃ cs, y = .testValue cs ∧ cs τ = some c
def Opened (ds : List (Due G)) (s : State G) (of b : ℕ) (i : Fin 4) (mu : Bytes) (oc : Option Chal) : Prop := ∃ no τ d, τ < 32 ∧
  b = 8 * no + τ / 4 ∧ i = .ofNat 4 τ ∧ Begun ds s of mu (no, τ) d ∧ ∀ c ∈ oc, SentIn s d no (Tested τ c)
def Shown (ds : List (Due G)) (s : State G) (of : ℕ) (mu : Bytes) (x : ℕ × ℕ) (c : Chal) (v : Moulin.Fp) : Prop := ∃ d, Begun ds s of mu x d ∧
  if (d.past.headD {}).fast then (∃ r₁ r₂ r₃, s.Done ⟨d.task, r₃ :: r₂ :: r₁ :: d.past⟩) ∧ SentIn s d x.1 (Tested x.2 c) ∧
    SentIn s d x.1 fun y => ∃ tv, y = .release tv ∧ tv x.2 = some v
  else SentIn s d x.1 fun y => ∃ tv, y = .accept tv ∧ tv x.2 = some v
abbrev Booked (ds : List (Due G)) (s : State G) (σ : Kept) : Prop := Noted (Opened ds s) (Shown ds s) σ
variable {w : World G} {ds ds' : List (Due G)} {σ : Kept} {C : Crowd G} {d d' : Transcript G} {τ : ℕ} {key : KeyInfo}
theorem SentIn.grow {no P} (h : SentIn s d no P) (r : Grows s s') : SentIn s' d no P :=
  let ⟨a, ha, h1, h2, h3, e, he, p⟩ := h; let ⟨a', ha', l1, l2, l3, l4⟩ := r.2.2.2 a ha
  ⟨a', ha', l1.trans h1, l2.trans h2, h3.trans l3, e, l4 he, p⟩
theorem Begun.grow {of mu x} (h : Begun ds s of mu x d) (m : ds <+: ds') (r : Grows s s') : Begun ds' s' of mu x d :=
  let ⟨D, key, msg, hD, b, e, ss, sg⟩ := h; let ⟨_, ht⟩ := m
  ⟨D, key, msg, ht ▸ (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hD).1).trans hD, b, e, r.2.1 ss,
    fun j hj => (sg j hj).imp (State.Tagged.more · r.1) (r.2.2.1 j d)⟩
theorem Booked.grow (h : Booked ds s σ) (m : ds <+: ds') (r : Grows s s') : Booked ds' s' σ := h.mono
  (fun _ _ _ _ _ ⟨no, τ, d, a, b, c, e, f⟩ => ⟨no, τ, d, a, b, c, e.grow m r, fun c hc => (f c hc).grow r⟩)
  fun _ _ _ _ _ ⟨d, b, e⟩ => ⟨d, b.grow m r, by
    split_ifs at e ⊢
    exacts [⟨let ⟨r₁, r₂, r₃, x⟩ := e.1; ⟨r₁, r₂, r₃, fun j hj => r.2.2.1 _ _ (x j hj)⟩, e.2.1.grow r, e.2.2.grow r⟩, e.grow r]⟩
theorem Begun.crowd {of mu x} (h : Begun ds s of mu x d) (w : World G) : ∃ C key m, (w.crowds ds)[C.no]? = some C ∧ C.no = x.1 ∧ Begins C x.2 d key ∧
    key.keyNo = of ∧ (of, d, m, mu) ∈ s.sessions ∧ s.Signed d :=
  let ⟨D, key, m, hD, b, rest⟩ := h
  ⟨D.crowd x.1 (w.of x.1) fun j => w.committed[x.1]?.elim 0 (·.2 j), key, m, crowds_get.trans (congrArg _ hD), rfl, b, rest⟩
theorem begun_of (hC : (w.crowds ds)[C.no]? = some C) (b : Begins C τ d key) {m mu} (ss : (key.keyNo, d, m, mu) ∈ s.sessions) (sg : s.Signed d) :
    Begun ds s key.keyNo mu (C.no, τ) d := by
  obtain ⟨D, hD, e, -⟩ := due_of_crowd hC
  obtain ⟨no, of, base, told, E⟩ := C
  obtain rfl : base = _ := e
  exact ⟨D, key, m, hD, b, rfl, ss, sg⟩
variable (hG : G.Ok) (W : Well w g s ds) (hC : (w.crowds ds)[C.no]? = some C)
include W hC
theorem signed_run (b : Begins C τ d key) (sg : s.Signed d) {j} (hj : j ∈ C.t.signers \ G.corrupt) :
    ∃ a ∈ s.runs, a.party = j ∧ a.own.1 = C.no ∧ d.Pre a.transcript ∧ C.Wave a.transcript ∧ τ ∈ C.ts a.transcript := by
  obtain ⟨u, a3, hτ, S, K, ht⟩ := b
  obtain ⟨a, ha, e, n, p⟩ : ∃ a ∈ s.runs, a.party = j ∧ a.own.1 = C.no ∧ d.Pre a.transcript := (sg j (u.t ▸ hj)).elim
    (fun t => let ⟨a, ha, e, n, h⟩ := W.tidy.has_run hC t u; ⟨a, ha, e, n, h.pre⟩)
    fun m => let ⟨_, a, ha, e, n, p, _⟩ := UpBrief.marked_run W hC m u; ⟨a, ha, e, n, p⟩
  exact ⟨a, ha, e, n, p, Crowd.Wave.of_pre ⟨by rw [ht], a3.ge⟩ p, Crowd.ts_pre p a3.ge ▸ hτ⟩
include hG
/-- An attempt serves one signed phase. -/
theorem first_eq {key'} (b : Begins C τ d key) (b' : Begins C τ d' key') (sg : s.Signed d) (sg' : s.Signed d') : d = d' := by
  obtain ⟨S, K, ht⟩ := b.2.2.2
  obtain ⟨j, hj⟩ := (keepers_card hG (W.tidy.ok hC) ht).2.2.2
  obtain ⟨a, ha, e, n, p, wv, t⟩ := signed_run W hC b sg hj
  obtain ⟨a', ha', e', n', p', wv', t'⟩ := signed_run W hC b' sg' hj
  obtain rfl := W.tidy.run_eq hC ha ha' (e.trans e'.symm) n n' (.inr ⟨wv, wv', τ, t, t'⟩)
  exact p.eq p' (by rw [b.1.length, b'.1.length, b.2.1, b'.2.1])
theorem Opened.at {of mu oc} (h32 : τ < 32) (h : Opened ds s of (8 * C.no + τ / 4) (.ofNat 4 τ) mu oc) (b : Begins C τ d key) (sg : s.Signed d) :
    Begun ds s of mu (C.no, τ) d ∧ ∀ c ∈ oc, SentIn s d C.no (Tested τ c) := by
  obtain ⟨no, τ', d', h32', e1, e2, bg, t⟩ := h
  obtain ⟨rfl, rfl⟩ := place_inj h32' h32 e1 e2
  obtain ⟨C', key', m, hC', n, b', -, -, sg'⟩ := bg.crowd w
  obtain rfl : C = C' := Option.some.inj (hC.symm.trans ((show C'.no = C.no from n) ▸ hC'))
  exact first_eq hG W hC b b' sg sg' ▸ ⟨bg, t⟩
omit hG in
theorem SentIn.closing {P D} (h : SentIn s d C.no P) (b : Begins C τ d key) (f : (C.rep d 3).fast) (p : d.Pre D) (dn : s.Done D) : SentIn s D C.no P := by
  obtain ⟨a, ha, na, ta, sf, r⟩ := h
  obtain ⟨u, a3, hτ, S, K, ht⟩ := b
  have q : d.Pre a.transcript := ⟨sf.length_le, by rw [Transcript.upto, ← List.suffix_iff_eq_drop.1 sf, ta]⟩
  have sh : C.Short a.transcript := ⟨⟨by rw [ht], a3.ge.trans (Crowd.at_mono q)⟩, (congrArg (·.fast) (Crowd.rep_pre q a3.ge (by decide))).symm.trans f⟩
  have e := UpBrief.pre_of_marked W hC ha na sh (dn _ ((u.of_pre p).t ▸ UpBrief.keeper W hC ha na sh)) (u.of_pre p)
    (Crowd.ts_pre p a3.ge ▸ hτ) (Crowd.ts_pre q a3.ge ▸ hτ)
  exact ⟨a, ha, na, (congrArg (·.task) e.2).symm, (congrArg (·.past) e.2).symm ▸ List.drop_suffix .., r⟩
omit hG W hC in
theorem head_rep (b : Begins C τ d key) : d.past.headD {} = C.rep d 3 := by
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD, UpBrief.past_rep b.1 (by have := b.2.1; omega), b.2.1]
omit hC in
theorem released_of {p γ l} (J : Joined g w s ds p γ l) {of mu x} (h : Passed l of x (Shown ds s of mu x)) :
    ∃ y ∈ s.sessions, y.1 = of ∧ y.2.2.2 = mu ∧ s.Signed y.2.1 ∧ Released s y.2.1 x := by
  obtain ⟨r, k, T, c, ⟨k', hk, rfl, rfl, hT⟩, -, acc, d, bg, e⟩ := h
  obtain ⟨C, key, m, hC, n, b, rfl, ss, sg⟩ := bg.crowd w
  obtain ⟨S, K, ht⟩ := b.2.2.2
  obtain ⟨j, hj⟩ := (keepers_card hG (W.tidy.ok hC) ht).2.2.2
  obtain ⟨a, ha, -, na, -, wv, hτ⟩ := signed_run W hC b sg hj
  have F := W.tidy.fine hC ha na
  obtain ⟨k₀, a', row, -⟩ := J.has_key hG W hC (.inl ⟨K, ht⟩)
  cases hk.symm.trans a'
  obtain ⟨σ', π, -, H⟩ := J.batch hC ht
  obtain ⟨k₀, a', T', hT', H⟩ := H.tries x.2 ((F.under.2.2 wv).2.2 _ hτ)
  cases hk.symm.trans a'
  cases (n ▸ hT).symm.trans hT'
  obtain ⟨b₀, hb, -, nb, q, hq⟩ := F.born wv
  obtain ⟨re, h2, -⟩ := (W.tidy.fine hC hb (nb.trans na)).kept q hq
  have all (i) (hi : i ∈ C.t.parties \ G.corrupt) : ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no :=
    let ⟨b', hb', e, e', _⟩ := W.tidy.has_run hC (re.vouched 1 (by omega) i
      (by rw [Crowd.echo_batch wv.1 (by decide) (by decide)]; exact hi)) (re.under.upto 1); ⟨b', hb', e, e'⟩
  have : Nonempty (OnlineRun G) := ⟨a⟩
  choose! o ho o1 o2 using all
  have tot (y : Output) (h1 : y ≠ .part) (h2' : y ≠ .wideMask) : secretOf d.task.parties d.task.f (fun i => (o i).own.2) y = C.tot y := by
    rw [b.1.t]; exact total_congr fun i hi => by rw [UpBrief.own_at W hC (ho i hi) (o2 i hi) h1 h2', o1 i hi]
  have row' : k'.cls.row = C.t.row := by rw [row, ht]; rfl
  have hot : Accepted d.task.row (secretOf d.task.parties d.task.f fun i => (o i).own.2) x.2 (value k'.cls.row k'.s T c) := by
    rw [Accepted, tot (.noise x.2) nofun nofun, b.1.t, sum_congr rfl fun j _ => H.hotTrue j, sum_hot, if_pos (row' ▸ acc)]
  refine ⟨_, ss, rfl, rfl, sg, by rw [b.1.t, ht], fun i => (o i).own.2,
    fun i hi => ⟨o i, ho i (b.1.t ▸ hi), o1 i (b.1.t ▸ hi), Prod.ext ((o2 i (b.1.t ▸ hi)).trans n) rfl⟩, ?_⟩
  dsimp only
  split_ifs at e ⊢ with t
  · obtain ⟨⟨r₁, r₂, r₃, dn⟩, tested, shown⟩ := e
    have tie {P} (h : SentIn s d x.1 P) := n ▸ SentIn.closing W hC (n ▸ h) b (head_rep b ▸ t)
      (((d.pre_cons r₁).trans (Transcript.pre_cons _ r₂)).trans (Transcript.pre_cons _ r₃)) dn
    refine ⟨r₁, r₂, r₃, dn, c, tie tested, ?_⟩
    rw [show trueValue d.task c x.2 _ = value k'.cls.row k'.s T c by
      rw [value_congr fun y h1 _ _ h4 => tot y h4 h1, b.1.t]; exact row' ▸ H.gvTrue c]
    exact ⟨tie shown, hot⟩
  · exact ⟨_, e, hot⟩
omit hG W hC

/-! ## The simulator's steps, with the list -/
variable {M : ℕ → ℕ → Fin 4 → Bytes → Option Chal → Prop} {R : ℕ → Bytes → ℕ × ℕ → Chal → Moulin.Fp → Prop}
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
theorem calm_before (a : OnlineRun G) (x : Step) (s : State G) (h : ¬ a.transcript.task matches .batch .. ∨ x = .other) :
    Tidy' Calm (fun _ => True) (Sim.before a x s) := by
  by_cases hb : a.transcript.task matches .batch ..
  · obtain rfl := h.resolve_left (not_not.2 hb)
    rcases ht : a.transcript.task with _ | _ | _ <;> rw [ht] at hb
    any_goals cases hb
    have e (r key no ts msg tot) := calm_each 32 (fun τ : Fin 32 => Sim.one r key no ts msg tot .other τ) fun _ => trivial
    rw [before_batch ht (x := .other) Bool.false_ne_true]; exact tidy_map' (E' := fun _ => True) (e _ _ _ _ _ _) fun _ _ => trivial
  · unfold Sim.before; split
    exacts [calm_via _, absurd (by rw [‹a.transcript.task = _›]) hb, trivial]
theorem settle_plain {p : PostCommit G (Option ReadyBatch)} (ha : s.runs[c]? = some a)
    (hp : ∀ f k, p.head g = .send f k → ¬ a.transcript.task matches .batch .. ∨ f.step = .other)
    (h : Noted M R σ) : ∀ r ∈ (onBook G.caps g (State.settle Sim.hooks c p s) σ).support, Noted M R r.2 := fun r hr => by
  rcases settle_support p s ha r hr with e | ⟨f, k, e, y, hy, e'⟩
  exacts [e ▸ h, e' ▸ calm_keeps (calm_before _ _ _ (hp f k e)) h y hy]
theorem enter_noted (e : Entry G) (s : State G) (h : Noted M R σ) :
    ∀ r ∈ (onBook G.caps g (State.enter Sim.hooks e s) σ).support, Noted M R r.2 := fun r hr => by
  rw [enter_eq, onBook_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨u, hu, hr⟩ := hr
  refine settle_plain (add_get ..) (fun f k e' => .inr ?_) (calm_keeps ?_ h u hu) r hr
  · unfold Entry.flow at e'; split at e' <;> cases e' <;> rfl
  · unfold Entry.draw; split
    · show Tidy' _ _ (if _ then _ else _); split_ifs; exacts [trivial, calm_via _]
    · trivial
theorem calm_peek (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) : Tidy' Calm (fun _ => True) (State.peek Sim.hooks a s p) := by
  induction p with
  | ask z k ih => exact tidy_bind' (calm_via _) fun _ _ => ih _
  | _ => trivial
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

theorem brief_support (x : Vals) (p : PostCommit G Unit) : ∀ s : State G, s.runs[c]? = some a →
    ∀ r ∈ (onBook G.caps g (State.fastSettle hooks c x p s) σ).support, r.2 = σ ∨ ∃ f k, p.head g = .send f k ∧
      ∃ y ∈ (onBook G.caps g (pad a f x (s.called g a p)) σ).support, r.2 = y.2 := by
  induction p with
  | done b => intro s _ r hr; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  | fail => intro s _ r hr; exact .inl (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).1 hr))
  | send f k _ =>
    intro s h r hr
    simp only [State.fastSettle, h, Option.elim, onBook_map, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    exact .inr ⟨f, k, rfl, y, hy, rfl⟩
  | ask z k ih =>
    intro s h r hr
    simp only [State.fastSettle, h, Option.elim] at hr
    change r ∈ (onBook G.caps g (viaIdeal (s.serve a z) >>= _) σ).support at hr
    rw [onBook_bind, onBook_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind] at hr
    exact ih _ _ (by rw [did_runs]; exact h) r hr
theorem pad_support {S K} (h : a.transcript.task = .batch S key K) (f x) (s : State G) :
    ∀ r ∈ (onBook G.caps g (pad a f x s) σ).support, r.2 = σ ∨ (f.holds (s.last a) ∧ s.Last a) ∧ ∃ y ∈ (onBook G.caps g (Sim.calls
      a.transcript.task.row key a.own.1 (a.transcript.past.headD {}).request.1 (a.transcript.past.headD {}).request.2 (s.secrets a) (putOff s a.transcript f.step)) σ).support,
        r.2 = y.2 := by
  obtain ⟨j, ⟨t, past⟩, own, log, wait, kept⟩ := a
  obtain rfl : t = _ := h
  intro r hr
  simp only [pad] at hr
  split_ifs at hr with c <;> simp only [onBook_bind, onBook_boxed, onBook_pure, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  · obtain ⟨y, hy, _, -, rfl⟩ := hr; exact .inr ⟨c, y, hy, rfl⟩
  · obtain ⟨_, -, rfl⟩ := hr; exact .inl rfl

variable {p : Passed' G} {γ : Gap G} {l : List KeyState} {B : List (ℕ × Bytes)} {S : Finset (Party G)} {K : Size}
/-- The calls before a step on the transcript d, in a phase that began with d₀. The run a₁ of s' has sent this step. -/
theorem calls_noted (hG : G.Ok) (W : Well w g s ds) (W' : Well w g s' ds) (J : Joined g w s ds p γ l) (hC : (w.crowds ds)[C.no]? = some C)
    (ht : C.t = .batch S key K) (h : Booked ds s' (l, B)) (u : C.Under d) (h3 : 3 ≤ C.at d) {x : Step} {ts msg tot}
    (sg : s'.Signed (d.upto (C.len + 3))) (ss : (key.keyNo, d.upto (C.len + 3), C.msg d, C.mu g d key) ∈ s'.sessions)
    {x₀ : Step} (sent : SentIn s' (d.upto (C.len + 3)) C.no (· = x₀)) (hw : ∀ A img, x = .w A img → ts = C.ts d ∧ msg = C.msg d)
    (hv : ∀ cs, x = .testValue cs → x₀ = x ∧ ∀ τ, cs τ ≠ none → τ ∈ C.ts d)
    (hb : ∀ tv, x = .accept tv → ∀ τ v, tv τ = some v → τ ∈ C.ts d ∧ (if (C.rep d 3).fast then C.at d = 6 ∧ s'.Done d ∧ ∃ tv', x₀ = .release tv' ∧ tv' τ = some v else x₀ = x) ∧
      ∀ k ∈ l[key.keyNo]?, ∀ T ∈ k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ), ∀ mu w q c y, T.stage = .gated mu w q c y → v = y) :
    ∀ y ∈ (onBook G.caps g (each 32 fun τ : Fin 32 => Sim.one C.t.row key C.no ts msg tot x τ) (l, B)).support, Booked ds s' y.2 := by
  set d₀ := d.upto (C.len + 3) with hd₀
  have a3 : C.at d₀ = 3 := Crowd.at_upto h3
  have begins {τ} (hτ : τ ∈ C.ts d) : Begins C τ d₀ key := ⟨u.upto 3, a3, Crowd.ts_pre (d.pre_upto _) a3.ge ▸ hτ, S, K, ht⟩
  have still {σ : Kept} {of b i} (n : Booked ds s' σ) : ∀ y ∈ (onBook G.caps g (pure (0 : OutputShares)) σ).support,
      Booked ds s' y.2 ∧ Others of b i σ.1 y.2.1 := fun y hy => (PMF.mem_support_pure_iff ..).1 hy ▸ ⟨n, .refl _ _ _ _⟩
  have mapped {β : Type} {q : Over β} {e : β → OutputShares} {σ} {E : Kept → Prop} (h : ∀ y ∈ (onBook G.caps g q σ).support, E y.2) :
      ∀ y ∈ (onBook G.caps g (e <$> q) σ).support, E y.2 := fun y hy => by
    rw [onBook_map, PMF.mem_support_map_iff] at hy; obtain ⟨z, hz, rfl⟩ := hy; exact h z hz
  intro y hy
  refine (each_keeps _ g 32 _ (fun n σ => Booked ds s' σ ∧ ∀ k', σ.1[key.keyNo]? = some k' → ∃ k, l[key.keyNo]? = some k ∧
    k.live = k'.live ∧ ∀ τ < 32, n ≤ τ → k'.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ) = k.tries.get (8 * C.no + τ / 4) (.ofNat 4 τ))
    _ ⟨h, fun k' e => ⟨k', e, rfl, fun _ _ _ => rfl⟩⟩ (fun ⟨τ, h32⟩ σ ⟨n, m⟩ z hz => ?_) y hy).1
  suffices e : Booked ds s' z.2 ∧ Others key.keyNo (8 * C.no + τ / 4) (.ofNat 4 τ) σ.1 z.2.1 from ⟨e.1, fun k' e' => by
    obtain ⟨k₁, e₁, -, -, b₁, c₁⟩ := e.2 _ k' e'
    obtain ⟨k, a, c, d⟩ := m k₁ e₁
    exact ⟨k, a, c.trans b₁, fun τ' h32' le => (c₁ _ _ fun q => by have := (place_inj h32 h32' q.2.1 q.2.2).2; dsimp only at le; omega).trans
      (d τ' h32' (by dsimp only at le ⊢; omega))⟩⟩
  revert z
  unfold Sim.one; dsimp only
  split
  · obtain ⟨rfl, rfl⟩ := hw _ _ rfl
    split_ifs with hτ
    swap; · exact still n
    refine mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (commit_call n fun k' pk t hk hl => ?_)
    obtain ⟨k, a, c, -⟩ := m k' hk
    obtain ⟨k₀, a', -, lv, -⟩ := J.has_key hG W hC (.inl ⟨K, ht⟩)
    cases a.symm.trans a'
    cases (hl.symm.trans c.symm).trans lv
    exact ⟨C.no, τ, d₀, h32, rfl, rfl, begun_of hC (begins hτ) ss sg, nofun⟩
  · rename_i cs
    rcases e : cs τ with _ | c₀
    · exact still n
    refine mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (test_call n fun mu o => ?_)
    obtain ⟨a, ha, h1, h2, h3, y, hy, e'⟩ := sent
    exact ⟨C.no, τ, d₀, h32, rfl, rfl, (o.at hG W' hC h32 (begins ((hv cs rfl).2 τ (by simp [e]))) sg).1,
      fun c hc => ⟨a, ha, h1, h2, h3, y, hy, cs, e'.trans (hv cs rfl).1, Option.some.inj hc ▸ e⟩⟩
  · rename_i tv
    rcases e : tv τ with _ | v
    · exact still n
    obtain ⟨hτ, how, val⟩ := hb tv rfl τ v e
    refine mapped (E := fun z => _ ∧ Others _ _ _ σ.1 z.1) (release_call n fun k' T mu v' q c hk hT st o => ?_)
    obtain ⟨bg, t⟩ := o.at hG W' hC h32 (begins hτ) sg
    have len := (u.upto 3).length
    have hd : d₀.past.headD {} = C.rep d 3 := by
      rw [← Crowd.rep_pre (d.pre_upto _) a3.ge (by decide), ← hd₀, List.headD_eq_head?_getD, List.head?_eq_getElem?, ← List.getD_eq_getElem?_getD,
        UpBrief.past_rep (d := d₀) (u.upto 3) (by omega), a3]
    refine ⟨d₀, bg, ?_⟩
    rw [hd]
    obtain ⟨k, a, -, e'⟩ := m k' hk
    obtain rfl := val k a T ((e' τ h32 le_rfl).symm.trans hT) _ _ _ _ _ st
    obtain ⟨a₁, ha, h1, h2, h3, y, hy, e''⟩ := sent
    split_ifs at how ⊢
    · obtain ⟨r₃, r₂, r₁, e⟩ : ∃ r₃ r₂ r₁, d.past = r₃ :: r₂ :: r₁ :: d₀.past := by
        have := u.length; have h5 := how.1
        rcases hp : d.past with _ | ⟨r₃, _ | ⟨r₂, _ | ⟨r₁, t⟩⟩⟩ <;> rw [hp] at this <;> simp only [List.length_cons, List.length_nil] at this
        any_goals omega
        exact ⟨r₃, r₂, r₁, by rw [hd₀, Transcript.upto, hp, show (r₃ :: r₂ :: r₁ :: t).length - (C.len + 3) = 3 by simp only [List.length_cons]; omega]; rfl⟩
      obtain ⟨-, dn, tv', e1, e2⟩ := how
      exact ⟨⟨r₁, r₂, r₃, e ▸ dn⟩, t c rfl, a₁, ha, h1, h2, h3, y, hy, tv', e''.trans e1, e2⟩
    · exact ⟨a₁, ha, h1, h2, h3, y, hy, tv, e''.trans how, e⟩
  · exact still n
end MoulinHelped.Strong
