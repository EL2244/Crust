import Refine.StatelessKeygen.Proof.OnceSteps
/-! # The ban, the bound list and complaints -/
noncomputable section
namespace Refine.StatelessKeygen.Once
open Common Rust Classical
open nunatak_stateless (Abort)

variable {E : Setting}
/-- What holds of each step and of refusals, and passes back over a step that goes on, holds of each request. -/
theorem requests {P : Party → Out Reply → Prop} (hs : ∀ p s, P p (E.step p s)) (no : ∀ p a, P p (.error a, p))
    (on : ∀ p s r q y, E.step p s = (.ok r, q) → r.GoesOn → P q y → P p y) (p : Party) (rq : Request) : P p (E.request p rq) := by
  have all : ∀ (l : List Step) (p : Party), P p (E.steps p l) := by
    intro l
    induction l with
    | nil => exact fun p => no ..
    | cons s l ih =>
      intro p
      cases l with
      | nil => exact hs ..
      | cons t l =>
        have h := hs p s
        rw [Setting.steps]
        · split
          · rename_i r q e
            split_ifs with g
            exacts [on p s r q _ e g (ih q), e ▸ h]
          · exact h
        · nofun
  cases rq
  · exact hs ..
  · simp only [Setting.request, Setting.onView]
    split
    · split_ifs
      · exact no ..
      · split
        · exact no ..
        · split_ifs
          exacts [hs .., no ..]
    · exact no ..
  · exact all ..
/-- A reply comes from one step of the request, on a state that steps which go on have led to. -/
theorem last_step {I : Party → Prop} {p : Party} {rq : Request} {r p'} (h : I p)
    (on : ∀ q, ∀ s ∈ rq.stepList, ∀ x q', I q → E.step q s = (.ok x, q') → x.GoesOn → I q')
    (e : E.request p rq = (.ok r, p')) : ∃ s ∈ rq.stepList, ∃ q, I q ∧ E.step q s = (.ok r, p') := by
  have all : ∀ (l : List Step) (p : Party), I p → (∀ q, ∀ s ∈ l, ∀ x q', I q → E.step q s = (.ok x, q') → x.GoesOn → I q') →
      E.steps p l = (.ok r, p') → ∃ s ∈ l, ∃ q, I q ∧ E.step q s = (.ok r, p') := by
    intro l
    induction l with
    | nil => exact fun _ _ _ => nofun
    | cons s l ih =>
      intro p h on e
      cases l with
      | nil => exact ⟨s, by simp, p, h, e⟩
      | cons t l =>
        rw [Setting.steps] at e
        · split at e
          · rename_i x q g
            split_ifs at e with c
            · obtain ⟨a, m, b⟩ := ih q (on p s (by simp) x q h g c) (fun q a m => on q a (by simp [m])) e
              exact ⟨a, by simp [m], b⟩
            · exact ⟨s, by simp, p, h, g.trans e⟩
          · exact ⟨s, by simp, p, h, e⟩
        · nofun
  cases rq
  · exact ⟨_, by simp [Request.stepList], p, h, e⟩
  · simp only [Setting.request, Setting.onView] at e
    split at e
    · split_ifs at e
      · cases e
      · split at e
        · cases e
        · split_ifs at e
          exacts [⟨_, by simp [Request.stepList], p, h, e⟩, nomatch e]
    · cases e
  · exact all _ p h on e
theorem stays_of {p q : Party} {s r} (e : E.step p s = (.ok r, q)) : Stays p q := by
  have := (step E p s).1
  rwa [e] at this
theorem stop_cases {f : Found} {L j r} (h : f.stop L j = some r) : (∃ c ∈ f.complaint, r = .complaint c) ∨ ∃ m, r = .missing m := by
  unfold Found.stop at h
  cases c : f.complaint <;> simp only [c, Option.map_none, Option.map_some, Option.none_or, Option.some_or] at h
  · split_ifs at h; cases h; exact .inr ⟨_, rfl⟩
  · cases h; exact .inl ⟨_, rfl, rfl⟩
theorem map_ok {α β : Type} {x : Except Abort α} {f : α → β} {b} (h : x.map f = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x <;> cases h; exact ⟨_, rfl, rfl⟩
theorem hellos_same (p : Party) (hs) : (E.onHellos p hs).2 = { p with served := (E.onHellos p hs).2.served } := by
  unfold Setting.onHellos
  split_ifs
  · refine fold_rel (fun a b : List Hello × Party => b.2 = { a.2 with served := b.2.served }) (fun _ => rfl)
      (fun _ _ _ a b => by rw [b, a]) _ (fun y h => ?_) hs ([], p)
    split_ifs
    · cases e : E.serve y.2 h
      · rfl
      · exact serve_same E e
    · rfl
  · rfl
theorem hellos_reply (p : Party) (hs r) (e : (E.onHellos p hs).1 = .ok r) : ∃ a b, r = .deal a b := by
  unfold Setting.onHellos at e
  split_ifs at e
  obtain ⟨x, -, rfl⟩ := map_ok e
  exact ⟨_, _, rfl⟩
theorem ending_view (p : Party) (f r s) : (E.ending p f r s).2.view = p.view ∧
    ∀ g ∈ (E.ending p f r s).2.final, g ∈ p.final ∨ g = f := by
  unfold Setting.ending
  dsimp only
  split_ifs
  · exact ⟨rfl, fun _ h => .inl h⟩
  · split
    exacts [⟨rfl, fun _ h => .inl h⟩, ⟨rfl, fun _ h => .inr (Option.some.inj h).symm⟩]
theorem derive_kd0 {L b r f} (e : E.derive L b r = .ok f) : f.kd0 = E.kd0 (E.lambda L) := by
  unfold Setting.derive at e
  split_ifs at e
  obtain ⟨x, -, rfl⟩ := map_ok e
  rfl

/-! ## The ban -/

def Silent (p : Party) (y : Out Reply) : Prop :=
  p.Banned → p.view = none → y.2.view = none ∧ ∀ r, y.1 = .ok r → ¬ r.GoesOn ∧ ∀ s, r ≠ .proofSig s
theorem silent_step (p : Party) (s : Step) : Silent p (E.step p s) := fun b n => by
  have mk : ∀ r, (.ok p.marks : Except Abort Reply) = .ok r → ¬ r.GoesOn ∧ ∀ s, r ≠ .proofSig s := by
    rintro _ ⟨⟩; exact ⟨nofun, nofun⟩
  have st {f : Found} {L j x} (h : f.stop L j = some x) : ∀ r, (.ok x : Except Abort Reply) = .ok r →
      ¬ r.GoesOn ∧ ∀ s, r ≠ .proofSig s := by
    rintro _ ⟨⟩
    rcases stop_cases h with ⟨_, -, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨nofun, nofun⟩
  cases s with
  | commit | prove | ends | signProof | cubes | key | final =>
    simp only [Setting.step, Setting.onCommit, Setting.onProve, Setting.onEnds, Setting.onSignProof, Setting.onCubes,
      Setting.onKey, Setting.onFinal, Setting.onView, n]
    exact ⟨trivial, nofun⟩
  | start => exact ⟨n, fun r e => by obtain ⟨_, -, rfl⟩ := map_ok e; exact ⟨nofun, nofun⟩⟩
  | marks => exact ⟨n, mk⟩
  | hellos hs =>
    exact ⟨by rw [Setting.step, hellos_same]; exact n, fun r e => by
      obtain ⟨_, _, rfl⟩ := hellos_reply p hs r e; exact ⟨nofun, nofun⟩⟩
  | list =>
    simp only [Setting.step, Setting.onList]
    split_ifs with c1 c2 c3 c4
    · exact ⟨n, mk⟩
    · exact ⟨n, nofun⟩
    · split
      · exact ⟨n, st ‹_›⟩
      · exact absurd ⟨‹_›, b⟩ c4
    all_goals exact ⟨n, nofun⟩
  | forward =>
    simp only [Setting.step, Setting.onForward]
    split_ifs
    · exact ⟨n, mk⟩
    · exact ⟨n, nofun⟩
    · split
      · exact ⟨n, nofun⟩
      · rename_i q e
        exact ⟨by rw [serve_same E e]; exact n, fun r e => by obtain ⟨_, -, rfl⟩ := map_ok e; exact ⟨nofun, nofun⟩⟩
    · exact ⟨n, nofun⟩
  | tags P W =>
    refine ⟨n, fun r e => ?_⟩
    simp only [Setting.step, Setting.onTags] at e
    split at e
    · cases e
    · split_ifs at e
      cases g : E.gives p.disk _ P W true <;> rw [g] at e <;> cases e
      exact ⟨nofun, nofun⟩
  | repair =>
    simp only [Setting.step, Setting.onRepair]
    split_ifs
    · exact ⟨n, mk⟩
    · split
      · exact ⟨n, st ‹_›⟩
      · exact ⟨n, nofun⟩
      · refine ⟨(ending_view ..).1.trans n, fun r e => ?_⟩
        obtain ⟨-, g, _, _, rfl⟩ := (ending E ..).2 r e
        exact ⟨g, nofun⟩
    all_goals exact ⟨n, nofun⟩
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith]
    split
    · exact ⟨n, fun r e => by obtain ⟨_, -, rfl⟩ := map_ok e; exact ⟨nofun, nofun⟩⟩
    · exact ⟨n, nofun⟩
theorem silent (p : Party) (rq : Request) : Silent p (E.request p rq) :=
  requests silent_step (fun _ _ _ n => ⟨n, nofun⟩) (fun p s r q y e g _ b n => by
    have := (silent_step (E := E) p s b n).2 r (by rw [e])
    exact absurd g this.1) p rq

theorem viewless (p : Party) (rq : Request) (b : p.Banned) (n : p.view = none) {r} (e : (E.request p rq).1 = .ok r) :
    ∃ s ∈ rq.stepList, ¬ s.OnView ∧ E.step p s = E.request p rq := by
  have e' : E.request p rq = (.ok r, (E.request p rq).2) := by rw [← e]
  obtain ⟨s, m, q, rfl, g⟩ := last_step (I := (· = p)) rfl (fun q s _ x q' a g c => by
    subst a
    exact absurd c ((silent_step (E := E) q s b n).2 x (by rw [g])).1) e'
  refine ⟨s, m, fun v => ?_, g.trans e'.symm⟩
  cases s <;> first | exact v | skip
  all_goals
    simp only [Setting.step, Setting.onCommit, Setting.onProve, Setting.onEnds, Setting.onSignProof, Setting.onCubes,
      Setting.onKey, Setting.onFinal, Setting.onView, n] at g
    cases g

/-! ## The bound list -/

def Bound (E : Setting) (p : Party) (y : Out Reply) : Prop := ∀ m ∈ p.disk.commits,
  (∀ f ∈ y.2.final, f ∈ p.final ∨ f.kd0 = E.kd0 (E.lambda m.1)) ∧ ∀ r, y.1 = .ok r → OnList E (E.lambda m.1) p y.2 r
theorem Bound.of {p q : Party} {x : Except Abort Reply} (f : q.final = p.final)
    (h : ∀ m ∈ p.disk.commits, ∀ r, x = .ok r → (r.GoesOn → ∃ v ∈ q.view, E.lambda v.list = E.lambda m.1) ∧ match r with
      | .accept s _ => E.sig p.sk p.disk.me "accept" (E.lambda m.1) = .ok s
      | .commit s _ => ∀ x ∈ s, E.sig p.sk p.disk.me "commit" (E.lambda m.1) = .ok x
      | .forward w => w.list = E.lambda m.1
      | _ => True) : Bound E p (x, q) := fun m hm =>
  ⟨fun _ g => .inl (f ▸ g), fun r e => ⟨(h m hm r e).1, fun _ g => .inl (f ▸ g), (h m hm r e).2⟩⟩
theorem Bound.no {p q : Party} {a} (f : q.final = p.final) : Bound E p (.error a, q) := .of f fun _ _ _ => nofun
theorem here {p : Party} {Λ} (h : ¬ E.Elsewhere p Λ) {m} (hm : m ∈ p.disk.commits) : Λ = E.lambda m.1 :=
  by_contra fun n => h ⟨m, hm, Ne.symm n⟩
theorem Bound.onView {p : Party} {f : View → Out Reply}
    (h : ∀ v, p.view = some v → ¬ E.Elsewhere p (E.lambda v.list) → Bound E p (f v)) : Bound E p (E.onView p f) := by
  unfold Setting.onView
  split
  · split_ifs with c
    exacts [.no rfl, h _ ‹_› c]
  · exact .no rfl
theorem Bound.stop {p q : Party} {f : Found} {L j x} (h : f.stop L j = some x) (e : q.final = p.final) : Bound E p (.ok x, q) :=
  .of e fun _ _ _ g => by
    cases g
    rcases stop_cases h with ⟨_, -, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨nofun, trivial⟩
theorem Bound.ending {p q : Party} {L b r f s t} (e : q.final = p.final) (d : E.derive L b t = .ok f)
    (c : ¬ E.Elsewhere p (E.lambda L)) : Bound E p (E.ending q f r s) := fun m hm => by
  have k : ∀ g ∈ (E.ending q f r s).2.final, g ∈ p.final ∨ g.kd0 = E.kd0 (E.lambda m.1) := fun g hg =>
    ((ending_view ..).2 g hg).imp (e ▸ id) fun x => by rw [x, derive_kd0 d, here c hm]
  refine ⟨k, fun x g => ?_⟩
  obtain ⟨-, n, _, _, rfl⟩ := (Once.ending E ..).2 x g
  exact ⟨nofun, k, trivial⟩
theorem bound_step (p : Party) (s : Step) : Bound E p (E.step p s) := by
  have mk : Bound E p (.ok p.marks, p) := .of rfl fun _ _ _ g => by cases g; exact ⟨nofun, trivial⟩
  cases s with
  | start => exact .of rfl fun _ _ r e => by obtain ⟨_, -, rfl⟩ := map_ok e; exact ⟨nofun, trivial⟩
  | marks => exact mk
  | hellos hs =>
    exact Bound.of (x := (E.onHellos p hs).1) (q := (E.onHellos p hs).2) (by rw [hellos_same]) fun _ _ r e => by
      obtain ⟨_, _, rfl⟩ := hellos_reply p hs r e; exact ⟨nofun, trivial⟩
  | list L =>
    simp only [Setting.step, Setting.onList]
    split_ifs with c1 c2 c3 c4
    · exact mk
    · exact .no rfl
    · split
      · exact .stop ‹_› rfl
      · refine .of rfl fun m hm r e => ?_
        obtain ⟨s, g, rfl⟩ := map_ok e
        refine ⟨fun _ => ⟨_, rfl, ?_⟩, here c3 hm ▸ g⟩
        rw [← here c3 hm]
        cases v : Option.filter _ _
        · rfl
        · simpa using (Option.filter_eq_some_iff.1 v).2
    all_goals exact .no rfl
  | forward L h =>
    simp only [Setting.step, Setting.onForward]
    split_ifs with c1 c2
    · exact mk
    · exact .no rfl
    · split
      · exact .no rfl
      · rename_i q e
        refine .of (by rw [serve_same E e]) fun m hm r g => ?_
        obtain ⟨w, k, rfl⟩ := map_ok g
        unfold Setting.forward at k
        split at k
        · obtain ⟨_, -, rfl⟩ := map_ok k
          exact ⟨nofun, here c2 hm⟩
        · cases k
    · exact .no rfl
  | commit c o ws =>
    refine .onView fun v _ h => ?_
    dsimp only
    by_cases c1 : p.Banned ∨ ∃ x ∈ c, ¬ E.Certifies p.disk.named (E.lambda v.list) x
    · rw [if_pos c1]; exact .no rfl
    rw [if_neg c1]
    by_cases c2 : o.length ≠ 5635 ∨ ¬ Fit 1 ws
    · rw [if_pos c2]; exact .no rfl
    rw [if_neg c2]
    refine .of rfl fun m hm r e => ?_
    obtain ⟨s, g, rfl⟩ := map_ok e
    refine ⟨fun _ => ⟨_, rfl, by rw [← here h hm]; split_ifs <;> rfl⟩, fun x hx => ?_⟩
    cases hx
    split_ifs at g
    · obtain ⟨_, k, ⟨⟩⟩ := map_ok g
      exact here h hm ▸ k
    · cases g
  | prove o ws =>
    refine .onView fun v _ h => ?_
    dsimp only
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c]; exact .no rfl
    · rw [if_neg c]
      exact .of rfl fun m hm r e => by
        cases e; exact ⟨fun _ => ⟨_, rfl, by rw [← here h hm]; split_ifs <;> rfl⟩, trivial⟩
  | ends =>
    refine .onView fun v _ h => ?_
    dsimp only
    split_ifs
    · exact .of rfl fun _ _ _ e => by cases e; exact ⟨nofun, trivial⟩
    · split
      exacts [.no rfl, .of rfl fun m hm r e => by cases e; exact ⟨fun _ => ⟨_, rfl, here h hm⟩, trivial⟩]
    · exact .no rfl
  | signProof =>
    refine .onView fun v _ h => .of rfl fun _ _ r e => ?_
    cases g : v.proof <;> rw [g] at e
    · cases e
    · obtain ⟨_, -, rfl⟩ := map_ok e; exact ⟨nofun, trivial⟩
  | cubes =>
    refine .onView fun v _ h => ?_
    dsimp only
    split_ifs
    exacts [.no rfl, .of rfl fun m hm r e => by cases e; exact ⟨fun _ => ⟨_, rfl, here h hm⟩, trivial⟩, .no rfl]
  | key =>
    refine .onView fun v _ h => ?_
    dsimp only
    split_ifs
    · exact .no rfl
    · split
      exacts [.no rfl, .of rfl fun m hm r e => by cases e; exact ⟨fun _ => ⟨_, rfl, here h hm⟩, trivial⟩]
  | final =>
    refine .onView fun v _ h => ?_
    split_ifs
    · exact .no rfl
    · split
      · exact .no rfl
      · rename_i f r e
        simp only [bind, Except.bind] at e
        split at e
        · cases e
        · split at e
          · cases e
          · cases e; exact .ending rfl ‹_› h
  | tags P W =>
    refine .of rfl fun _ _ r e => ?_
    split at e
    · cases e
    · split_ifs at e
      cases g : E.gives p.disk _ P W true <;> rw [g] at e <;> cases e
      exact ⟨nofun, trivial⟩
  | repair =>
    simp only [Setting.step, Setting.onRepair]
    split_ifs with c1 c2 c3
    · exact mk
    · split
      exacts [.stop ‹_› rfl, .no rfl, .ending rfl ‹_› c3]
    all_goals exact .no rfl
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith]
    split
    · exact .of rfl fun _ _ r e => by obtain ⟨_, -, rfl⟩ := map_ok e; exact ⟨nofun, trivial⟩
    · exact .no rfl
theorem bound (p : Party) (rq : Request) : Bound E p (E.request p rq) :=
  requests bound_step (fun _ _ => .no rfl) (fun p s r q y e _ h m hm => by
    have st := stays_of e
    have a := (bound_step (E := E) p s m hm).1
    rw [e] at a
    obtain ⟨h1, h2⟩ := h m (st.commits m hm)
    have k : ∀ f ∈ y.2.final, f ∈ p.final ∨ f.kd0 = E.kd0 (E.lambda m.1) := fun f hf => (h1 f hf).elim (a f) .inr
    refine ⟨k, fun x g => ⟨(h2 x g).1, k, ?_⟩⟩
    have := (h2 x g).2.2
    cases x <;> simp only [st.head.1, st.head.2.2.2.1] at this ⊢ <;> exact this) p rq

end Refine.StatelessKeygen.Once
