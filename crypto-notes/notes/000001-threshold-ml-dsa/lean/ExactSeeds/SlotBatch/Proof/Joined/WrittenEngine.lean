import ExactSeeds.SlotBatch.Proof.Joined.WrittenPrep
import ExactSeeds.SlotBatch.Proof.Joined.TidyCalls
/-! # The simulated engine makes offers with openings that can occur -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Lined
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Hash Adv Both user front simulator)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {Q : Type} {R : Q → Type} {P : Q → Prop}
  {back : J.Back h Q R} {k : Heads J.E}

variable (P back k) in
/-- The calls of the back are fit, for offers with the request of their name and openings that can occur. -/
structure Backs : Prop where
  offer : ∀ y : J.Offer h, Fair J.D.batch J.π.reading k y.rid y.z.1.r y.z.2 → Safe P (fun _ => True) (back.offer y)
  go : ∀ g y B, Safe P (fun _ => True) (back.go g y B)
  spoil : ∀ rid B held, Safe P (fun _ => True) (back.spoil rid B held)

variable {ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop} {want : Option J.E.Dg}
theorem ends_fair {s : J.E.Func} {pages : J.Pages h} (ok : PagesFair J.π.reading k pages) {T r g e y} (f : Ends s pages T r g e y) :
    Fair J.D.batch J.π.reading k y.rid y.z.1.r y.z.2 := by
  obtain ⟨page, hp, ms, m, -, -, -, -, z, -⟩ := f
  rw [z]
  exact (ok _ _ hp).note _ _ _ _ _ _ rfl
section
variable (b : Backs P back k) (he : ∀ T r g e y, ends T r g e y → Fair J.D.batch J.π.reading k y.rid y.z.1.r y.z.2)
include b he
theorem fair_answers (z : J.E.Hash) (d) : Safe P (fun _ => True) (answers back ends z d) := by
  unfold answers
  split
  · trivial
  refine Safe.map ?_
  cases z with
  | chain r g e =>
    rw [fresh]
    split
    · rename_i c
      exact (b.offer _ (he _ _ _ _ _ c.choose_spec)).seq fun _ _ _ => trivial
    · exact fun _ _ => trivial
  | _ => exact fun _ _ => trivial
theorem fair_run {α : Type} {p : Prog J.E.Hash (Hash.Ans J.E) (α × Prep.State J.E (J.ρ h))} {post}
    (hp : Safe (fun _ => True) post p) (d) : Safe P (fun y => post y.1) (p.serve (answers back ends) d) :=
  (hp.serve (I := fun _ => True) (fun z d _ _ => fair_answers b he z d) trivial).weaken fun _ y => y.1
theorem fair_user (c : J.E.User) (d : J.Desk h) {post : J.E.Func → Prop}
    (hp : Safe (fun _ => True) (fun y => post y.2) (user J.X c d.state.1)) :
    Safe P (fun y => post y.2.state.1) (base back ends want (.inl c) d) := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  exact Safe.map (fair_run b he (post := fun y => post y.2.1) (Safe.map hp) _)
theorem fair_ask (c : Prep.Ask J.E (J.ρ h)) (hc : AskFair J.π.reading k c) (d : J.Desk h) :
    Safe P (fun y => heads y.2.state.1 = heads d.state.1) (base back ends want (.inr c) d) := by
  obtain ⟨⟨s, v⟩, T, o, w⟩ := d
  have plain (c : Prep.Ask J.E (J.ρ h)) (s' v') (e : heads s' = heads s) := fair_run b he
    ((heads_preparing (L := J.π.reading) (B := J.D.batch) (A := J.D.A) J.matching c s' v').weaken fun _ q => q.trans e) (T, o)
  cases c with
  | draw rid z named gives =>
    simp only [base]
    split
    · refine Safe.ite (fun _ => Safe.seq ?_ fun g => (b.go ..).seq fun _ => rfl) fun _ => rfl
      cases Option.filter _ want
      exacts [b.offer _ hc, Safe.pure trivial]
    · exact rfl
  | spoil rid =>
    simp only [base]
    split
    · have n := fun s' R' => heads_note (s' := s') (R' := R') ‹s.records _ = some _›
      exact Safe.ite (fun _ => (b.spoil ..).seq fun _ => Safe.map (plain (.spoil rid) _ _ (by exact n _ _ rfl rfl rfl))) fun _ =>
        Safe.map (plain (.spoil rid) _ _ rfl)
    · exact Safe.map (plain (.spoil rid) _ _ rfl)
  | hash z => exact Safe.map (plain (.hash z) _ _ rfl)
  | fix t => exact Safe.map (plain (.fix t) _ _ rfl)
  | points => exact Safe.map (plain .points _ _ rfl)
  | go i n => exact Safe.map (plain (.go i n) _ _ rfl)
  | look => exact Safe.map (plain .look _ _ rfl)
  | take i n => exact Safe.map (plain (.take i n) _ _ rfl)
  | judge i n y => exact Safe.map (plain (.judge i n y) _ _ rfl)
theorem fair_served {α : Type} {p : Prep.Acts (G := J.E) (Prep.Design.dealing h) α} {post} (hp : Safe (AskFair J.π.reading k) post p)
    {d : J.Desk h} (e : heads d.state.1 = k) :
    Safe P (fun y => post y.1 ∧ heads y.2.state.1 = k)
      ((p.via fun y => call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)).serve (base back ends want) d) := by
  rw [serve_via]
  exact hp.serve (I := fun d : J.Desk h => heads d.state.1 = k) (fun c d hc e => by
    rw [serve_call]; exact (fair_ask b he c hc d).weaken fun _ q => q.trans e) e
end

/-- A call of the engine other than a start keeps inputs and requests. -/
theorem fair_simulate (sound : J.D.batch.Sound) {w : J.Inner h} (b : Backs P back (heads w.desk.state.1)) (ok : PagesFair J.π.reading (heads w.desk.state.1) w.pages)
    (c : J.E.Call) (n : ∀ i x p, c ≠ .start i x p) :
    Safe P (fun y => heads y.2.desk.state.1 = heads w.desk.state.1 ∧ PagesFair J.π.reading (heads w.desk.state.1) y.2.pages)
      (simulate back c w) := by
  have he := fun T r g e y => ends_fair (s := w.desk.state.1) ok (T := T) (r := r) (g := g) (e := e) (y := y)
  refine Safe.map ((Safe.serve₂ (I := fun pages (d : J.Desk h) => heads d.state.1 = heads w.desk.state.1 ∧
    PagesFair J.π.reading (heads w.desk.state.1) pages) (safe_front J.X J.matching c w.sim) (fun x pages d hx ⟨e, f⟩ => ?_)
    ⟨rfl, ok⟩).weaken fun _ q => q.2)
  rcases x with u | a
  · dsimp only
    rw [serve_map, serve_call]
    refine Safe.map ((fair_user b he u d (post := (heads · = heads d.state.1)) (heads_user _ _ _ ?_)).weaken fun _ q => ⟨q.trans e, f⟩)
    rintro i x p rfl
    exact n _ _ _ hx
  · dsimp only
    obtain ⟨y, hy, g, eq, r⟩ | ⟨g, eq, r⟩ := fair_simulator (A := J.D.A) sound J.matching a f <;> rw [eq]
    · refine (fair_served b he (p := .ask y g) (post := fun r => r.2 = pages) ⟨hy, fun x => ?_⟩ e).weaken fun _ q => ⟨q.2, q.1 ▸ f⟩
      obtain ⟨_, t⟩ := r x; rw [t]; exact rfl
    · obtain ⟨⟨s, v⟩, T, o, u⟩ := d
      exact (fair_served b he (r _ ((heads_bare s).trans e)) (d := ⟨(s, v), T, o, u⟩) e).weaken fun _ q => ⟨q.2, q.1⟩
/-- A start adds at most a name for its input. -/
theorem fair_start {w : J.Inner h} (b : Backs P back (heads w.desk.state.1)) (ok : PagesFair J.π.reading (heads w.desk.state.1) w.pages)
    (i x p) : Safe P (fun y => Adds J.X x (heads w.desk.state.1) (heads y.2.desk.state.1) ∧ y.2.pages = w.pages)
      (simulate back (.start i x p) w) := by
  have he := fun T r g e y => ends_fair (s := w.desk.state.1) ok (T := T) (r := r) (g := g) (e := e) (y := y)
  have only : Safe (· = Sum.inl (User.start i x p)) (fun _ => True) (SeedEngine.Setting.frontBy J.X J.matching J.sampled (.start i x p) w.sim) := by
    refine ⟨rfl, fun a => ?_⟩
    rcases a with _ | ⟨rid, n⟩
    · trivial
    · refine Safe.map (Safe.via (P := fun _ => False) ?_ fun _ f => f.elim)
      rw [simulator]
      split
      · trivial
      · exact fun _ _ => trivial
  refine Safe.map ?_
  unfold layers
  refine (Safe.serve₂ (I := fun pages (d : J.Desk h) => Adds J.X x (heads w.desk.state.1) (heads d.state.1) ∧
    pages = w.pages) only (fun y pages d hy ef => ?_) ⟨⟨fun _ _ => id, fun _ _ => .inl⟩, rfl⟩).weaken fun _ q => q.2
  obtain ⟨e, f⟩ := ef
  subst hy
  dsimp only
  rw [serve_map, serve_call]
  refine Safe.map ((fair_user b he _ d (post := fun s => Adds J.X x (heads d.state.1) (heads s)) (heads_start ..)).weaken
    fun _ q => ⟨⟨fun _ _ a => q.1 _ _ (e.1 _ _ a), fun _ _ a => (q.2 _ _ a).elim (e.2 _ _) .inr⟩, f⟩)
end ExactSeeds.SlotBatch.Joined.Proof.Lined
