import ExactSeeds.Robust.Proof.Join.EngineHollow
/-! # Calls of the preparation that do not reach the ideal game -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Backs
open Classical Finset Function Setup
open Common hiding law
open SlotBatch.Joined.Proof.Backs (Twin Near)
open SeedEngine.Setting (put user adversary User)

section Runs
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {Q α : Type} {R : Q → Type} (back : J.Back h Q R)
  (ends : J.Table → ℕ → J.E.Dg → J.E.Str → J.Offer h → Prop) (want : Option J.E.Dg) (d : J.Desk h)
/-- Code of the preparation over the oracle of batches. -/
def atop (p : Prog J.E.Hash (SeedEngine.Setting.Hash.Ans J.E) (α × SlotBatch.Prep.State J.E (J.ρ h))) : Prog Q R (α × J.Desk h) :=
  (fun y => (y.1.1, { d with state := y.1.2, table := y.2.1, offers := y.2.2 })) <$> p.serve (answers back ends) (d.table, d.offers)
theorem base_user (c : J.E.User) :
    base back ends want (.inl c) d = atop back ends d ((fun a => (a.1, a.2, d.state.2)) <$> user J.X c d.state.1) := rfl
theorem atop_pure (a : α) (s) : atop back ends d (pure (a, s)) = pure (a, { d with state := s }) := rfl
theorem atop_sample {β : Type} (l : PMF β) (f : β → α × SlotBatch.Prep.State J.E (J.ρ h)) :
    atop back ends d (f <$> sample l) = (fun b => ((f b).1, { d with state := (f b).2 })) <$> sample l := rfl
/-- Each digest with an offer is in use. -/
def Offered : Prop := ∀ g, d.offers g ≠ none → Used d g
/-- A new name or digest meets an old value in the step from `d` to `d₁`. -/
def Clashes (d₁ : J.Desk h) : Prop :=
  (∃ z v g, d.table z = none ∧ d₁.table z = some v ∧ outOf z v = some g ∧ (Used d g ∨ fieldOf z = some g)) ∨
    ∃ rid g, d.went rid = none ∧ d₁.went rid = some g ∧ ¬ (want = some g ∧ d.offers g = d₁.offers g) ∧ Used d g
end Runs

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {A : Mat} {bad : Prop} {cap : ℕ}
  {k : Clerk J h A} {ends : (J A).Table → ℕ → (J A).E.Dg → (J A).E.Str → (J A).Offer (h A) → Prop}
  {d d' : (J A).Desk (h A)} {x₀ : Ideal J h} {T : Tape G} {u : Ideal J h × Tape G × Unit}
variable (bad cap k ends x₀ T) in
/-- The relation within a call that began at the ideal game `x₀`. -/
def Half (d d' : (J A).Desk (h A)) (u : Ideal J h × Tape G × Unit) : Prop := Core bad cap k ends d d' u.1 ∧ Still x₀ u.1 ∧ u.2.1 = T
variable (bad cap k ends x₀ T) in
/-- The same between two calls of the preparation. -/
def Mid (d d' : (J A).Desk (h A)) (u : Ideal J h × Tape G × Unit) : Prop := Half bad cap k ends x₀ T d d' u ∧ Offered d
theorem Half.mono {bad' : Prop} (m : Half bad cap k ends x₀ T d d' u) (i : bad → bad') : Half bad' cap k ends x₀ T d d' u := ⟨m.1.mono i, m.2⟩
theorem Mid.mono {bad' : Prop} (m : Mid bad cap k ends x₀ T d d' u) (i : bad → bad') : Mid bad' cap k ends x₀ T d d' u := ⟨m.1.mono i, m.2⟩
/-- The records keep their marks of a spoil and of a first pass. -/
abbrev Kept (s s₁ : (J A).E.Func) : Prop := Near (fun _ B B₁ => (B₁.spoiled ↔ B.spoiled) ∧ (B.first ≠ none → B₁.first ≠ none)) s s₁
theorem Kept.of_eq {s s₁ : (J A).E.Func} (e : s₁.records = s.records) : Kept s s₁ := Near.of_eq e fun _ _ => ⟨.rfl, id⟩
theorem Mid.func (m : Mid bad cap k ends x₀ T d d' u) {s₁ s₁'} (n : Kept d.state.1 s₁) (hh : hollow s₁' = hollow s₁) :
    Mid bad cap k ends x₀ T { d with state := (s₁, d.state.2) } { d' with state := (s₁', d'.state.2) } u :=
  ⟨⟨m.1.1.near n ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ m.1.1.same.1 hh, m.1.2⟩, m.2⟩

variable {Q : Type} {R : Q → Type} {g : (x : Q) → Ideal J h × Tape G × Unit → PMF (R x × Ideal J h × Tape G × Unit)}
  {back : (J A).Back (h A) Q R} {want : Option (J A).E.Dg}
variable (bad cap k ends x₀ T g back want) in
/-- The call gets one answer on both sides, and the relation stays. -/
def Agrees (c : (J A).E.User ⊕ SlotBatch.Prep.Ask (J A).E ((J A).ρ (h A))) : Prop := ∀ d d' u, Mid bad cap k ends x₀ T d d' u →
  Twin g (fun a b u => a.1 = b.1 ∧ Mid bad cap k ends x₀ T a.2 b.2 u) (base (truth _ _) ends want c d) (base back ends want c d') u
variable (bad cap k ends x₀ T g back want) in
/-- The same, where the masks under offers need not agree after a clash. -/
def Reaches (c : (J A).E.User ⊕ SlotBatch.Prep.Ask (J A).E ((J A).ρ (h A))) : Prop := ∀ d d' u, Mid bad cap k ends x₀ T d d' u →
  Twin g (fun a b u => a.1 = b.1 ∧ Mid (bad ∨ Clashes want d a.2) cap k ends x₀ T a.2 b.2 u) (base (truth _ _) ends want c d)
    (base back ends want c d') u
theorem Agrees.reaches {c} (y : Agrees bad cap k ends x₀ T g back want c) : Reaches bad cap k ends x₀ T g back want c :=
  fun d d' u m => (y d d' u m).mono fun _ _ _ r => ⟨r.1, r.2.mono .inl⟩

theorem agrees_store {s l v y} : Agrees bad cap k ends x₀ T g back want (.inl (.store s l v y)) := l.elim
theorem agrees_give {i n y} : Agrees bad cap k ends x₀ T g back want (.inl (.give i n y)) := fun _ _ _ m =>
  .pure ⟨rfl, m.func (.of_eq rfl) (congrArg (fun z : (J A).E.Func => { z with entry := put z.entry i n (some y) }) m.1.1.same.2.2.2)⟩
theorem agrees_draw_salt {i} : Agrees bad cap k ends x₀ T g back want (.inl (.draw i)) := fun d d' u m => by
  have e := m.1.1.same.2.2.2
  have ek : d'.state.1.known = d.state.1.known := congrArg (·.known) e
  simp only [base_user, user]
  by_cases q : i ∉ (J A).E.corrupt ∧ d.state.1.known.isSome
  · simp only [if_pos q, if_pos (ek ▸ q), Functor.map_map, atop_sample]
    exact .map (.sample _ fun a => ⟨rfl, m.func (.of_eq rfl) (congrArg (fun z : (J A).E.Func => { z with
      count := update z.count i (z.count i + 1), salt := update z.salt i (some a), stood := update z.stood i z.store }) e)⟩)
  · rw [if_neg q, if_neg (ek ▸ q)]; exact .pure ⟨rfl, m⟩
theorem agrees_peek {i n late} : Agrees bad cap k ends x₀ T g back want (.inl (.peek i n late)) := fun d d' u m => by
  have e := m.1.1.same.2.2.2
  have ew : d'.state.1.went = d.state.1.went := congrArg (·.went) e
  refine .pure ⟨?_, m⟩
  simp only [ew]
  congr 1
  funext y
  rcases hollow_cases e y.2 with ⟨p, q⟩ | ⟨B, car, p, q, -⟩ <;> simp [p, q]
theorem agrees_fix {t} : Agrees bad cap k ends x₀ T g back want (.inr (.fix t)) := fun _ _ _ m =>
  .pure ⟨rfl, m.func (.of_eq rfl) (congrArg (fun z : (J A).E.Func => { z with known := some (z.known.getD t) }) m.1.1.same.2.2.2)⟩
theorem agrees_points : Agrees bad cap k ends x₀ T g back want (.inr .points) := fun _ _ _ m =>
  .pure ⟨funext fun _ => funext fun _ => funext fun l => l.elim, m⟩
theorem agrees_look : Agrees bad cap k ends x₀ T g back want (.inr .look) := fun d d' u m =>
  .pure ⟨by rw [← bare_hollow, ← m.1.1.same.2.2.2, bare_hollow], m⟩
theorem agrees_go {i n} : Agrees bad cap k ends x₀ T g back want (.inr (.go i n)) := by
  rintro ⟨⟨s, v⟩, tb, ofs, we⟩ ⟨⟨s', v'⟩, tb', ofs', we'⟩ u m
  have e : hollow s' = hollow s := m.1.1.same.2.2.2
  refine .pure ⟨rfl, m.func (.of_eq ?_) ?_⟩
  · repeat' split
    all_goals rfl
  · dsimp only
    rcases stand_cases e i n with ⟨p, -⟩ | ⟨o, o', p, q, -⟩
    · rw [p]
      cases s.stand i n with
      | joined rid =>
        dsimp only
        rcases hollow_cases e rid with ⟨p, q⟩ | ⟨B, car, p, q, -⟩ <;> rw [p, q] <;> dsimp only
        · exact e
        · have : SeedEngine.Setting.Record.Joined { B with car := car } ↔ B.Joined := .rfl
          simp only [this]
          split_ifs
          · exact congrArg (fun z : (J A).E.Func => { z with went := put z.went i n (some (B.req.prog, rid)) })
              ((hollow_put s' i n (.going rid 1)).trans (by rw [e, ← hollow_put]))
          · exact e
      | _ => exact e
    · rw [p, q]; exact e
theorem agrees_take {i n} : Agrees bad cap k ends x₀ T g back want (.inr (.take i n)) := by
  rintro ⟨⟨s, v⟩, tb, ofs, we⟩ ⟨⟨s', v'⟩, tb', ofs', we'⟩ u m
  have e : hollow s' = hollow s := m.1.1.same.2.2.2
  refine .pure ⟨rfl, m.func (.of_eq ?_) ?_⟩
  · split <;> rfl
  · dsimp only
    rcases stand_cases e i n with ⟨p, -⟩ | ⟨o, o', p, q, -⟩
    · rw [p]
      cases s.stand i n with
      | going rid r =>
        exact congrArg (fun z : (J A).E.Func => { z with entry := put z.entry i n none })
          ((hollow_put s' i n (.going rid (r + 1))).trans (by rw [e, ← hollow_put]))
      | _ => exact e
    · rw [p, q]; exact e
end ExactSeeds.Robust.Join.Proof.Backs
