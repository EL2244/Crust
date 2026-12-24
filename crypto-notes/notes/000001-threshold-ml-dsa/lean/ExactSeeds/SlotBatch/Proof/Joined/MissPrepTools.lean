import ExactSeeds.SlotBatch.Proof.Joined.MissTools
import LowerBounds.Exact.Proof.Law
/-! # Steps of the preparation that call no oracle, and how they move the invariants -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Miss
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine.Setting (Call User Adv Both Hash known user)
open LowerBounds.Exact (law)

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}

variable (J h) in
abbrev Pair := J.Desk h × Flags J
/-- The value is an answer of the oracle. -/
def IsOut (T : J.Table) (g : J.E.Dg) : Prop := ∃ z a, T z = some a ∧ outOf z a = some g
def Spoiled (d : J.Desk h) (rid : J.E.Dg) : Prop := ∃ B, d.state.1.records rid = some B ∧ B.spoiled
/-- The batch is spoiled, or went on under the digest `F`, if it went on at all. -/
def Under (d : J.Desk h) (rid : J.E.Dg) (F : Option J.E.Dg) : Prop :=
  d.state.2 rid ≠ none → Spoiled d rid ∨ ∃ g, F = some g ∧ d.went rid = some g

structure DeskOk (d : J.Desk h) : Prop where
  going : ∀ i n rid r, d.state.1.stand i n = .going rid r → ∃ B, d.state.1.records rid = some B ∧ B.Joined
  first : ∀ rid B, d.state.1.records rid = some B → B.first ≠ none → d.state.2 rid ≠ none
  went : ∀ rid, d.state.2 rid = none → d.went rid = none

/-- A step after which only the batch `o` may have newly gone on. -/
structure Step (o : Option J.E.Dg) (x x' : Pair J h) : Prop where
  ok : DeskOk x'.1
  table : x'.1.table = x.1.table
  offers : ¬ x'.2.clash → ∀ g, IsOut x.1.table g → x'.1.offers g = x.1.offers g
  recs : ∀ r B, x.1.state.1.records r = some B → ∃ B', x'.1.state.1.records r = some B' ∧ B'.x = B.x ∧ B'.req = B.req ∧
    B'.named = B.named ∧ B'.stage = B.stage ∧ B'.priv = B.priv ∧ (B.spoiled → B'.spoiled)
  same : ∀ r, x.1.state.1.records r = none → x'.1.state.1.records r = none
  known : ∀ k, x.1.state.1.known = some k → x'.1.state.1.known = some k
  salt : x'.1.state.1.salt = x.1.state.1.salt
  joined : ∀ i n r, x'.1.state.1.stand i n = .joined r → x.1.state.1.stand i n = .joined r
  stays : ∀ i n r k, x'.1.state.1.stand i n = .going r k →
    x.1.state.1.stand i n = .joined r ∨ ∃ k', x.1.state.1.stand i n = .going r k'
  clash : x.2.clash → x'.2.clash
  guessed : x'.2.guessed = x.2.guessed
  tested : x'.2.tested = x.2.tested
  missed : x'.2.missed → x.2.missed
  kept : ∀ r, x.1.state.2 r ≠ none → x'.1.state.2 r ≠ none ∧ x'.1.went r = x.1.went r
  others : ∀ r, some r ≠ o → x.1.state.2 r = none → x'.1.state.2 r = none

theorem Step.refl {x : Pair J h} (ok : DeskOk x.1) (o : Option J.E.Dg) : Step o x x :=
  ⟨ok, rfl, fun _ _ _ => rfl, fun _ B e => ⟨B, e, rfl, rfl, rfl, rfl, rfl, id⟩, fun _ e => e, fun _ e => e, rfl, fun _ _ _ e => e,
    fun _ _ _ k e => .inr ⟨k, e⟩, id, rfl, rfl, id, fun _ e => ⟨e, rfl⟩, fun _ _ e => e⟩
theorem Step.trans {o : Option J.E.Dg} {x x' x'' : Pair J h} (a : Step o x x') (b : Step o x' x'') : Step o x x'' where
  ok := b.ok
  table := b.table.trans a.table
  offers c g e := (b.offers c g (a.table ▸ e)).trans (a.offers (fun c' => c (b.clash c')) g e)
  recs r B e := by
    obtain ⟨B', e', a1, a2, a3, a4, a5, a6⟩ := a.recs r B e
    obtain ⟨B'', e'', b1, b2, b3, b4, b5, b6⟩ := b.recs r B' e'
    exact ⟨B'', e'', b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, fun s => b6 (a6 s)⟩
  same r e := b.same r (a.same r e)
  known k e := b.known k (a.known k e)
  salt := b.salt.trans a.salt
  joined i n r e := a.joined i n r (b.joined i n r e)
  stays i n r k e := by
    rcases b.stays i n r k e with e' | ⟨k', e'⟩
    exacts [.inl (a.joined i n r e'), a.stays i n r k' e']
  clash c := b.clash (a.clash c)
  guessed := b.guessed.trans a.guessed
  tested := b.tested.trans a.tested
  missed m := a.missed (b.missed m)
  kept r e := ⟨(b.kept r (a.kept r e).1).1, (b.kept r (a.kept r e).1).2.trans (a.kept r e).2⟩
  others r n e := b.others r n (a.others r n e)
theorem Step.widen {x x' : Pair J h} (a : Step none x x') (o : Option J.E.Dg) : Step o x x' :=
  { a with others := fun r _ e => a.others r (by simp) e }
theorem Step.spoiled {o : Option J.E.Dg} {x x' : Pair J h} (a : Step o x x') {r : J.E.Dg} (s : Spoiled x.1 r) : Spoiled x'.1 r := by
  obtain ⟨B, e, s⟩ := s
  obtain ⟨B', e', -, -, -, -, -, t⟩ := a.recs r B e
  exact ⟨B', e', t s⟩
/-- A batch that does not newly go on keeps its digest. -/
theorem Step.under {o : Option J.E.Dg} {x x' : Pair J h} (a : Step o x x') {r : J.E.Dg} {F : Option J.E.Dg} (n : some r ≠ o)
    (u : Under x.1 r F) : Under x'.1 r F := fun v' => by
  have v : x.1.state.2 r ≠ none := fun e => v' (a.others r n e)
  rcases u v with s | ⟨g, e, w⟩
  exacts [.inl (a.spoiled s), .inr ⟨g, e, (a.kept r v).2.trans w⟩]

theorem joined_congr {B B' : J.E.Record} (r : B'.req = B.req) (p : ∀ j, (B.priv j).isSome → (B'.priv j).isSome) (j : B.Joined) :
    B'.Joined := fun i hi hc => p i (j i (r ▸ hi) hc)
/-- The known streams under a name read the named table alone. -/
theorem known_same {s s' : J.E.Func} {k} (e : s.known = some k) (e' : s'.known = some k) (rid : J.E.Dg) {P : J.E.Program} :
    known (s'.streams P rid) = known (s.streams P rid) := by
  funext U
  unfold SeedEngine.Setting.known SeedEngine.Setting.Func.streams SeedEngine.Setting.pick
  rw [e, e']
  split_ifs <;> rfl
theorem offerOf_same {s s' : J.E.Func} {k} (e : s.known = some k) (e' : s'.known = some k) (rid : J.E.Dg)
    {y y' : Prep.Page (J.link h)} (o : y'.o = y.o) (ε : y'.ε = y.ε) (r : y'.R.req = y.R.req) (a : J.E.Replies) (n : ℕ) :
    offerOf s' rid y' a n = offerOf s rid y a n := by
  unfold offerOf
  rw [known_same e e', o, ε, r]

theorem LowOk.desk {l : Low J h} (ok : LowOk l) : DeskOk l.desk := ⟨ok.going, ok.first, ok.went⟩
theorem LowOk.under {l : Low J h} (ok : LowOk l) (r : J.E.Dg) :
    Under l.desk r ((l.pages r).bind fun y => y.R.first.map Prod.fst) := fun v => by
  rcases ok.gone r v with s | ⟨y, g, o, e, f, w⟩
  exacts [.inl s, .inr ⟨g, by simp [e, f], w⟩]

/-- The page `y'` fits the name `rid` after the step. -/
structure Fitting (l : Low J h) (x' : Pair J h) (rid : J.E.Dg) (y' : Prep.Page (J.link h)) : Prop where
  record : ∃ B, l.s.records rid = some B ∧ B.Joined ∧ y'.R.req = B.req
  joined : y'.R.Joined
  old : ∀ y, l.pages rid = some y → y'.o = y.o ∧ y'.ε = y.ε
  under : Under x'.1 rid (y'.R.first.map Prod.fst)

/-- From a step of the desk and a new page to a move. -/
theorem assemble {l₀ l : Low J h} (fine : Fine l₀ l) {o : Option J.E.Dg} {x' : Pair J h} (a : Step o (l.desk, l.φ) x')
    {pages : J.Pages h} (rest : ∀ r, some r ≠ o → pages r = l.pages r)
    (here : ∀ rid, o = some rid → ∃ y', pages rid = some y' ∧ Fitting l x' rid y') :
    After l₀ ⟨pages, x'.1, x'.2⟩ (Moves l₀ l ⟨pages, x'.1, x'.2⟩) := by
  by_cases c : x'.2.clash
  · exact .inl c
  have ok := fine.ok
  have back : ∀ r B', x'.1.state.1.records r = some B' → ∃ B, l.s.records r = some B ∧ B'.x = B.x ∧ B'.req = B.req ∧
      B'.named = B.named ∧ B'.stage = B.stage ∧ B'.priv = B.priv := fun r B' e' => by
    cases e : l.s.records r with
    | none => rw [a.same r e] at e'; cases e'
    | some B =>
      obtain ⟨B'', e'', b1, b2, b3, b4, b5, -⟩ := a.recs r B e
      rw [e'] at e''; cases e''; exact ⟨B, rfl, b1, b2, b3, b4, b5⟩
  have knows : l.s.known ≠ none → x'.1.state.1.known ≠ none := fun k => by
    obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 k
    rw [a.known k e]; simp
  have paged : ∀ r y, l.pages r = some y → ∃ y', pages r = some y' ∧ y'.o = y.o ∧ y'.ε = y.ε ∧ y'.R.req = y.R.req := fun r y e => by
    by_cases n : some r = o
    · obtain ⟨y', e', f⟩ := here r n.symm
      obtain ⟨B, b, -, q⟩ := f.record
      obtain ⟨B', b', -, q', -⟩ := ok.page r y e
      rw [b] at b'; cases b'
      exact ⟨y', e', (f.old y e).1, (f.old y e).2, q.trans q'.symm⟩
    · exact ⟨y, (rest r n).trans e, rfl, rfl, rfl⟩
  have grows : Grows l ⟨pages, x'.1, x'.2⟩ := ⟨fun z v e => by show x'.1.table z = _; rw [a.table]; exact e, fun r B e => by
      obtain ⟨B', e', -, b2, -, -, b5, -⟩ := a.recs r B e
      exact ⟨B', e', b2, fun j s => b5 ▸ s⟩, a.known, paged, a.guessed, a.tested⟩
  refine .inr ⟨fine.next ⟨?_, ?_, ?_, a.ok.going, a.ok.first, ?_, a.ok.went, ?_, fun m => ok.hit (a.missed m)⟩ grows,
    grows, a.same, ?_, a.joined, a.stays, ?_⟩
  · show ∀ z z' v v' g, x'.1.table z = _ → x'.1.table z' = _ → _
    rw [a.table]; exact ok.inj
  · intro r B' e'
    obtain ⟨B, e, b1, b2, b3, b4, -⟩ := back r B' e'
    obtain ⟨n1, n2, n3, n4, n5⟩ := ok.named r B e
    refine ⟨?_, by rw [b1, b2]; exact n2, b3.trans n3, b4.trans n4, knows n5⟩
    show x'.1.table _ = _
    rw [a.table, b1]; exact n1
  · intro i s
    have : l.s.salt i ≠ none := fun e => s ((congrFun a.salt i).trans e)
    exact ⟨knows (ok.salt i this).1, (ok.salt i this).2⟩
  · intro r y' e'
    have : ∃ B, l.s.records r = some B ∧ B.Joined ∧ y'.R.req = B.req ∧ y'.R.Joined := by
      by_cases n : some r = o
      · obtain ⟨y'', e'', f⟩ := here r n.symm
        have : y'' = y' := Option.some.inj (e''.symm.trans e')
        subst this
        obtain ⟨B, b, j, q⟩ := f.record
        exact ⟨B, b, j, q, f.joined⟩
      · exact ok.page r y' ((rest r n).symm.trans e')
    obtain ⟨B, b, j, q, j'⟩ := this
    obtain ⟨B', b', -, b2, -, -, b5, -⟩ := a.recs r B b
    exact ⟨B', b', joined_congr b2 (fun _ s => b5 ▸ s) j, q.trans b2.symm, j'⟩
  · intro r v
    have : Under x'.1 r ((pages r).bind fun y => y.R.first.map Prod.fst) := by
      by_cases n : some r = o
      · obtain ⟨y', e', f⟩ := here r n.symm
        rw [e']; exact f.under
      · rw [rest r n]; exact a.under n (ok.under r)
    rcases this v with s | ⟨g, e, w⟩
    · exact .inl s
    · obtain ⟨y, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨⟨g', p⟩, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
      exact .inr ⟨y, g', p, e1, e3, w⟩
  · intro r B B' e e' j s
    obtain ⟨B'', e'', -, -, -, -, b5⟩ := back r B' e'
    rw [e] at e''; cases e''; exact b5 ▸ s
  · rintro r ms g ⟨y', e', w, len, u⟩
    cases e : l.pages r with
    | none => exact .inr (fine.grows.page_none e)
    | some y =>
      obtain ⟨y'', e'', p1, p2, p3⟩ := paged r y e
      have : y'' = y' := Option.some.inj (e''.symm.trans e')
      subst this
      obtain ⟨B, b, -⟩ := ok.page r y e
      obtain ⟨k, kn⟩ := Option.ne_none_iff_exists'.1 (ok.named r B b).2.2.2.2
      have w' : J.Leads l.T y.R.req.prog r ms g := by
        rw [← p3, show l.T = x'.1.table from a.table.symm]; exact w
      refine .inl ⟨y, e, w', p3 ▸ len, fun t => u ?_⟩
      show x'.1.offers g = some (offerOf x'.1.state.1 ..)
      rw [a.offers c g (leads_out ok b w'), offerOf_same kn (a.known k kn) r p1 p2 p3, p3]
      exact t
end ExactSeeds.SlotBatch.Joined.Proof.Miss
