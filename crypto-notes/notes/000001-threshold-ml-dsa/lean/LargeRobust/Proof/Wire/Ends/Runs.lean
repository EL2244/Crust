import LargeRobust.Proof.Wire.Ends.Good

/-! # The outcome of each step of the caller, and the invariant after it -/
noncomputable section
namespace LargeRobust.Wire.Ends
open Common Common.KeyOnly Finset Function Classical Book
open scoped Polynomial
open MoulinCores (Chal)
open MoulinTables (Name Item Fit)
open LargeTables (Profile Listing)
open LargeTables.Signer.Ruled (withHash)
open Core (Third Firm)
variable {p : Profile} {W : Wires p} {C C' : Finset p.Party} {Q : ℕ} {g : Bytes → Out} {key : Key} {s : State W} {j : p.Party} {v : View W} {G : Finset p.Party}
attribute [local irreducible] LargeTables.index LargeTables.statistic MoulinTables.pickAt Vault.value pick

/-- The step is refused, or meets P and gives the reply a and the book B. -/
def Either (r : Option (Shown W) × State W) (s : State W) (P : Prop) (a : Shown W) (B : Book W) : Prop :=
  r = (none, s) ∧ ¬ (s.book.key ≠ none ∧ P) ∨ s.book.key ≠ none ∧ P ∧ r = (some a, { s with book := B })
theorem either {x : Call W} {P : Prop} [Decidable P] {a B} (e : det C key (zero C' key s.vault) s.vault s.book x = if P then (some a, B) else (none, s.book)) :
    Either (s.run C C' key x) s P a B := by
  unfold Either State.run keyed; split_ifs with hk
  · exact .inl ⟨rfl, fun z => z.1 hk⟩
  · rw [e]; split_ifs with z; exacts [.inr ⟨hk, z, rfl⟩, .inl ⟨rfl, fun w => z w.2⟩]
theorem run_hold (y) : Either (s.run C C' key (.hold j y)) s (j ∉ C ∧ y ∈ s.book.made ∧ s.book.mark j y = none) {} (s.book.holding j y) := either rfl
theorem run_list (l) : Either (s.run C C' key (.list j l)) s (s.book.Joins j l)
    (if (s.book.listed j l).Agreed C (base W l) then { toss := some (s.vault.base.coins l.coin) } else {})
    (if (s.book.listed j l).Agreed C (base W l) then s.book.completed j l (s.vault.base.coins l.coin) else s.book.listed j l) :=
  either (by simp only [det]; split_ifs <;> rfl)
theorem run_release {n} (ho : s.book.lists j n = some v) (P) : Either (s.run C C' key (.release j n P)) s
    (∃ c, s.book.Releases j n v c ∧ P.natDegree ≤ p.f ∧ (zero C' key s.vault).P j v.attempt v.kit c P) {} (s.book.send j (v.third P)) := either (by simp only [det, ho, Option.elim_some])
theorem run_burn : Either (s.run C C' key (.burn j v G)) s (s.book.Burns j v ∨ ∃ c P, s.book.Joined C j v G c P ∧ P.natDegree ≤ p.f ∧
    (zero C' key s.vault).P j v.attempt v.kit c P) {} (s.book.burnt j v) := either rfl
theorem run_dispute : Either (s.run C C' key (.dispute j v G)) s (s.book.All j v.list (.burnt v) ∧ s.book.Counts C G (p.N - p.f) (.burn v))
    (if v.poly = none then { toss := some (s.vault.base.coins v.list.coin), value := v.chal.map (s.vault.value key v.attempt v.kit) } else { bit := s.vault.Bit v.kit v.number })
    (if v.poly = none then { s.book with opened := insert v s.book.opened } else { s.book with told := update s.book.told j (insert v (s.book.told j)) }) :=
  either (by simp only [det]; split_ifs <;> rfl)
theorem run_pass (R) : Either (s.run C C' key (.pass j v R)) s (s.book.Passes j v R ∧ (zero C' key s.vault).B j v.kit v.number R) {} (s.book.vote j (.pass v R)) := either rfl
theorem run_finish (R) : Either (s.run C C' key (.finish j v R G)) s (.pass v R ∈ s.book.votes j ∧ s.book.All j v.list (.burnt v) ∧ s.book.Counts C G (p.N - p.f) (.pass v R))
    { response := some (respond key s.vault v) } { s.book with released := insert v s.book.released } := either rfl
theorem run_show {n} (ho : s.book.lists j n = some v) : Either (s.run C C' key (.show j n)) s (v.poly ≠ none ∧ s.Passed n v) {} (s.book.vote j (.unlock v)) :=
  either (by simp only [det, ho, Option.elim_some]; exact if_congr .rfl rfl rfl)
theorem run_help : Either (s.run C C' key (.help j v G)) s (s.book.Helps C j v G) { response := some (respond key s.vault v) } (s.book.helped j v) := either rfl
theorem Either.core {x : Call W} {a B} (e : s.run C C' key x = (some a, { s with book := B })) (h : Core C C' g key s.book s.vault) (ok : Bounded W C C')
    (hx : Det x := by trivial) : Next C s.book B ∧ Core C C' g key B s.vault := by
  have := h.det ok hx; rwa [show (keyed C key (zero C' key s.vault) s.vault s.book x).2 = B from congrArg (·.2.book) e] at this
/-- The verdict on a list with a view of step 3 that is complete or has a quorum. -/
theorem run_ask (h : Core C C' g key s.book s.vault) (ok : Bounded W C C') (hk : s.book.key ≠ none) (a : Third C s.book v) : ∃ r, s.book.records v.list.coin = some r ∧ r.list = v.list ∧
    (r.passed ≠ none ∧ s.run C C' key (.ask v.list.coin) = (none, s) ∨ r.passed = none ∧ ∃ z : Option (Vec 5 Fq), (z ≠ none ↔ s.vault.Bit v.kit v.number) ∧
      (∀ Z ∈ z, Z = respond key s.vault v) ∧ s.run C C' key (.ask v.list.coin) = (some { bit := z ≠ none, response := z }, { s with book := s.book.note { r with passed := some z.isSome } })) := by
  obtain ⟨r, y, c, P, x₁, x₂, x₃, x₄, -, x₆, -, -, x₉, -⟩ := h.third_true ok a
  refine ⟨r, x₁, x₂, ?_⟩
  have e : v.second.chal = some c := x₆
  simp only [State.run, keyed, if_neg hk, det, x₁, Option.elim_some]
  rw [show r.numbered.elim _ _ = _ by rw [x₃, Option.elim_some]]
  simp only [e, Option.elim_some]
  by_cases w : r.passed = none
  · rw [if_pos ⟨x₄, w⟩]
    refine .inr ⟨w, judge key (s.vault.base.kits v.kit) (s.vault.base.masks v.attempt) c (W.tr y), by rw [judge_ne, Vault.Bit, passes_cell, x₉], fun Z z => ?_, by rw [x₃]; rfl⟩
    rw [Option.mem_def, judge] at z; split_ifs at z; rw [respond, x₆]; exact (Option.some.inj z).symm
  · rw [if_neg fun z => w z.2]; exact .inl ⟨w, rfl⟩

/-- The invariant, but for the verdict on the list l. -/
structure Almost (C C' : Finset p.Party) (g : Bytes → Out) (key : Key) (s : State W) (l : Listing p) : Prop extends Core C C' g key s.book s.vault where
  items : ∀ j y, s.book.mark j y ≠ none → s.names.item y ≠ none
  later : ∀ j v, v ∈ s.book.called j ∧ v.toss ≠ none ∨ .burn v ∈ s.book.votes j → Known s.names v
  told : ∀ j, ∀ v ∈ s.book.told j, v.list = l ∨ Asked s.book v.list
  agreed : ∀ j, ∀ v ∈ s.book.called j, v.poly ≠ none → s.book.Agreed C v → v.list = l ∨ Asked s.book v.list
  asked : ∀ n r, s.book.records n = some r → r.passed ≠ none → ∃ v, v.list = r.list ∧ Third C s.book v
theorem Almost.ask (h : Almost C C' g key s v.list) (ok : Bounded W C C') (hk : s.book.key ≠ none) (a : Third C s.book v) : Good C C' g key (s.ask C C' key v.list) ∧
    Next C s.book (s.ask C C' key v.list).book ∧ ∃ B, s.ask C C' key v.list = { s with book := B } ∧ B.called = s.book.called ∧ B.votes = s.book.votes ∧ B.lists = s.book.lists ∧
      B.opened = s.book.opened ∧ B.mark = s.book.mark ∧ B.told = s.book.told ∧ B.took = s.book.took ∧ B.made = s.book.made ∧ B.committed = s.book.committed ∧
      B.tries = s.book.tries ∧ B.key = s.book.key ∧ B.keyed = s.book.keyed ∧ B.signed = s.book.signed := by
  obtain ⟨r, x₁, x₂, ⟨w, e⟩ | ⟨w, z, -, -, e⟩⟩ := run_ask h.toCore ok hk a <;> rw [State.ask, e]
  · exact ⟨⟨h.toCore, h.items, h.later, fun j u m => (h.told j u m).elim (fun z => z ▸ ⟨r, x₁, x₂, w⟩) id,
      fun j u m b c => (h.agreed j u m b c).elim (fun z => z ▸ ⟨r, x₁, x₂, w⟩) id, h.asked⟩, .quiet .same, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨q, c⟩ := Either.core e h.toCore ok
    have rc (m) : (s.book.note { r with passed := some z.isSome }).records m = if m = v.list.coin then some _ else s.book.records m := note_records.trans (by rw [← x₂])
    have now : Asked (s.book.note { r with passed := some z.isSome }) v.list := ⟨_, (rc _).trans (if_pos rfl), x₂, nofun⟩
    refine ⟨⟨c, h.items, h.later, fun j u m => (h.told j u m).elim (· ▸ now) (·.up h.sound ok q), fun j u m b c => (h.agreed j u m b c).elim (· ▸ now) (·.up h.sound ok q),
      fun n x y b => ?_⟩, q, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    erw [rc] at y; split_ifs at y
    · cases y; exact ⟨v, x₂.symm, a⟩
    · exact h.asked n x y b
namespace Good
variable (h : Good C C' g key s) (ok : Bounded W C C')
include h
theorem names {N} (m : More s.names N) : Good C C' g key { s with names := N } :=
  ⟨h.toCore, fun j y e => some_up m.item (h.items j y e), fun j v e => m.known (h.later j v e), h.told, h.agreed, h.asked⟩
include ok
/-- A step that sends nothing and keeps the records. -/
theorem still {B V} (c : Next C s.book B ∧ Core C C' g key B V) (a : B.called = s.book.called) (b : B.records = s.book.records) (t : B.told = s.book.told)
    (m : ∀ j y, B.mark j y ≠ none → s.book.mark j y ≠ none) (w : ∀ j v, .burn v ∈ B.votes j → .burn v ∈ s.book.votes j ∨ Known s.names v) :
    Good C C' g key { s with book := B, vault := V } :=
  h.next ok c.1 c.2 .refl (fun j y e => .inl (m j y e)) (fun j v e => e.elim (fun z => .inl (.inl (a ▸ z))) fun z => (w j v z).imp_left .inr) t
    (fun _ _ e _ z => ⟨a ▸ e, fun i x => a ▸ z i x⟩) fun n r e z => ⟨r, b ▸ e, rfl, z⟩
omit h ok in
theorem _root_.LargeRobust.Wire.Ends.marked {B : Book W} {l x} (a : ∀ y ∈ all l, B.mark j y ≠ none) (i y) (e : (B.markAll j l x).mark i y ≠ none) : B.mark i y ≠ none := by
  rw [markAll_mark] at e; split_ifs at e with w; exacts [w.1 ▸ a y w.2, e]
omit h ok in
theorem _root_.LargeRobust.Wire.Ends.all_some {B : Book W} {l x} (a : B.All j l x) (y) (e : y ∈ all l) : B.mark j y ≠ none := by simp [a y e]
theorem hold {y x} (c : Next C s.book (s.book.holding j y) ∧ Core C C' g key (s.book.holding j y) s.vault) :
    Good C C' g key { s with book := s.book.holding j y, names := named s.names y x } :=
  h.next ok c.1 c.2 (more_named ..) (fun i z e => by
      erw [setMarks_mark, update_apply] at e; split_ifs at e with u w
      exacts [.inr (by simp [named, w]), .inl (u ▸ e), .inl e])
    (fun _ _ => .inl) rfl (fun _ _ e _ z => ⟨e, z⟩) fun n r e z => ⟨r, e, rfl, z⟩
/-- A step that sends on a view with no polynomial. -/
theorem sent {B V N} {B₀ : Book W} (c : Next C s.book B ∧ Core C C' g key B V) (e : B₀.called = s.book.called) (a : B.called = (B₀.send j v).called) (hv : v.poly = none)
    (mo : More s.names N) (kn : v.toss ≠ none → Known N v) (t : B.told = s.book.told) (w : B.votes = s.book.votes) (m : ∀ j y, B.mark j y ≠ none → s.book.mark j y ≠ none)
    (b : ∀ n r, B.records n = some r → r.passed ≠ none → ∃ r', s.book.records n = some r' ∧ r'.list = r.list ∧ r'.passed ≠ none) :
    Good C C' g key { s with book := B, vault := V, names := N } :=
  h.next ok c.1 c.2 mo (fun j y z => .inl (m j y z)) (fun i u z => z.elim (fun z => (send_called.1 (a ▸ z.1)).symm.imp (fun y => .inl ⟨e ▸ y, z.2⟩) (by rintro ⟨-, rfl⟩; exact kn z.2))
    fun z => .inl (.inr (w ▸ z))) t (fun i u z y x => have ne : u ≠ v := fun q => y (q ▸ hv)
      ⟨e ▸ (send_called.1 (a ▸ z)).resolve_left fun q => ne q.2, agreed_back e a ne x⟩) b
theorem list {l B} (t : s.book.Joins j l) (c : Next C s.book B ∧ Core C C' g key B s.vault)
    (e : B = if (s.book.listed j l).Agreed C (base W l) then s.book.completed j l (s.vault.base.coins l.coin) else s.book.listed j l) : Good C C' g key { s with book := B } := by
  subst e; split_ifs at c ⊢
  · refine h.sent ok (B₀ := s.book.markAll j l _) c rfl rfl rfl .refl (fun z => (z rfl).elim) rfl rfl (marked (all_some t.2.2)) fun n r e z => ?_
    erw [note_records] at e; split_ifs at e; exacts [by cases e; exact (z rfl).elim, ⟨r, e, rfl, z⟩]
  · exact h.sent ok (B₀ := s.book.markAll j l _) c rfl rfl rfl .refl (fun z => (z rfl).elim) rfl rfl (marked (all_some t.2.2)) fun n r e z => ⟨r, e, rfl, z⟩
theorem release {n c P} (t : s.book.Releases j n v c) (q : Next C s.book (s.book.send j (v.third P)) ∧ Core C C' g key (s.book.send j (v.third P)) s.vault) :
    Almost C C' g key { s with book := s.book.send j (v.third P) } v.list ∧
      (¬ (s.book.send j (v.third P)).Agreed C (v.third P) → Good C C' g key { s with book := s.book.send j (v.third P) }) := by
  have oc := (h.sound.held j n v t.list).2.1
  have later (i u) (z : u ∈ (s.book.send j (v.third P)).called i ∧ u.toss ≠ none ∨ .burn u ∈ (s.book.send j (v.third P)).votes i) : Known s.names u :=
    z.elim (fun z => (send_called.1 z.1).elim (fun y => by rw [y.2] at z ⊢; exact h.later j v (.inl ⟨oc, z.2⟩)) fun y => h.later i u (.inl ⟨y, z.2⟩)) fun z => h.later i u (.inr z)
  have agreed (i u) (z : u ∈ (s.book.send j (v.third P)).called i) (y : u.poly ≠ none) (x : (s.book.send j (v.third P)).Agreed C u) : u = v.third P ∨ Asked s.book u.list :=
    or_iff_not_imp_left.2 fun ne => h.agreed i u ((send_called.1 z).resolve_left fun q => ne q.2) y (agreed_back rfl rfl ne x)
  have asked n r e z := (h.asked n r e z).imp fun _ (w : _ ∧ _) => And.intro w.1 (Third.up w.2 q.1.grows)
  exact ⟨⟨q.2, h.items, later, fun i u z => .inr (h.told i u z), fun i u z y x => (agreed i u z y x).imp_left (by rintro rfl; rfl), asked⟩,
    fun no => ⟨q.2, h.items, later, h.told, fun i u z y x => (agreed i u z y x).resolve_left fun w => no (w ▸ x), asked⟩⟩
theorem burn_marks (t : s.book.Burns j v ∨ ∃ c P, s.book.Joined C j v G c P ∧ P.natDegree ≤ p.f ∧ (zero C' key s.vault).P j v.attempt v.kit c P) :
    ∀ y ∈ all v.list, s.book.mark j y ≠ none := by
  rcases t with (t | t) | ⟨_, _, t, -⟩
  exacts [all_some t.2.2, all_some t.2.2, t.role.elim (fun t => all_some t.2) fun t => all_some t.2]
theorem burn (kn : Known s.names v) (t : ∀ y ∈ all v.list, s.book.mark j y ≠ none) (c : Next C s.book (s.book.burnt j v) ∧ Core C C' g key (s.book.burnt j v) s.vault) :
    Good C C' g key { s with book := s.book.burnt j v } :=
  h.still ok c rfl rfl rfl (marked t) fun i u e => (vote_votes.1 e).symm.imp_right (by rintro ⟨-, ⟨⟩⟩; exact kn)
theorem vote {x} (hx : ∀ v, x ≠ .burn v) (c : Next C s.book (s.book.vote j x) ∧ Core C C' g key (s.book.vote j x) s.vault) : Good C C' g key { s with book := s.book.vote j x } :=
  h.still ok c rfl rfl rfl (fun _ _ => id) fun i u e => .inl ((vote_votes.1 e).resolve_left fun z => hx u z.2.symm)
theorem tells (c : Next C s.book { s.book with told := update s.book.told j (insert v (s.book.told j)) } ∧
    Core C C' g key { s.book with told := update s.book.told j (insert v (s.book.told j)) } s.vault) :
    Almost C C' g key { s with book := { s.book with told := update s.book.told j (insert v (s.book.told j)) } } v.list :=
  ⟨c.2, h.items, h.later, fun i u e => by
    by_cases w : i = j
    · subst w; simp only [update_self] at e; exact e.imp (by rintro rfl; rfl) (h.told i u)
    · exact .inr (h.told i u (by simpa [w] using e)), fun i u a b d => .inr (h.agreed i u a b d), h.asked⟩
theorem help (t : s.book.Helps C j v G) (c : Next C s.book (s.book.helped j v) ∧ Core C C' g key (s.book.helped j v) s.vault) : Good C C' g key { s with book := s.book.helped j v } :=
  h.still ok c rfl rfl rfl (fun i y e => by
    erw [setMarks_mark, update_apply] at e; split_ifs at e with u w
    exacts [by rcases t.mark with z | z <;> simp [u, w, z], u ▸ e, e]) fun _ _ => .inl
end Good

/-! ## Number, and calls with no message -/
theorem law_number' {n x} (hk : s.book.key ≠ none) (a : s.book.Numbers j n v) : ∃ μ : PMF (Option Chal × Vault W), s.law g C C' Q key (.number j n x) =
    μ.map fun r => ((afterNumber C key r.2 s.book j n (v.tossed x r.1) x).1, { s with book := (afterNumber C key r.2 s.book j n (v.tossed x r.1) x).2, vault := r.2 }) := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hk
  exact ⟨_, by rw [State.law, law_number (fun V => ⟨_, tested_true g V⟩) hk a, PMF.map_comp]; rfl⟩
theorem afterNumber_eq {V : Vault W} {B : Book W} {n t} : let r := afterNumber C key V B j n v t
    r.1.isSome ∧ r.2.called = (B.send j v).called ∧ r.2.lists = (B.send j v).lists ∧ r.2.votes = B.votes ∧ r.2.mark = B.mark ∧ r.2.told = B.told ∧ r.2.opened = B.opened ∧
    r.2.took = B.took ∧ r.2.made = B.made ∧ r.2.committed = B.committed ∧ r.2.tries = B.tries ∧ r.2.key = B.key ∧ r.2.keyed = B.keyed ∧ r.2.signed = B.signed := by
  unfold afterNumber; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Good.number (h : Good C C' g key s) (ok : Bounded W C C') {n t c V y} (a : s.book.Numbers j n v)
    (q : Next C s.book (afterNumber C key V s.book j n (v.tossed t c) t).2 ∧ Core C C' g key (afterNumber C key V s.book j n (v.tossed t c) t).2 V) :
    Good C C' g key { s with book := (afterNumber C key V s.book j n (v.tossed t c) t).2, vault := V, names := s.names.name (v.tossed t c) y } := by
  obtain ⟨-, e₁, -, e₃, e₄, e₅, -⟩ := afterNumber_eq (C := C) (key := key) (V := V) (B := s.book) (j := j) (n := n) (v := v.tossed t c) (t := t)
  refine h.sent ok q rfl e₁ (by rw [h.sound.numbers_base a]; rfl) (more_name ..) (fun _ => known_name _ _ _) e₅ e₃ (fun _ _ => e₄ ▸ id) fun m r e z => ?_
  unfold afterNumber at e; split_ifs at e with w
  · exact ⟨r, e, rfl, z⟩
  · obtain ⟨r', hr⟩ := Option.ne_none_iff_exists'.1 fun z => w (.inl z)
    erw [hr, note_records] at e; split_ifs at e with u
    · cases e; exact ⟨r', by rw [u]; exact (h.sound.records n r' hr).coin.symm ▸ hr, rfl, z⟩
    · exact ⟨r, e, rfl, z⟩
/-- What a call with no message keeps. -/
structure Calm (B B' : Book W) : Prop where
  (called : B'.called = B.called) (votes : B'.votes = B.votes) (told : B'.told = B.told) (opened : B'.opened = B.opened) (records : B'.records = B.records)
  mark : ∀ j y, B'.mark j y ≠ none → B.mark j y ≠ none
theorem plain_calm {x : Call W} (hx : Plain x) (B : Book W) : Leaves (fun r => Calm B r.2) (B.step C C' Q x) := by
  have same : Calm B B := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => id⟩
  have set {k f} {B' : Book W} (e : B'.mark = (B.setMarks k f).mark) (hf : ∀ y, f y ≠ none → B.mark k y ≠ none) (i y) (z : B'.mark i y ≠ none) : B.mark i y ≠ none := by
    rw [e, setMarks_mark] at z; split_ifs at z with w; exacts [w ▸ hf y z, z]
  have drop {k n} : Calm B (B.drop k n) := ⟨rfl, rfl, rfl, rfl, rfl, set rfl fun y z w => z (by simp [w])⟩
  have one {k y m} (e : B.mark k y ≠ none) (z) (w : update (B.mark k) y (some m) z ≠ none) : B.mark k z ≠ none := by rw [update_apply] at w; split_ifs at w with u; exacts [u ▸ e, w]
  unfold Book.step; split
  swap
  · split
    · split_ifs; exacts [same, fun _ => { same with }]
    · exact same
  cases x with
  | key => exact same
  | nonce | kit | coin => simp only [act]; split_ifs; exacts [same, fun _ => { same with }]
  | commit => simp only [act]; split_ifs; exacts [fun _ => { same with }, same]
  | plus => exact fun _ => same
  | take k a w => simp only [act]; split_ifs with z; exacts [⟨rfl, rfl, rfl, rfl, rfl, set rfl (one (by simp [z.1]))⟩, same]
  | close => exact drop
  | spend k y =>
    show Calm B _
    dsimp only
    rcases e : B.mark k y with _ | _ | _ | _ | _ | _ <;> first | exact same | exact drop | exact ⟨rfl, rfl, rfl, rfl, rfl, set rfl (one (by simp [e]))⟩
  | restart k => exact ⟨rfl, rfl, rfl, rfl, rfl, set rfl fun y z w => z (by simp [w])⟩
  | _ => exact hx.elim
theorem Good.law (h : Good C C' g key s) (ok : Bounded W C C') (x : Call W) {r} (hr : r ∈ (s.law g C C' Q key x).support) : ∃ B V, r.2 = { s with book := B, vault := V } ∧
    (Next C s.book B ∧ Core C C' g key B V) ∧ Kept s.book.made s.vault V ∧ (Plain x → Calm s.book B ∧ Good C C' g key r.2) := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨a, b, c⟩ := h.toCore.step ok x y hy
  refine ⟨_, _, rfl, ⟨a, b⟩, c, fun hx => ?_⟩
  have k : Calm s.book y.1.2 := lawWith_leaves (plain_calm hx s.book) _ y hy
  exact ⟨k, h.still ok ⟨a, b⟩ k.called k.records k.told k.mark fun _ _ e => .inl (k.votes ▸ e)⟩

end LargeRobust.Wire.Ends
