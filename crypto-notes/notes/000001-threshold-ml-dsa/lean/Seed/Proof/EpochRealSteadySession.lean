import Seed.Statement.SessionSeeded
import Seed.Proof.SessionPath
import Seed.Proof.SessionTrueAlg
/-! # With more than f holders, a run's true tails stay as they are -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session
open Classical Finset Common Seed.Uq
variable {F S U V P : Type} [Field F] {p : Setup F S U V P}

section Machine
variable {τ : Types} {q : Plan p τ} {e : Env p τ} {m m' : Member p τ} {x : Inbox p τ} {y : Post p τ}
/-- What a member's state says of itself, in the attempt s. -/
structure Member.Own (s : S) (m : Member p τ) : Prop where
  passed : m.passed = true ↔ 7 ≤ m.rank
  held : ∀ i, (m.held i).isSome → 3 ≤ m.rank
  counted : ∀ i d, m.counted i = some d → 5 ≤ m.rank ∧ ∃ o, m.held i = some (d, o)
  dealers : 5 ≤ m.rank → p.T s ≤ #(dom (p := p) s m.counted)
  joins : ∀ j, (m.joins j).isSome → j ∈ p.committee s
theorem settle_own (h : settle q e m = some (m', y)) (a : m.passed = false)
    (c : ∀ j, (m.joins j).isSome → j ∈ p.committee e.s) : m'.Own e.s := by
  unfold settle plain at h
  dsimp only at h
  have k : ∀ i d, (((m.held i).map (·.1)).filter fun _ => p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅) = some d →
      ∃ o, m.held i = some (d, o) := fun i d g => by
    obtain ⟨⟨d', o⟩, g1, g2⟩ := Option.map_eq_some_iff.1 (Option.filter_eq_some_iff.1 g).1
    exact ⟨o, g2 ▸ g1⟩
  split_ifs at h with h1 <;> cases h <;>
    exact ⟨by simp [Member.rank, Step.rank, a], by simp [Member.rank, Step.rank],
      fun i d g => ⟨by simp [Member.rank, Step.rank], k i d g⟩, fun _ => not_lt.1 h1, c⟩
theorem round_own (h : round q e m x = some (m', y)) (o : m.Own e.s) : m'.Own e.s := by
  have o1 := o.passed
  have o2 := o.held
  have o3 := o.counted
  have o4 := o.dealers
  have late : ∀ n : Member p τ, n.held = m.held → n.counted = m.counted → n.joins = m.joins → 5 ≤ m.rank →
      5 ≤ n.rank → (n.passed = true ↔ 7 ≤ n.rank) → n.Own e.s := fun n a b c d g t =>
    ⟨t, fun _ _ => by omega, fun i u v => ⟨g, a ▸ (o3 i u (b ▸ v)).2⟩, fun _ => b ▸ o4 d, c ▸ o.joins⟩
  have early : ∀ n : Member p τ, n.counted = m.counted → m.rank < 5 → n.rank < 5 → n.passed = m.passed →
      (∀ i, (n.held i).isSome → 3 ≤ n.rank) → (∀ j, (n.joins j).isSome → j ∈ p.committee e.s) → n.Own e.s :=
    fun n b d g t a c => ⟨by rw [t, o1]; omega, a, fun i u v => absurd (o3 i u (b ▸ v)).1 (by omega),
      fun _ => by omega, c⟩
  unfold round at h
  split at h <;> rename_i hl <;> simp only [Member.rank, hl, Option.map_some, Option.map_none, Option.getD_some,
    Option.getD_none, Step.rank] at o1 o2 o3 o4 late early
  · cases h
    exact early _ rfl (by omega) (by simp [Step.rank]) rfl (fun i a => absurd (o2 i a) (by omega)) o.joins
  · unfold deal at h
    obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    refine early _ rfl (by omega) (by simp [Step.rank]) rfl (fun i a => absurd (o2 i a) (by omega)) fun j a => ?_
    dsimp only at a
    split at a
    · split_ifs at a with b
      exacts [b, nomatch a]
    · cases a
  · cases h
    exact early _ rfl (by omega) (by simp [Step.rank]) rfl (by simp [Step.rank]) o.joins
  · unfold answer at h
    dsimp only at h
    split_ifs at h
    · exact settle_own h (by simpa [Step.rank] using o1) o.joins
    · cases h
      exact early _ rfl (by omega) (by simp [Step.rank]) rfl (by simp [Step.rank]) o.joins
  · exact settle_own h (by simpa [Step.rank] using o1) o.joins
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    cases h
    exact late _ rfl rfl rfl (by omega) (by simp [Step.rank]) (by simpa [Step.rank] using o1)
  · unfold coin at h
    split_ifs at h <;> cases h <;> exact late _ rfl rfl rfl (by omega) (by simp [Step.rank]) (by simp [Step.rank])
  · unfold spread at h
    obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    exact late _ rfl rfl rfl (by omega) (by simp [Step.rank]) (by simpa [Step.rank] using o1)
  · unfold gather at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact late _ rfl rfl rfl (by omega) (by simp [Step.rank]) (by simpa [Step.rank] using o1)
  · unfold «show» at h
    obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact late _ rfl rfl rfl (by omega) (by simp [Step.rank]) (by simpa [Step.rank] using o1)
  · cases h
end Machine

namespace Real
open Frame
variable {Pr K G Col Dg Y : Type} {A : Kinds} {k : ℕ} {w : Frame p Pr A K G Col k} [Fintype Pr] {z : Draws w Dg Y}
  {σ σ' σ'' : State w Dg} {r : w.τ.Run}
/-- What the book keeps under the rule Safe. -/
structure Kept (b : w.Book) : Prop where
  seeds : ∀ y ∈ b.seedTests, Safe b y.1 (p.row y.2) false
  tails : ∀ y ∈ b.tailTests, Safe b y.1 y.2 true
  sub : b.exposed ⊆ b.exposedTail
  wiped : b.cleared ⊆ b.wiped
  taken : ∀ π, p.party (w.attempt π) (w.point π) ∈ b.corrupt → π ∈ b.cleared ∨ π ∈ b.exposedTail
  apart : ∀ y ∈ b.tails, y ∉ b.tailTests
theorem Kept.step {b : w.Book} (h : Kept b) (x : w.Call) : Kept (b.step Safe x) := by
  unfold Book.step
  split_ifs with c
  swap
  · exact h
  have h1 := h.sub
  have h2 := h.wiped
  have h3 := h.taken
  have h4 := h.apart
  refine ⟨c.1, c.2, ?_, ?_, ?_, ?_⟩ <;> clear c <;> cases x <;> simp only [Book.move] <;> (try split_ifs) <;>
    first | assumption | skip
  · intro π a
    simp only [mem_union, mem_filter, mem_compl] at a ⊢
    exact a.imp (h1 ·) fun a => ⟨fun b => a.1 (h2 b), a.2⟩
  · exact insert_subset_insert _ h2
  · exact h2.trans (subset_insert _ _)
  · intro π a
    simp only [mem_union, mem_filter, mem_compl, mem_insert] at a ⊢
    by_cases d : π ∈ b.cleared
    · exact .inl d
    · exact .inr (a.elim (fun a => .inr ⟨d, a⟩) fun a => .inl ((h3 π a).resolve_left d))
  · exact fun π a => (h3 π a).imp_left (mem_insert_of_mem ·)
  · rename_i c
    intro y a
    rcases mem_insert.1 a with rfl | a
    exacts [c, h4 y a]
  · rename_i c
    intro y a d
    rcases mem_insert.1 d with rfl | d
    exacts [c a, h4 y a d]
theorem steady_grows (b : w.Book) (x : w.Call) : b.exposedTail ⊆ (b.step Safe x).exposedTail ∧
    b.tails ⊆ (b.step Safe x).tails ∧ b.tailTests ⊆ (b.step Safe x).tailTests ∧
    ((∀ r v, x ≠ .testTail r v) → (b.step Safe x).tailTests = b.tailTests) := by
  unfold Book.step
  split_ifs
  · cases x <;> simp only [Book.move] <;> (try split_ifs) <;> simp
  · simp
theorem Kept.tail {b : w.Book} (h : Kept b) {v} (hv : (r, v) ∉ b.tailTests) :
    (r, v) ∈ (b.step Safe (.tail r v)).tails := by
  have e : b.move (.tail r v) = { b with tails := insert (r, v) b.tails } := if_pos hv
  rw [Book.step, e, if_pos ⟨h.seeds, h.tails⟩]
  exact mem_insert_self _ _
theorem tail_again {b : w.Book} {v} (hv : (r, v) ∈ b.tails) : b.step Safe (.tail r v) = b := by
  simp only [Book.step, Book.move, insert_eq_of_mem hv, ite_self]
theorem test_again {b : w.Book} {v} (hv : (r, v) ∈ b.tailTests) : b.step Safe (.testTail r v) = b := by
  simp only [Book.step, Book.move, insert_eq_of_mem hv, ite_self]

abbrev State.runOf (σ : State w Dg) (π : Pr) : w.τ.Run := (w.attempt π, (σ.mem π).joins)
structure Steady (σ : State w Dg) : Prop where
  book : Kept σ.book
  own : ∀ π, (σ.mem π).Own (w.attempt π)
  record : ∀ r D, σ.record r = some D → ∃ π, σ.runOf π = r ∧ (σ.mem π).passed ∧
    D = ((σ.mem π).counted, (σ.mem π).files)
  recorded : ∀ π, (σ.mem π).passed → σ.record (σ.runOf π) ≠ none
/-- σ' is a later state. -/
structure Grows (σ σ' : State w Dg) : Prop where
  mem : ∀ π, (σ.mem π).Ext (σ'.mem π)
  record : ∀ r D, σ.record r = some D → σ'.record r = some D
  tests : σ.book.tailTests ⊆ σ'.book.tailTests
theorem Grows.refl (σ : State w Dg) : Grows σ σ := ⟨fun _ => .refl _, fun _ _ => id, subset_rfl⟩
theorem Grows.trans (h : Grows σ σ') (h' : Grows σ' σ'') : Grows σ σ'' :=
  ⟨fun π => (h.mem π).trans (h'.mem π), fun r D a => h'.record r D (h.record r D a), h.tests.trans h'.tests⟩
theorem steady_start : Steady ({} : State w Dg) :=
  ⟨⟨nofun, nofun, subset_rfl, subset_rfl, nofun, nofun⟩, fun _ => ⟨by simp [Member.rank], nofun, nofun,
    by simp [Member.rank], nofun⟩, nofun, nofun⟩
theorem Steady.book_step (h : Steady σ) (hm : σ'.mem = σ.mem) (hr : σ'.record = σ.record)
    (hb : σ'.book = σ.book ∨ ∃ c, σ'.book = σ.book.step Safe c) : Steady σ' ∧ Grows σ σ' := by
  refine ⟨⟨?_, hm ▸ h.own, ?_, ?_⟩, fun π => hm ▸ .refl _, fun _ _ a => hr ▸ a, ?_⟩
  · rcases hb with e | ⟨c, e⟩ <;> rw [e]
    exacts [h.book, h.book.step c]
  · simpa only [State.runOf, hm, hr] using h.record
  · simpa only [State.runOf, hm, hr] using h.recorded
  · rcases hb with e | ⟨c, e⟩ <;> rw [e]
    exact (steady_grows _ c).2.2.1
theorem Steady.round_step (h : Steady σ) {π J x m y} (ho : round (plan z) (env z π J) (σ.mem π) x = some (m, y))
    (hm : σ'.mem = Function.update σ.mem π m) (hb : σ'.book = σ.book)
    (hr : σ'.record = fun r => if m.passed ∧ r = (w.attempt π, m.joins) ∧ σ.record r = none then
      some (m.counted, m.files) else σ.record r) : Steady σ' ∧ Grows σ σ' := by
  have ex : ∀ ρ, (σ.mem ρ).Ext (σ'.mem ρ) := fun ρ => by
    rw [hm]
    by_cases c : ρ = π
    · subst c; rw [Function.update_self]; exact (round_ext ho).1
    · rw [Function.update_of_ne c]; exact .refl _
  have own : ∀ ρ, (σ'.mem ρ).Own (w.attempt ρ) := fun ρ => by
    rw [hm]
    by_cases c : ρ = π
    · subst c; rw [Function.update_self]; exact round_own ho (h.own ρ)
    · rw [Function.update_of_ne c]; exact h.own ρ
  have rec' : ∀ r D, σ.record r = some D → σ'.record r = some D := fun r D a => by
    rw [hr]; exact (if_neg fun c => by simp [a] at c).trans a
  have mπ : σ'.mem π = m := by rw [hm, Function.update_self]
  refine ⟨⟨hb ▸ h.book, own, fun r D a => ?_, fun ρ a => ?_⟩, ex, rec', hb ▸ subset_rfl⟩
  · rw [hr] at a
    dsimp only at a
    split_ifs at a with c
    · exact ⟨π, by rw [State.runOf, mπ, c.2.1], mπ ▸ c.1, by rw [mπ]; exact (Option.some.inj a).symm⟩
    · obtain ⟨ρ, a1, a2, a3⟩ := h.record r D a
      have g := (h.own ρ).passed.1 a2
      exact ⟨ρ, by rw [State.runOf, (ex ρ).joins (by omega)]; exact a1, (own ρ).passed.2 (g.trans (ex ρ).rank),
        by rw [(ex ρ).counted (by omega), (ex ρ).files (by omega)]; exact a3⟩
  · by_cases c : ρ = π
    · subst c
      rw [hr, State.runOf, mπ]
      dsimp only
      split_ifs with d
      · nofun
      · exact fun g => d ⟨mπ ▸ a, rfl, g⟩
    · have e : σ'.mem ρ = σ.mem ρ := by rw [hm, Function.update_of_ne c]
      obtain ⟨D, g⟩ := Option.ne_none_iff_exists'.1 (h.recorded ρ (e ▸ a))
      rw [State.runOf, e, rec' _ D g]
      nofun

/-- Held points off each polynomial of degree f, or two records in the run r. -/
def Off (σ : State w Dg) (r : w.τ.Run) : Prop := Bent σ ∨ ∃ π π', σ.runOf π = r ∧ σ.runOf π' = r ∧ (σ.mem π).passed ∧
  (σ.mem π').passed ∧ ((σ.mem π).counted, (σ.mem π).files) ≠ ((σ.mem π').counted, (σ.mem π').files)
theorem heldAt_grows (h : Steady σ) (g : Grows σ σ') {i d j y} (a : heldAt σ r i d j = some y) :
    heldAt σ' r i d j = some y := by
  obtain ⟨π, a1, a⟩ := Option.bind_eq_some_iff.1 a
  split_ifs at a with c
  obtain ⟨u, a2, a3⟩ := Option.bind_eq_some_iff.1 a
  have t := (h.own π).held i (by simp [a2])
  rw [heldAt, a1, Option.bind_some, (g.mem π).joins (by omega), (g.mem π).held t, if_pos c, a2]
  exact a3
theorem passed_grows (h : Steady σ) (h' : Steady σ') (g : Grows σ σ') {π} (a : (σ.mem π).passed) :
    σ'.runOf π = σ.runOf π ∧ (σ'.mem π).passed ∧ (σ'.mem π).counted = (σ.mem π).counted ∧
      (σ'.mem π).files = (σ.mem π).files :=
  have t := (h.own π).passed.1 a
  ⟨by rw [State.runOf, (g.mem π).joins (by omega)], (h'.own π).passed.2 (t.trans (g.mem π).rank),
    (g.mem π).counted (by omega), (g.mem π).files (by omega)⟩
theorem Off.grows (h : Steady σ) (h' : Steady σ') (g : Grows σ σ') (a : Off σ r) : Off σ' r := by
  rcases a with ⟨r', i, d, a⟩ | ⟨π, π', a1, a2, a3, a4, a5⟩
  · exact .inl ⟨r', i, d, fun ⟨c, b⟩ => a ⟨c, fun j y u => b j y (heldAt_grows h g u)⟩⟩
  · obtain ⟨b1, b2, b3, b4⟩ := passed_grows h h' g a3
    obtain ⟨c1, c2, c3, c4⟩ := passed_grows h h' g a4
    exact .inr ⟨π, π', b1.trans a1, c1.trans a2, b2, c2, by rwa [b3, b4, c3, c4]⟩
theorem Off.untrue (h : Steady σ) {v} (t : (r, v) ∈ σ.book.tailTests) (a : Off σ r) : Untrue z σ := by
  rcases a with a | ⟨π, π', a1, a2, a3⟩
  · exact .inr (.inr (.inr (.inr (.inl a))))
  · refine .inr (.inr (.inr (.inl ⟨π, π', (congrArg Prod.fst (a1.trans a2.symm)), congrArg Prod.snd (a1.trans a2.symm),
      ?_, a3⟩)))
    have e : w.attempt π = r.1 := congrArg Prod.fst a1
    change #(w.exposedIn _ (σ.runOf π)) ≤ _
    rw [a1, e]
    refine le_trans (card_le_card fun j hj => ?_) (h.book.tails _ t).1
    obtain ⟨a, x, b, c⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨a, x, b, fun ⟨ρ, d, e⟩ => c ⟨ρ, fun f => d (h.book.sub f), e⟩⟩

theorem kept_some {j y} (a : kept z σ r j = some y) : ∃ π, (r.2 j).bind (·.2.getLeft?) = some π ∧ σ.runOf π = r ∧
    w.point π = j ∧ (σ.mem π).passed ∧ Whole (env z π (σ.mem π).joins) (σ.mem π) ∧
    y = fun v => (Session.column (plan z) (env z π (σ.mem π).joins) (σ.mem π) 0 v).1.2 := by
  obtain ⟨π, a1, a⟩ := Option.bind_eq_some_iff.1 a
  split_ifs at a with c
  unfold carry at a
  split_ifs at a with d
  exact ⟨π, a1, c.1, c.2, d.1, d.2, (Option.some.inj a).symm⟩
theorem kept_mem (h : Steady σ) {j y} (a : kept z σ r j = some y) : j ∈ p.committee r.1 ∧ σ.record r ≠ none := by
  obtain ⟨π, a1, a2, -, a4, -⟩ := kept_some a
  subst a2
  obtain ⟨x, b, -⟩ := Option.bind_eq_some_iff.1 a1
  exact ⟨(h.own π).joins j (by simp [show (σ.mem π).joins j = some x from b]), h.recorded π a4⟩
/-- A holder holds a point of each dealer of the record. -/
theorem kept_held (h : Steady σ) (n : ¬ Off σ r) {D j y} (hD : σ.record r = some D) (a : kept z σ r j = some y) :
    p.T r.1 ≤ #(dom (p := p) r.1 D.1) ∧ ∃ s : F → p.Row,
      (∀ i ∈ dom (p := p) r.1 D.1, ∃ d, D.1 i = some d ∧ heldAt σ r i d j = some (s i)) ∧
      y = fun v => (through (w.base.low (p.T r.1) (dom (p := p) r.1 D.1)) (fun i => (s i).1) 0 v).1.2 := by
  obtain ⟨π, a1, a2, a3, a4, a5, a6⟩ := kept_some a
  obtain ⟨ρ, b1, b2, b3⟩ := h.record r D hD
  have e : (σ.mem π).counted = D.1 := by
    rw [b3]
    exact congrArg Prod.fst (not_not.1 fun c => n (.inr ⟨π, ρ, a2, b1, a4, b2, c⟩))
  have t := (h.own π).passed.1 a4
  subst a2
  refine ⟨e ▸ (h.own π).dealers (by omega), fun i => (share (σ.mem π) i).getD 0, fun i hi => ?_, e ▸ a6⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (mem_dom.1 hi).2
  obtain ⟨-, o, ho⟩ := (h.own π).counted i d (e ▸ hd)
  have := a5 i (by rw [dealers, e]; exact hi)
  rw [share, ho, Option.bind_some] at this
  obtain ⟨u, rfl⟩ := Option.isSome_iff_exists.1 this
  refine ⟨d, hd, ?_⟩
  rw [heldAt, a1, Option.bind_some, if_pos ⟨rfl, a3⟩]
  simp [share, ho]
theorem poly_column' {D : Record w Dg} (j : F) : Poly (p.f r.1 + 1) (column σ r D j) := by
  refine Poly.sum _ fun i _ => Poly.smul _ (poly_fst ?_)
  unfold truth
  cases D.1 i with
  | none => exact poly_zero
  | some d => exact ⟨_, fun _ => rfl⟩
variable (low : ∀ n M, n ≤ #M → w.base.low n M ⊆ M)
include low
theorem kept_true (h : Steady σ) (n : ¬ Off σ r) {D j y} (hD : σ.record r = some D) (a : kept z σ r j = some y) :
    y = fun v => (column σ r D 0 j v).1.2 := by
  obtain ⟨hT, s, hs, rfl⟩ := kept_held h n hD a
  refine funext fun v => ?_
  rw [column, through_congr fun i hi => ?_]
  obtain ⟨d, b1, b2⟩ := hs i (low _ _ hT hi)
  simp only [truth, b1, Option.map_some, Option.getD_some, family]
  rw [fitted_spec (not_not.1 fun c => n (.inl ⟨r, i, d, c⟩)) (kept_mem h a).1 b2]
/-- With more than f holders the true points stay. -/
theorem column_stays (h : Steady σ) (h' : Steady σ') (g : Grows σ σ') (n : ¬ Off σ' r) {D} (hD : σ.record r = some D)
    (hf : p.f r.1 < #{j ∈ p.committee r.1 | (kept z σ r j).isSome}) (x : F) : column σ' r D 0 x = column σ r D 0 x := by
  have n0 : ¬ Off σ r := fun c => n (c.grows h h' g)
  obtain ⟨j₀, hj₀⟩ := card_pos.1 (Nat.zero_lt_of_lt hf)
  obtain ⟨y₀, k₀⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj₀).2
  have hT := (kept_held h n0 hD k₀).1
  rw [column, column, through_congr fun i hi => ?_]
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (mem_dom.1 (low _ _ hT hi)).2
  simp only [truth, hd, Option.map_some, Option.getD_some, family]
  refine congrArg (fun t : F → p.Row => (t x).1) (poly_ext (m := p.f r.1 + 1) ⟨_, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩ hf
    fun j hj => ?_)
  obtain ⟨y, a⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
  obtain ⟨-, s, hs, -⟩ := kept_held h n0 hD a
  obtain ⟨d', b1, b2⟩ := hs i (low _ _ hT hi)
  obtain rfl : d' = d := Option.some.inj (b1.symm.trans hd)
  rw [fitted_spec (not_not.1 fun c => n0 (.inl ⟨r, i, d', c⟩)) (mem_filter.1 hj).1 b2,
    fitted_spec (not_not.1 fun c => n (.inl ⟨r, i, d', c⟩)) (mem_filter.1 hj).1 (heldAt_grows h g b2)]
end Real
end Seed.Session
