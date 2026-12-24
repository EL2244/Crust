import RobustTables.Witness.Names.SaysAhead

/-! # A batch up to the tests of (A2) -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Batch
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {key : Key} {g : X.Fixed} {t : Twist X} {b : Name}
namespace Batch
/-- A round in which all parties answer. -/
theorem round_ok {Z : X.Cheats} {u u' : Both' Z} {S : Finset p.Party} {r : X.Round} {x} (h : Runs C C' Q key g Z (round S r).run u x u') :
    ∃ a, Runs C C' Q key g Z (order (.round S r)) u a u' ∧ ((∀ j ∈ S, a j ≠ none) → ∃ m, x = .ok m ∧ ∀ j ∈ S, a j = some (m j)) := by
  obtain ⟨a, w, h1, h2⟩ := path_run_lift_bind.1 h
  rcases path_run_bind.1 h2 with ⟨e, h3, rfl⟩ | ⟨_, w', h3, h4⟩
  · obtain ⟨rfl, ⟨-, j, hj⟩ | ⟨e', -⟩⟩ := runs_raise h3
    · simp only [Event.all, empty_union, mem_filter] at hj
      exact ⟨a, h1, fun ok => (ok j hj.1 hj.2).elim⟩
    · cases e'
  · obtain ⟨rfl, -⟩ := runs_raise h3
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨a, h1, fun ok => ⟨_, rfl, fun j hj => ?_⟩⟩
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (ok j hj)
    rw [e]; rfl
/-- All parties answer if the honest ones and the cheaters do. -/
theorem all_answer {β : Type} {S : Finset p.Party} {a : p.Party → Option β} (h : ∀ j ∈ S \ C, a j ≠ none) (h' : ∀ j ∈ C, a j ≠ none) : ∀ j ∈ S, a j ≠ none :=
  fun j hj => if c : j ∈ C then h' j c else h j (mem_sdiff.2 ⟨hj, c⟩)
/-- The part of a batch from the answers to (A2) on. -/
def tests (A : Mat) (b : Name) (K : Finset Name) (s : Salt) (slot : Name → X.R.Slot) (roots : p.Party → Dig)
    (o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed)) (y : p.Party → Name → X.Sums) : X.Work (List Stock) := do
  K.toList.forM fun a => examine (X.crew b) K s a (slot a) (fun j => ((o j).2 a).2) (y · a)
  let again : p.Party → Dig ← does (each p.N fun j => rootOf A b K j (o j))
  raise { named := {j ∈ X.crew b | again j ≠ roots j} }
  ((X.attempts b).filter (· ∉ K)).mapM fun a => do
    let x := X.stocked A a fun j => ((o j).1 a).2
    orders (.notice (X.crew b) (.take a x.w)); pure x
variable (C C' key g t b) in
/-- The state and all answers before these tests. -/
structure Before (K : Finset Name) (s : Salt) (slot : Name → X.R.Slot) (roots : p.Party → Dig)
    (o : p.Party → (Name → Salt × Sent) × (Name → Salt × X.Claimed)) (y : p.Party → Name → X.Sums) (u : Here C key t) : Prop where
  set : Firm.Set C key g _ u
  zero : Zero u.2
  sub : K ⊆ (X.attempts b).toFinset
  fixed : ∀ y ∈ X.items b, y ∈ u.1.fixed
  slots : ∀ a ∈ X.attempts b, slot a = (u.2.1.at' (some (.attempt a))).slot
  passed : Passed C b K u.2.1
  waits : ∀ x ∈ X.attempts b, x ∉ K → Waiting C b x u.2.2.1
  stood : ∀ j ∈ X.crew b ∩ C, (u.1.roots b).1 j = some (root key g b j) ∧ Known key g (u.1.roots b).2 b j ∧ Known key g u.1.asked b j ∧ roots j = root key g b j
  rooted : ∀ j ∈ X.crew b \ C, Rooted C' key g b j (roots j) u.2
  opened : ∀ j ∈ X.crew b \ C, ∀ x ∈ X.leaves b j,
    if x ∈ K then (o j).2 x = ((u.2.1.formed j x).1, g.truth C' u.2.1 u.2.2.2 x j) else (o j).1 x = u.2.1.formed j x
  told : ∀ j ∈ X.crew b \ C, ∀ x ∈ K, Firm.Sent' u.2 j (.inl (.sums x K s (y j x))) ∧ True' C' key g u.2 j (.inl (.sums x K s (y j x)))
  opens : ∀ j ∈ X.crew b ∩ C, ∀ x ∈ X.leaves b j,
    (o j).1 x = (0, mine key g x j + t.commit) ∧ (o j).2 x = (0, { shown g x j with keys := fun l => (shown g x j).keys l + t.keys })
  sums : ∀ j ∈ X.crew b ∩ C, y j = 0
/-- Known calls stay known. -/
theorem Known.later {T T' : X.Asked} {j} (h : Known key g T b j) (held : g.Holds T') (sub : ∀ z, T z ≠ none → T' z ≠ none) : Known key g T' b j := by
  have one {z} (e : T z = some (g.early z)) : T' z = some (g.early z) := by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (sub z (e.trans_ne nofun))
    rw [hy, held z y hy]
  exact ⟨one h.1, fun a ha => one (h.2 a ha)⟩

/-- No event ends the batch before the tests. -/
theorem before (sz : StaysZero) (fine : X.Fine C C' ε) {size u r u'} (i : Begins C key g t Q b size u) (h : Runs C C' Q key g _ (prepare key.1.2 b size).run u r u') :
    ∃ K s slot roots o y w, Before C C' key g t b K s slot roots o y w ∧ Runs C C' Q key g _ (tests key.1.2 b K s slot roots o y).run w r u' := by
  have k := Sound.keeps; have k' := keepsNet
  have say := saysAhead p X C C' Q ε key g t fine
  have zr {α} {A : X.Office α} {v a v'} (h : Runs C C' Q key g (cheat C key.pub t) A v a v') (z : Zero v.2) : Zero v'.2 := sz p X C C' Q ε key g t fine _ _ _ _ _ (runs_plain.2 h) z
  have calm {K x v v'} (h : Runs C C' Q key g (cheat C key.pub t) (settle b K).run v x v') : x = .ok () ∧ Quiet g _ v v' := by
    obtain ⟨a, w, h1, h2⟩ := path_run_lift_bind.1 h
    obtain rfl := (say v w b ∅).1 K a h1
    obtain ⟨rfl, rfl⟩ := h2
    rcases runs_settle h1 with ⟨-, q⟩ | ⟨_, e, -⟩
    exacts [⟨rfl, q⟩, nomatch e]
  have bud : Budget b (u.2.2.1.desk.book.tries + (X.attempts b).length) u.2 :=
    Nat.add_le_add_left ((card_filter_le _ _).trans (List.toFinset_card_le _)) _
  replace h := path_run_lift_bind.1 h
  obtain ⟨slot, u₁, h₁, h⟩ := h
  obtain ⟨n₁, un₁, st₁, fx₁, sl₁⟩ := makes_of k k' p X C C' Q ε key g _ fine b u slot u₁ i.set i.fresh h₁
  have i₁ := (i.set.runs k k' fine h₁).1
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₂, rfl⟩ | ⟨_, u₂, h₂, h⟩
  · cases (calm h₂).1
  have q₂ := (calm h₂).2
  have n₂ := quiet_inside q₂ b
  obtain ⟨i₂, l₂, f₂, -⟩ := i₁.runs k k' fine h₂
  have fx₂ : ∀ y ∈ X.items b, y ∈ u₂.1.fixed := fun y hy => f₂ (fx₁ y hy)
  have lock {x v} (h₃ : Runs C C' Q key g _ (round (X.crew b) (.lock b)).run u₂ x v) : ∃ a m, x = .ok m ∧ (∀ j ∈ X.crew b, a j = some (m j)) ∧
      (Inside _ b u₂ v ∧ Unheld b v.2 ∧ v.1.roots b = (a, v.1.asked) ∧ ∀ j ∈ X.crew b \ C, v.2.1.stage j b = .locked ∧ ∃ r, a j = some r ∧ Rooted C' key g b j r v.2) ∧
      ∀ j ∈ C, a j = some (root key g b j) ∧ Known key g v.1.asked b j := by
    obtain ⟨a, h, w⟩ := round_ok h₃
    have s := locks_of k k' p X C C' Q ε key g _ fine b u₂ a v i₂ (un₁.quiet q₂) (q₂.front ▸ st₁) h
    have c := (say u₂ v b _).2.1 a fx₂ i₂.net.holds h
    obtain ⟨m, e, got⟩ := w (all_answer (fun j hj => (s.2.2.2 j hj).2.elim fun _ e => e.1.trans_ne nofun) fun j hj => (c j hj).1.trans_ne nofun)
    exact ⟨a, m, e, got, s, c⟩
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₃, rfl⟩ | ⟨roots, u₃, h₃, h⟩
  · obtain ⟨_, _, e', -⟩ := lock h₃; cases e'
  obtain ⟨a₀, _, e', got, ⟨n₃, un₃, stood, st₃⟩, kn⟩ := lock h₃
  cases e'
  obtain ⟨i₃, l₃, f₃, -⟩ := i₂.runs k k' fine h₃
  replace h := path_run_lift_bind.1 h
  obtain ⟨_, u₄, h₄, h⟩ := h
  obtain ⟨n₄, s₄, rd₄⟩ := readies_of k k' p X C C' Q ε key g _ fine b u₃ u₄ i₃ un₃ (fun j hj => (st₃ j hj).1) h₄
  obtain ⟨i₄, -, f₄, -⟩ := i₃.runs k k' fine h₄
  replace h := path_run_lift_bind.1 h
  obtain ⟨K, _, h₅, h⟩ := h
  obtain ⟨hK, e⟩ := path_sample.1 h₅
  obtain rfl := e.symm
  obtain ⟨sub, -⟩ := mem_subsets (by rw [List.toFinset_card_of_nodup (nodup_attempts fine.ok b)]; exact i.size) hK
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₆, rfl⟩ | ⟨_, u₆, h₆, h⟩
  · cases (calm h₆).1
  have q₆ := (calm h₆).2
  obtain ⟨i₆, -, f₆, -⟩ := i₄.runs k k' fine h₆
  have n₆' := ((n₂.trans n₃).trans n₄).trans (quiet_inside q₆ b)
  have fx₆ : ∀ y ∈ X.items b, y ∈ u₆.1.fixed := fun y hy => f₆ (f₄ (f₃ (fx₂ y hy)))
  have opens {x v} (h₇ : Runs C C' Q key g _ (round (X.crew b) (.opens b K)).run u₆ x v) := (round_ok h₇).imp fun a h =>
    have s := opens_of k k' p X C C' Q ε key g _ fine b K u₆ a v i₆ (rd₄.quiet q₆) sub (le_trans ((n₁.trans n₆').1.budget _ bud) i.cap) h.1
    have c := (say u₆ v b _).2.2.1 K a fx₆ h.1
    And.intro (h.2 (all_answer (fun j hj => (s.2.2.2.2.2.2 j hj).elim fun _ e => e.1.trans_ne nofun) fun j hj => (c j hj).elim fun _ e => e.1.trans_ne nofun)) (And.intro s c)
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₇, rfl⟩ | ⟨o, u₇, h₇, h⟩
  · obtain ⟨_, ⟨_, e', -⟩, -⟩ := opens h₇; cases e'
  obtain ⟨a₇, ⟨_, e', got₇⟩, ⟨n₇, s₇, ps₇, -, wt₇, sm₇, op₇⟩, ch₇⟩ := opens h₇
  cases e'
  obtain ⟨i₇, -, f₇, -⟩ := i₆.runs k k' fine h₇
  replace h := path_run_lift_bind.1 h
  obtain ⟨s, _, h₈, h⟩ := h
  obtain ⟨-, e⟩ := path_sample.1 h₈
  obtain rfl := e.symm
  have sums {x v} (h₉ : Runs C C' Q key g _ (round (X.crew b) (.sums K s)).run u₇ x v) := (round_ok h₉).imp fun a h =>
    have z := sums' p X C C' Q ε key g _ fine b K s u₇ a v ps₇ sub sm₇ h.1
    have c := (say u₇ v b _).2.2.2.1 K s a h.1
    And.intro (h.2 (all_answer (fun j hj => (z.2.2.2.2 j hj).elim fun _ e => e.1.trans_ne nofun) fun j hj => (c j hj).trans_ne nofun)) (And.intro z c)
  replace h := path_run_bind.1 h
  rcases h with ⟨e, h₉, rfl⟩ | ⟨y, u₉, h₉, h⟩
  · obtain ⟨_, ⟨_, e', -⟩, -⟩ := sums h₉; cases e'
  obtain ⟨a₉, ⟨_, e', got₉⟩, ⟨n₉, s₉, w₉, ps₉, tl₉⟩, ch₉⟩ := sums h₉
  cases e'
  obtain ⟨i₉, l₉, f₉, -⟩ := i₇.runs k k' fine h₉
  obtain ⟨-, l₃₉, -, a₃₉⟩ := i₃.runs k k' fine (path_bind.2 ⟨_, _, h₄, path_bind.2 ⟨_, _, h₆, path_bind.2 ⟨_, _, h₇, h₉⟩⟩⟩ :
    Runs C C' Q key g _ (_ >>= fun _ => _ >>= fun _ => _ >>= fun _ => _) u₃ _ u₉)
  have s₃₉ := ((s₄.trans (quiet_same q₆)).trans s₇).trans s₉
  have keep {s t : X.State} (l : Later s t) (n : ∀ y ∈ X.items b, s.1.names (some y) ≠ none) : ∀ y ∈ X.items b, t.1.names (some y) ≠ none := fun y hy => by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (n y hy); rw [l.names _ m e]; exact Option.some_ne_none _
  have nm₇ : ∀ y ∈ X.items b, u₇.2.1.names (some y) ≠ none := keep (i₆.runs k k' fine h₇).2.1 (rd₄.quiet q₆).named
  refine ⟨K, s, slot, roots, o, y, u₉, ⟨i₉, zr h₉ (zr h₇ (zr h₆ (zr h₄ (zr h₃ (zr h₂ (zr h₁ i.zero)))))), sub, fun y hy => f₉ (f₇ (fx₆ y hy)), fun a ha => ?_, ps₉, w₉ ▸ wt₇,
    fun j hj => ?_, fun j hj => ?_, fun j hj x hx => ?_, fun j hj x hx => ?_, fun j hj => ?_, fun j hj => ?_⟩, h⟩
  · have m := mem_attempts.1 ha
    rw [sl₁ a ha, later_at l₃₉ (un₃.named _ m), later_at l₃ ((un₁.quiet q₂).named _ m), later_at l₂ (un₁.named _ m)]
  · have c := kn j (mem_inter.1 hj).2
    rw [s₃₉.2, stood]
    exact ⟨c.1, c.2, Known.later c.2 i₉.net.holds a₃₉, Option.some.inj ((got j (mem_inter.1 hj).1).symm.trans c.1)⟩
  · obtain ⟨-, r, e, rt⟩ := st₃ j hj
    cases (got j (mem_sdiff.1 hj).1).symm.trans e
    exact rt.later i₃.sane l₃₉ s₃₉ un₃.named
  · obtain ⟨r, e, op⟩ := op₇ j hj
    cases (got₇ j (mem_sdiff.1 hj).1).symm.trans e
    rw [s₉.1, later_truth l₉ i₇.sane (nm₇ _ (mem_attempts.1 (mem_leaves.1 hx).1))]
    exact op x hx
  · obtain ⟨r, e, tl⟩ := tl₉ j hj
    cases (got₉ j (mem_sdiff.1 hj).1).symm.trans e
    exact tl x hx
  · obtain ⟨r, e, op⟩ := ch₇ j (mem_inter.1 hj).2
    cases (got₇ j (mem_inter.1 hj).1).symm.trans e
    exact op
  · exact Option.some.inj ((got₉ j (mem_inter.1 hj).1).symm.trans (ch₉ j (mem_inter.1 hj).2))
end Batch

end RobustTables.Witness.Names
