import Refine.Seed.Proof.Batch.Record

/-! # The stages of the late notes -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

open _root_.Seed.Phase (note late recorded under catchUp joinsIn Plan Inbox Types)

section Machine
variable {τ : Types} (q : Plan F τ) (m : Member F τ) (x : Inbox F τ)

theorem late_shape (k s) : ∃ a d, late q m x k s = { m with seen := a, twice := d } := by
  unfold late; split
  exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
theorem note_seen (k) {s s' : Step} (h : s' ≠ s) : (note q m x k s).seen s' = m.seen s' := by
  simp only [note, Function.update_of_ne h]
theorem late_seen (k) {s s' : Step} (h : s' ≠ s) : (late q m x k s).seen s' = m.seen s' := by
  unfold late; split
  exacts [note_seen q m x k h, rfl]

theorem late_congr {n n' : Member F τ} {x x' : Inbox F τ} (k) {s} (h1 : n.out = n'.out) (h2 : n.seen s = n'.seen s)
    (h3 : x.1 s = x'.1 s) : (late q n x k s).seen s = (late q n' x' k s).seen s := by
  have e1 : active q n = active q n' := by simp only [active, h1]
  have e2 : (under x k).1 s = (under x' k).1 s := by simp only [under, h3]
  unfold late
  by_cases c : ¬ q.timely ∨ ∀ j ∈ active q n', ((under x' k).1 s j).isSome → (n'.seen s j).isSome
  · rw [if_pos (by rwa [e1, e2, h2]), if_pos c]
    simp only [note, Function.update_self, e1, e2, h2]
    congr!
  · rw [if_neg (by rwa [e1, e2, h2]), if_neg c]; exact h2

/-- The member has no joins and takes none. -/
def Unjoined : Prop := m.joins = none ∧ (q.timely ∨ ∃ j ∈ active q m, joinsIn q m (under x (.name (nameOf q m))).1 j = none)
/-- The joins after the late notes. -/
noncomputable def joinsAfter : Option (F → Option τ.EK) :=
  if Unjoined q m x then m.joins else (m.joins <|> some (joinsIn q m (under x (.name (nameOf q m))).1))
/-- The state that has noted joins and decisions, and the one that has noted dealings and statements too. -/
noncomputable def second : Member F τ := note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide
noncomputable def runAfter : Ctx τ := .run (runOf q { m with joins := joinsAfter q m x })
noncomputable def fourth : Member F τ :=
  late q (late q { second q m x with joins := joinsAfter q m x } x (runAfter q m x) .deal) x (runAfter q m x) .state

theorem second_shape : ∃ a d, second q m x = { m with seen := a, twice := d } ∧ a .deal = m.seen .deal := by
  have := (note_seen q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) (s := .decide) (s' := .deal)
    (by simp)).trans (late_seen q m x _ (by simp))
  unfold second
  obtain ⟨a, d, e⟩ := late_shape q m x (.name (nameOf q m)) .join
  rw [e] at this ⊢
  exact ⟨_, _, rfl, this⟩

theorem catchUp_first : catchUp q m x = if Unjoined q m x then second q m x else
    note q (late q (fourth q m x) x (.counted (recorded q (fourth q m x))) .spread) x
      (.counted (recorded q (fourth q m x))) .gather := by
  unfold catchUp fourth runAfter joinsAfter
  dsimp only
  change (if (second q m x).joins = none ∧ (q.timely ∨ ∃ j ∈ active q (second q m x),
    joinsIn q (second q m x) (under x (.name (nameOf q (second q m x)))).1 j = none) then second q m x else _) = _
  rw [show note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide = second q m x from rfl]
  obtain ⟨a, d, e, -⟩ := second_shape q m x
  rw [e]
  by_cases h : Unjoined q m x
  · exact (if_pos h).trans (if_pos h).symm
  · rw [if_neg h, if_neg h]; exact if_neg h

theorem fourth_shape : ∃ a d, fourth q m x = { m with joins := joinsAfter q m x, seen := a, twice := d } ∧
    a .deal = (late q { m with joins := joinsAfter q m x } x (runAfter q m x) .deal).seen .deal := by
  unfold fourth
  obtain ⟨a, d, e, e'⟩ := second_shape q m x
  rw [e]
  have h1 := late_seen q (late q { m with joins := joinsAfter q m x, seen := a, twice := d } x (runAfter q m x) .deal) x
    (runAfter q m x) (s := .state) (s' := .deal) (by simp)
  have h2 : (late q { m with joins := joinsAfter q m x, seen := a, twice := d } x (runAfter q m x) .deal).seen .deal =
      (late q { m with joins := joinsAfter q m x } x (runAfter q m x) .deal).seen .deal :=
    late_congr q _ rfl e' rfl
  obtain ⟨a1, d1, e1⟩ := late_shape q { m with joins := joinsAfter q m x, seen := a, twice := d } x (runAfter q m x) .deal
  rw [e1] at h1 h2 ⊢
  obtain ⟨a2, d2, e2⟩ := late_shape q { m with joins := joinsAfter q m x, seen := a1, twice := d1 } x (runAfter q m x) .state
  rw [e2] at h1 ⊢
  exact ⟨_, _, rfl, h1.trans h2⟩

theorem catchUp_shape : ∃ a d, catchUp q m x = { m with joins := joinsAfter q m x, seen := a, twice := d } ∧
    a .deal = if Unjoined q m x then m.seen .deal else (fourth q m x).seen .deal := by
  rw [catchUp_first]
  split
  · obtain ⟨a, d, e, e'⟩ := second_shape q m x
    exact ⟨a, d, by rw [e, joinsAfter, if_pos ‹_›], e'⟩
  · generalize Ctx.counted (recorded q (fourth q m x)) = k
    have := (note_seen q (late q (fourth q m x) x k .spread) x k (s := .gather) (s' := .deal) (by simp)).trans
      (late_seen q _ x k (by simp))
    obtain ⟨a, d, e⟩ := late_shape q (fourth q m x) x k .spread
    obtain ⟨a', d', e', -⟩ := fourth_shape q m x
    rw [e] at this ⊢
    exact ⟨_, (note q { fourth q m x with seen := a, twice := d } x k .gather).twice, by rw [e']; rfl, this⟩

theorem recorded_congr {n n' : Member F τ} (h1 : n.batch = n'.batch) (h2 : n.out = n'.out) (h3 : n.joins = n'.joins)
    (h4 : n.seen .deal = n'.seen .deal) : recorded q n = recorded q n' := by
  have e1 : active q n = active q n' := by rw [active, h2, active]
  have e2 : runOf q n = runOf q n' := by simp only [runOf, frameOf, nameOf, e1, h1, h2, h3]
  unfold recorded
  rw [e1, e2, h4]

theorem recorded_fourth (h : ¬ Unjoined q m x) : recorded q (catchUp q m x) = recorded q (fourth q m x) := by
  obtain ⟨a, d, e, e'⟩ := catchUp_shape q m x
  obtain ⟨a', d', g, -⟩ := fourth_shape q m x
  rw [if_neg h] at e'
  rw [e]
  refine recorded_congr q ?_ ?_ ?_ e' <;> rw [g]

variable {x} {x' : Inbox F τ}
theorem joins_congr (h : x.1 .join = x'.1 .join) : (Unjoined q m x ↔ Unjoined q m x') ∧ joinsAfter q m x = joinsAfter q m x' := by
  have e : joinsIn q m (under x (.name (nameOf q m))).1 = joinsIn q m (under x' (.name (nameOf q m))).1 := by
    funext j; simp only [joinsIn, under, h]
  have : Unjoined q m x ↔ Unjoined q m x' := by simp only [Unjoined, e]
  exact ⟨this, by simp only [joinsAfter, this, e]⟩

theorem recorded_catchUp (h : x.1 .join = x'.1 .join) (g : x.1 .deal = x'.1 .deal) :
    recorded q (catchUp q m x) = recorded q (catchUp q m x') := by
  obtain ⟨a, d, e, e'⟩ := catchUp_shape q m x
  obtain ⟨a', d', f, f'⟩ := catchUp_shape q m x'
  obtain ⟨u1, u2⟩ := joins_congr q m h
  rw [e, f]
  refine recorded_congr q rfl rfl u2 (e'.trans (Eq.trans ?_ f'.symm))
  obtain ⟨_, _, k, k'⟩ := fourth_shape q m x
  obtain ⟨_, _, l, l'⟩ := fourth_shape q m x'
  rw [k, l]
  refine if_congr u1 rfl (k'.trans (Eq.trans ?_ l'.symm))
  rw [runAfter, runAfter, u2]
  exact late_congr q _ rfl rfl g
end Machine

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}

theorem inbox_congr {b K K' s} (h : K s = K' s) : (inboxAt H st π m c t b K).1 s = (inboxAt H st π m c t b K').1 s := by
  simp only [inboxAt, h]

/-- The contexts under which a member reads beside the seeds. -/
theorem contexts_reveal (hl : m.last = some .reveal) (b : List ℕ) :
    let q := planOf H st γ m
    let K := contexts H st γ π m c t b
    let x := inboxOf H st γ π m c t b
    K .join = .name (nameOf q m) ∧ K .decide = .name (nameOf q m) ∧ K .reveal = .name (nameOf q m) ∧
    K .deal = runAfter q m x ∧ K .state = runAfter q m x ∧
    K .spread = .counted (recorded q (catchUp q m x)) ∧ K .gather = .counted (recorded q (catchUp q m x)) := by
  intro q K x
  obtain ⟨a, d, e, -⟩ := catchUp_shape q m (inboxAt H st π m c t b (context q m))
  have eK : ∀ s, K s = if s = .spread ∨ s = .gather then .counted (recorded q (catchUp q m (inboxAt H st π m c t b
      (context q (catchUp q m (inboxAt H st π m c t b (context q m))))))) else
      context q (catchUp q m (inboxAt H st π m c t b (context q m))) s := fun s => by
    simp only [K, contexts, hl, ne_eq, not_true, if_false, q]
  rw [e] at eK
  have k1 : K .join = .name (nameOf q m) := (eK _).trans (if_neg (by simp))
  have j1 : ∀ K' : Step → Ctx (types st), K' .join = .name (nameOf q m) → x.1 .join = (inboxAt H st π m c t b K').1 .join :=
    fun K' h => inbox_congr (k1.trans h.symm)
  have j2 := (joins_congr q m (j1 (context q m) rfl)).2
  have k2 : K .deal = context q { m with joins := joinsAfter q m (inboxAt H st π m c t b (context q m)), seen := a, twice := d }
    .deal := (eK _).trans (if_neg (by simp))
  have r1 := recorded_catchUp q m (j1 (context q
    { m with joins := joinsAfter q m (inboxAt H st π m c t b (context q m)), seen := a, twice := d }) rfl) (inbox_congr k2)
  refine ⟨k1, (eK _).trans (if_neg (by simp)), (eK _).trans (if_neg (by simp)), ?_, (eK _).trans ((if_neg (by simp)).trans ?_),
    (eK _).trans ((if_pos (.inl rfl)).trans (by rw [r1])), (eK _).trans ((if_pos (.inr rfl)).trans (by rw [r1]))⟩
  · rw [k2, runAfter, j2]; rfl
  · rw [runAfter, j2]; rfl

end Refine.Seed.Batch.Proof
