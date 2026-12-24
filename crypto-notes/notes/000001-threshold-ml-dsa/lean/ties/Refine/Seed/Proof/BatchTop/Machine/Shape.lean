import Refine.Seed.Proof.Batch.Stages

/-! # What one round of the phase's machine keeps, over any types -/

noncomputable section
namespace Refine.Seed.BatchTop.Proof.Machine

open Classical Finset Refine.Seed
open _root_.Seed.Phase

variable {τ : Types} {q : Plan F τ} {T : _root_.Seed.Phase.Tables F τ} {e : Env F τ} {m n m' : Member F τ} {x : Inbox F τ}
  {X : Step → F → Option (Got F τ)} {o : Option (Post F τ)}

/-- A step from n to m' keeps the batch and the notes, and takes squares from the results alone. -/
structure Kept (q : Plan F τ) (X : Step → F → Option (Got F τ)) (n m' : Member F τ) : Prop where
  batch : m'.batch = n.batch
  out : m'.out = n.out
  seen : m'.seen = n.seen
  squares : m'.squares = n.squares ∨ m'.squares = decoded q n X
/-- It also keeps joins and held dealings. -/
structure Plain (q : Plan F τ) (X : Step → F → Option (Got F τ)) (n m' : Member F τ) : Prop extends Kept q X n m' where
  joins : m'.joins = n.joins
  held : m'.held = n.held
  last : m'.last = n.last ∨ m'.last ≠ some .deal

theorem some_inj {α β : Type} {a a' : α} {b b' : β} (h : some (a, b) = some (a', b')) : a = a' :=
  (Prod.mk.inj (Option.some.inj h)).1

theorem plain_follow (h : follow q e n X = some (m', o)) : Plain q X n m' := by
  unfold follow at h
  split at h
  · obtain rfl := some_inj h; exact ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inr nofun⟩
  split at h
  · rename_i a y _ hy
    have : some y = n.squares ∨ some y = decoded q n X := by
      rcases hs : n.squares with _ | u <;> rw [hs] at hy
      · exact .inr hy.symm
      · exact .inl hy.symm
    split at h <;> obtain rfl := some_inj h
    · exact ⟨⟨rfl, rfl, rfl, this⟩, rfl, rfl, .inr nofun⟩
    · exact ⟨⟨rfl, rfl, rfl, this⟩, rfl, rfl, .inl rfl⟩
  · obtain rfl := some_inj h; exact ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inl rfl⟩
theorem plain_void (h : void q n = some (m', o)) : Plain q X n m' := by
  obtain rfl := some_inj h; exact ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inr nofun⟩

/-- The state that has noted the posts of the last step. -/
abbrev notedAt (q : Plan F τ) (m : Member F τ) (x : Inbox F τ) (s : Step) : Member F τ :=
  if s.noted then note q m x (context q m s) s else m
theorem notedAt_eq (s) : notedAt q m x s = { m with seen := (notedAt q m x s).seen, twice := (notedAt q m x s).twice } := by
  unfold notedAt; split <;> rfl

/-- The step after the notes. -/
def stepAt (q : Plan F τ) (T : _root_.Seed.Phase.Tables F τ) (e : Env F τ) (n : Member F τ) (X : Step → F → Option (Got F τ))
    (x : Inbox F τ) (s : Step) : Out F τ :=
  if ¬ q.timely ∧ s.early ∧ Lacking q e n X s then follow q e n X else match s with
  | .join => deal q T e n X | .deal => state q T e n X | .state => spread q n X | .spread => gather q e n X
  | .gather => _root_.Seed.Phase.decide q e n X | .decide => follow q e n X | .reveal => blame q T n x
  | .digits => spreadKeys q e n X | .spreadKeys => gatherKeys q e n X | .gatherKeys => «show» q n X
  | .show => none
theorem round_at {s} (hl : m.last = some s) :
    _root_.Seed.Phase.round q T e m x = stepAt q T e (notedAt q m x s) (view q m x).1 x s := by
  unfold _root_.Seed.Phase.round; simp only [hl]; rfl

theorem round_none (hl : m.last = none) (h : _root_.Seed.Phase.round q T e m x = some (m', o)) :
    m' = { m with last := some .join } ∧ m.batch.val ≤ τ.f ∧ #m.out ≤ τ.f ∧ e.me ∈ active q m := by
  simp only [_root_.Seed.Phase.round, hl, _root_.Seed.Phase.join] at h
  split at h
  · exact ⟨(some_inj h).symm, ‹_›⟩
  · cases h
theorem round_reveal (hl : m.last = some .reveal) : _root_.Seed.Phase.round q T e m x = blame q T m x := by
  simp [_root_.Seed.Phase.round, hl, Step.early, Step.noted]
theorem blame_stays (h : blame q T m x = some (m', o)) (hn : m'.last ≠ none) : m' = catchUp q m x ∧ o = none := by
  unfold blame at h
  dsimp only at h
  split at h
  · exact ⟨(some_inj h).symm, (Prod.mk.inj (Option.some.inj h)).2.symm⟩
  · obtain rfl := some_inj h; exact absurd rfl hn

/-- A round before a seed leaves: plain, or the dealing, or the statement. -/
theorem round_shape {s} (hl : m.last = some s) (hs : s ≠ .reveal) (h : _root_.Seed.Phase.round q T e m x = some (m', o)) :
    let n := notedAt q m x s; let X := (view q m x).1
    Plain q X n m' ∨ (s = .join ∧ m' = { n with joins := some (joinsIn q n X), last := some .deal }) ∨
      (s = .deal ∧ m' = { n with
        held := fun i => (receive q T e n X i).map (·.1), shares := fun i => (receive q T e n X i).bind (·.2.1)
        last := some .state }) := by
  intro n X
  replace h : stepAt q T e n X x s = some (m', o) := (round_at hl).symm.trans h
  clear_value n X
  unfold stepAt at h
  split at h
  · exact .inl (plain_follow h)
  cases s <;> dsimp only at h
  · unfold deal at h
    split at h
    · exact .inl (plain_void h)
    split at h
    · obtain rfl := some_inj h; exact .inl ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inl rfl⟩
    · exact .inr (.inl ⟨rfl, (some_inj h).symm⟩)
  · exact .inr (.inr ⟨rfl, (some_inj h).symm⟩)
  · unfold spread at h
    split at h
    · obtain rfl := some_inj h; exact .inl ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inr nofun⟩
    · exact .inl (plain_void h)
  · obtain rfl := some_inj h; exact .inl ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inr nofun⟩
  · unfold _root_.Seed.Phase.decide at h
    split at h
    · rename_i y hy
      obtain rfl := some_inj h; exact .inl ⟨⟨rfl, rfl, rfl, .inr hy.symm⟩, rfl, rfl, .inr nofun⟩
    split at h
    · exact .inl (plain_follow h)
    · exact .inl (plain_void h)
  · exact .inl (plain_follow h)
  · exact absurd rfl hs
  · simp only [spreadKeys, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    obtain rfl := some_inj h; exact .inl ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inr nofun⟩
  · unfold gatherKeys at h
    dsimp only at h
    split at h
    · cases h
    · obtain rfl := some_inj h; exact .inl ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inr nofun⟩
  · simp only [«show», Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, h⟩ := h
    obtain rfl := some_inj h; exact .inl ⟨⟨rfl, rfl, rfl, .inl rfl⟩, rfl, rfl, .inr nofun⟩
  · cases h

theorem receive_some {i r} (h : receive q T e n X i = some r) : i ∈ active q n ∧ ∃ a, X .deal i = some (.deal r.1, a) := by
  unfold receive at h
  split at h
  · cases h
  refine ⟨not_not.1 ‹_›, ?_⟩
  split at h
  · rename_i d y z hx
    have : r.1 = d := by split_ifs at h <;> cases h <;> rfl
    exact ⟨_, this ▸ hx⟩
  · cases h

theorem decoded_zero {u} (h : decoded q n X = some u) (s) (hs : q.square s = none) : u s = 0 := by
  obtain ⟨W, -, rfl⟩ := Option.map_eq_some_iff.1 h
  simp [hs]

end Refine.Seed.BatchTop.Proof.Machine
