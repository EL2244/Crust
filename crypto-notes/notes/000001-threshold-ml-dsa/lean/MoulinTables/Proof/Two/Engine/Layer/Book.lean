import MoulinTables.Proof.Two.Engine.Layer.Scheme
import MoulinTables.Proof.Engine.Layer.Tools
import MoulinTables.Proof.Two.Sampled.Wire.Frame

/-! # Who holds an item or a list -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame
open MoulinTables.Run.Local (leaves_map leaves_seq leaves_ite)
variable {p : Profile} {C D : Finset p.Party} {N : ℕ} {R : Rings p}

/-- The party holds an item or a list. -/
def Busy (B : Book p) (j : p.Party) : Prop := (∃ y, B.mark j y ≠ none) ∨ ∃ n, B.lists j n ≠ none
/-- No party is busy that was not, and none holds a new attempt. -/
def Fades (B B' : Book p) : Prop := (∀ j, Busy B' j → Busy B j) ∧ ∀ j a, B'.mark j (.attempt a) ≠ none → B.mark j (.attempt a) ≠ none
theorem busy_at {B B' : Book p} {j : p.Party} (e : ∀ l, l ≠ j → B'.mark l = B.mark l ∧ B'.lists l = B.lists l) (h : Busy B' j → Busy B j) (l) :
    Busy B' l → Busy B l := by
  by_cases d : l = j
  · exact d ▸ h
  · simp only [Busy, (e l d).1, (e l d).2, imp_self]
theorem busy_leave (B : Book p) (j n keep) (l) : Busy (B.leave j n keep) l → Busy B l := by
  refine busy_at (j := j) (fun l d => by simp [Book.leave, Book.setMarks, d]) ?_ l
  rintro (⟨y, h⟩ | ⟨m, h⟩)
  · refine .inl ⟨y, fun e => h ?_⟩
    simp [Book.leave, Book.setMarks, e]
  · refine .inr ⟨m, fun e => h ?_⟩
    by_cases d : m = n <;> simp [Book.leave, d, e]
/-- A reply with which the party sends. -/
def Sends (B : Book p) : (x : Two.Call p) → x.Reply → Prop | .list j _, some _ => Busy B j | _, _ => True
theorem busy_step {x : Two.Call p} (hx : Frame.Late x ∨ ∃ j n i, x = .reclaim j n i) (B : Book p) :
    Leaves (fun o => (∀ j, Busy o.2 j → Busy B j) ∧ Sends B x o.1) (Book.step C D N x B) := by
  have same : ∀ j, Busy B j → Busy B j := fun _ h => h
  unfold Book.step
  split
  swap
  · rcases hx with hx | ⟨j, n, i, rfl⟩
    · cases x <;> first | exact hx.elim | exact ⟨same, trivial⟩
    · exact ⟨same, trivial⟩
  rcases hx with hx | ⟨j, n, i, rfl⟩
  swap
  · refine ⟨?_, trivial⟩
    dsimp only
    split
    · split_ifs; exacts [busy_leave _ _ _ _, same]
    · exact same
  cases x <;> try exact hx.elim
  case plus => exact leaves_map _ fun _ => ⟨same, trivial⟩
  case take j a w =>
    refine ⟨?_, trivial⟩
    dsimp only
    split_ifs with g
    · exact busy_at (j := j) (fun l d => by simp [Book.setMarks, d]) fun _ => .inl ⟨_, by rw [g.1]; simp⟩
    · exact same
  case list j l =>
    simp only [Book.act]
    split_ifs with g g'
    · have b : Busy B j := .inl ⟨_, by rw [g.2.2.2.2.2.2.1]; simp⟩
      exact leaves_map _ fun _ => ⟨busy_at (j := j) (fun l d => by simp [Book.setMarks, Book.send, Book.note, d]) fun _ => b, b⟩
    · have b : Busy B j := .inl ⟨_, by rw [g.2.2.2.2.2.2.1]; simp⟩
      exact ⟨busy_at (j := j) (fun l d => by simp [Book.setMarks, Book.send, d]) fun _ => b, b⟩
    · exact ⟨same, trivial⟩
  case step j n toss more =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · exact ⟨same, trivial⟩
    have b : Busy B j := .inr ⟨n, by simp [e]⟩
    refine leaves_ite (leaves_seq _ fun picks => leaves_ite ⟨busy_leave _ _ _ _, trivial⟩ ⟨?_, trivial⟩) ⟨same, trivial⟩
    refine busy_at (j := j) (fun l d => ?_) fun _ => b
    dsimp only
    generalize (B.send j n _).records n = r
    rcases r with _ | r
    · simp [Book.send, d]
    · dsimp only [Option.elim]; split_ifs <;> simp [Book.send, Book.note, d]
  case close => exact ⟨busy_leave _ _ _ _, trivial⟩
  case spend j y =>
    refine ⟨?_, trivial⟩
    dsimp only
    split
    · exact busy_leave _ _ _ _
    · next m _ e => exact busy_at (j := j) (fun l d => by simp [Book.setMarks, d]) fun _ => .inl ⟨y, by simp [e]⟩
    · exact same
  case restart j =>
    refine ⟨busy_at (j := j) (fun l d => by simp [Book.setMarks, d]) ?_, trivial⟩
    rintro (⟨y, h⟩ | ⟨m, h⟩)
    · exact .inl ⟨y, by simpa [Book.setMarks] using h⟩
    · simp at h
theorem ends_leaves {Q α : Type} {A : Q → Type} {P : α → Prop} {x : Prog Q A α} (h : Chained.Ends P x) : Leaves P x := by
  induction x with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_and {Q α : Type} {A : Q → Type} {P P' : α → Prop} {x : Prog Q A α} (h : Leaves P x) (h' : Leaves P' x) :
    Leaves (fun a => P a ∧ P' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_mono {Q α : Type} {A : Q → Type} {P P' : α → Prop} {x : Prog Q A α} (h : Leaves P x) (i : ∀ a, P a → P' a) : Leaves P' x := by
  induction x with
  | ret a => exact i _ h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem fades_step {x : Two.Call p} (hx : Frame.Late x ∨ ∃ j n i, x = .reclaim j n i) (B : Book p) :
    Leaves (fun o => Fades B o.2 ∧ Sends B x o.1) (Book.step C D N x B) := by
  have q : Chained.Quiet x := by
    rcases hx with hx | ⟨j, n, i, rfl⟩
    · cases x <;> first | trivial | exact hx.elim
    · trivial
  exact leaves_mono (leaves_and (busy_step hx B) (ends_leaves (Chained.leaves_step (C := C) (F := D) (Q := N) B q))) fun o h => ⟨⟨h.1.1, h.2.2.2⟩, h.1.2⟩
theorem fades_still (B : Book p) (j n i) : Fades B (still C D N B (.reclaim j n i)) := by
  have := fades_step (C := C) (D := D) (N := N) (.inr ⟨j, n, i, rfl⟩) B
  unfold still
  split
  · next r e => rw [e] at this; exact this.1
  · exact ⟨fun _ h => h, fun _ _ h => h⟩
/-- The message that a call after Commit sends. -/
def sends (B : Book p) : (x : Two.Call p) → x.Reply → Option (p.Party × Label p)
  | .list j l, some _ => some (j, .list l)
  | .step j n .., some _ => (B.lists j n).map fun o => (j, .step o.view)
  | _, _ => none
theorem note_eq {x : Two.Call p} (lt : Frame.Late x) (W : Desk R) (B : Book p) (M) (y : x.Reply) :
    W.note M B x y = ({ W with book := B }, sends B x y) := by
  cases x <;> first | exact lt.elim | rfl | (cases y <;> rfl)
theorem sends_busy {B B' : Book p} {x y j l} (f : Fades B B') (s : Sends B x y) (e : sends B' x y = some (j, l)) :
    Busy B j ∧ Layers.sender x = some j ∧ ∀ a, l ≠ .commit a := by
  unfold sends at e
  split at e
  · cases e; exact ⟨s, rfl, nofun⟩
  · obtain ⟨o, h, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact ⟨f.1 _ (.inr ⟨_, fun c => nomatch h.symm.trans c⟩), rfl, nofun⟩
  · cases e
/-- A pass changes the marks of its party alone, if this is an honest preparer, and at these items alone. -/
theorem holds (j : p.Party) (l : List Item) (B : Book p) : let B' := l.foldl (fun B y => still C D N B (.hold j y)) B
    B'.lists = B.lists ∧ ∀ k z, B'.mark k z ≠ none → B.mark k z ≠ none ∨ k = j ∧ j ∈ p.preparers \ C ∧ z ∈ l := by
  induction l generalizing B with
  | nil => exact ⟨rfl, fun _ _ => .inl⟩
  | cons y l ih =>
    have e : still C D N B (.hold j y) = Chained.held C B j y := by rw [still, Chained.step_hold]; rfl
    have one : (Chained.held C B j y).lists = B.lists ∧ ∀ k z, (Chained.held C B j y).mark k z ≠ none →
        B.mark k z ≠ none ∨ k = j ∧ j ∈ p.preparers \ C ∧ z = y := by
      unfold Chained.held
      split_ifs with g
      · refine ⟨rfl, fun k z h => ?_⟩
        by_cases a : k = j ∧ z = y
        · exact .inr ⟨a.1, g.2.1, a.2⟩
        · refine .inl ?_
          by_cases b : k = j
          · subst b; simpa [Book.setMarks, show z ≠ y from fun c => a ⟨rfl, c⟩] using h
          · simpa [Book.setMarks, b] using h
      · exact ⟨rfl, fun _ _ => .inl⟩
    simp only [List.foldl_cons, e]
    refine ⟨(ih _).1.trans one.1, fun k z h => ?_⟩
    rcases (ih _).2 k z h with h | h
    · exact (one.2 k z h).imp_right fun h => ⟨h.1, h.2.1, by rw [h.2.2]; exact List.mem_cons_self⟩
    · exact .inr ⟨h.1, h.2.1, List.mem_cons_of_mem _ h.2.2⟩

end MoulinTables.Two.Run.Keying
