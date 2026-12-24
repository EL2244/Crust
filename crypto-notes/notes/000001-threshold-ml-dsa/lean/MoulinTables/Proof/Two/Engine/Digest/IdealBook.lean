import MoulinTables.Proof.Two.Engine.Digest.Defs
import MoulinTables.Proof.Two.Engine.Late.Book

/-! # The lists that the translator has noted -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Finset Function Classical
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame
open MoulinTables.Run.Local (leaves_map leaves_seq leaves_ite)
variable {p : Profile} {C D : Finset p.Party} {N : ℕ}

abbrev Lists (p : Profile) := p.Party → ℕ → Option (Listing p)
/-- Each open list was noted. -/
def Tracks (B : Book p) (u : Lists p) : Prop := ∀ j n o, B.lists j n = some o → u j n = some o.view.list
def noted (u : Lists p) : (x : Two.Call p) → x.Reply → Lists p
  | .list j l, r => if r.isSome then update u j (update (u j) l.coin (some l)) else u
  | _, _ => u
variable {B : Book p} {u : Lists p}
theorem Tracks.put (h : Tracks B u) {B' : Book p} {j n} {o : Option (Open p)} (e : B'.lists = update B.lists j (update (B.lists j) n o)) {u' : Lists p}
    (here : ∀ y, o = some y → u' j n = some y.view.list) (there : ∀ i m, ¬ (i = j ∧ m = n) → u' i m = u i m) : Tracks B' u' := by
  intro i m y hy
  rw [e] at hy
  by_cases a : i = j ∧ m = n
  · obtain ⟨rfl, rfl⟩ := a
    rw [update_self, update_self] at hy; exact here y hy
  · rw [there i m a]
    refine h i m y ?_
    by_cases b : i = j
    · subst b; rwa [update_self, update_of_ne fun c => a ⟨rfl, c⟩] at hy
    · rwa [update_of_ne b] at hy
theorem Tracks.leave (h : Tracks B u) (j n keep) : Tracks (B.leave j n keep) u := h.put (o := none) rfl nofun fun _ _ _ => rfl
theorem tracks_step {x : Two.Call p} (hx : Late.After x) (h : Tracks B u) :
    Leaves (fun o => o.2.key = B.key ∧ Tracks o.2 (noted u x o.1)) (Book.step C D N x B) := by
  unfold Book.step
  split
  swap
  · rcases hx with hx | ⟨j, n, i, rfl⟩
    · cases x <;> first | exact hx.elim | exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
  rcases hx with hx | ⟨j, n, i, rfl⟩
  swap
  · show _ ∧ _
    dsimp only
    split
    · split_ifs; exacts [⟨rfl, h.leave _ _ _⟩, ⟨rfl, h⟩]
    · exact ⟨rfl, h⟩
  cases x <;> try exact hx.elim
  case plus => exact leaves_map _ fun _ => ⟨rfl, h⟩
  case take j a w =>
    show _ ∧ _
    dsimp only
    split_ifs <;> exact ⟨rfl, h⟩
  case list j l =>
    have t {B' : Book p} (e : B'.lists = update B.lists j (update (B.lists j) l.coin (some { view := { list := l } }))) :
        Tracks B' (update u j (update (u j) l.coin (some l))) := h.put e (fun y c => by cases c; simp) fun i m a => by
      by_cases b : i = j
      · subst b; rw [update_self, update_of_ne fun c => a ⟨rfl, c⟩]
      · rw [update_of_ne b]
    simp only [Book.act]
    split_ifs
    · exact leaves_map _ fun _ => ⟨rfl, t rfl⟩
    · exact ⟨rfl, t rfl⟩
    · exact ⟨rfl, h⟩
  case step j n toss more =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · exact ⟨rfl, h⟩
    refine leaves_ite (leaves_seq _ fun picks => leaves_ite ⟨rfl, h.leave _ _ _⟩ ?_) ⟨rfl, h⟩
    have t {B' : Book p} {y : Open p} (e' : B'.lists = update B.lists j (update (B.lists j) n (some y))) (c : y.view.list = o.view.list) : Tracks B' u :=
      h.put e' (fun z d => by cases d; rw [c]; exact h j n o e) fun _ _ _ => rfl
    show _ ∧ _
    dsimp only
    generalize (B.send j n _).records n = r
    rcases r with _ | r
    · exact ⟨rfl, t rfl rfl⟩
    · dsimp only [Option.elim]; split_ifs <;> exact ⟨rfl, t rfl rfl⟩
  case close => exact ⟨rfl, h.leave _ _ _⟩
  case spend j y =>
    show _ ∧ _
    dsimp only
    split
    exacts [⟨rfl, h.leave _ _ _⟩, ⟨rfl, h⟩, ⟨rfl, h⟩]
  case restart j =>
    refine ⟨rfl, fun i m y hy => ?_⟩
    by_cases b : i = j
    · subst b; simp at hy
    · exact h i m y (by simpa [b] using hy)
theorem tracks_still (h : Tracks B u) (j n i) : (still C D N B (.reclaim j n i)).key = B.key ∧ Tracks (still C D N B (.reclaim j n i)) u := by
  have := tracks_step (C := C) (D := D) (N := N) (.inr ⟨j, n, i, rfl⟩) h
  unfold still
  split
  · next r e => rw [e] at this; exact this
  · exact ⟨rfl, h⟩
theorem holds_key (j : p.Party) (l : List Item) (B : Book p) : (l.foldl (fun B y => still C D N B (.hold j y)) B).key = B.key := by
  induction l generalizing B with
  | nil => rfl
  | cons y l ih =>
    have e : still C D N B (.hold j y) = Chained.held C B j y := by rw [still, Chained.step_hold]; rfl
    rw [List.foldl_cons, ih, e]
    unfold Chained.held
    split_ifs <;> rfl

end MoulinTables.Two.Run.Hashing
