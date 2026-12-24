import MoulinTables.Proof.Two.Engine.Digest.Defs

/-! # The lists of the book are small, and so are the calls for shifts -/
noncomputable section
namespace MoulinTables.Two.Run.Hashing
open Common Common.KeyOnly Finset Function Classical
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame
open MoulinTables.Run.Local (leaves_map leaves_seq leaves_ite)
open Opened (Spend.map Spend.bind Spend.call Spend.ite Spend.zero Spend.last Spend.each Spend.mono)
variable {p : Profile} {C D : Finset p.Party} {N : ℕ}

/-- The sizes of a list at a party. -/
def Fit (o : Open p) : Prop := Paired o.view.list ∧ o.sent = o.view.steps.sum ∧ o.view.steps.length ≤ o.sent ∧ o.sent ≤ o.view.list.positions.length
def Tidy (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → Fit o
/-- What a reply with a message says of its label. -/
def Sent (B : Book p) : (x : Two.Call p) → x.Reply → Prop
  | .list _ l, some _ => Paired l
  | .step j n .., some _ => ∀ o, B.lists j n = some o → o.view.steps ≠ []
  | _, _ => True
theorem Tidy.put {B B' : Book p} (h : Tidy B) {j n} {u : Option (Open p)} (e : B'.lists = update B.lists j (update (B.lists j) n u))
    (f : ∀ o, u = some o → Fit o) : Tidy B' := fun l m o g => by
  rw [e] at g
  by_cases a : l = j
  · subst a
    rw [update_self] at g
    by_cases b : m = n
    · subst b; rw [update_self] at g; exact f o g
    · rw [update_of_ne b] at g; exact h _ _ _ g
  · rw [update_of_ne a] at g; exact h _ _ _ g
theorem Tidy.leave {B : Book p} (h : Tidy B) (j n keep) : Tidy (B.leave j n keep) := h.put rfl nofun
theorem tidy_step {x : Two.Call p} (hx : Frame.Late x ∨ ∃ j n i, x = .reclaim j n i) {B : Book p} (h : Tidy B) :
    Leaves (fun o => Tidy o.2 ∧ Sent o.2 x o.1) (Book.step C D N x B) := by
  unfold Book.step
  split
  swap
  · rcases hx with hx | ⟨j, n, i, rfl⟩
    · cases x <;> first | exact hx.elim | exact ⟨h, trivial⟩
    · exact ⟨h, trivial⟩
  rcases hx with hx | ⟨j, n, i, rfl⟩
  swap
  · refine ⟨?_, trivial⟩
    dsimp only
    split
    · split_ifs; exacts [h.leave _ _ _, h]
    · exact h
  cases x <;> try exact hx.elim
  case plus => exact leaves_map _ fun _ => ⟨h, trivial⟩
  case take j a w =>
    refine ⟨?_, trivial⟩
    dsimp only
    split_ifs
    exacts [h, h]
  case list j l =>
    simp only [Book.act]
    split_ifs with g g'
    all_goals first | exact ⟨h, trivial⟩ | skip
    all_goals
      have a : Paired l := ⟨by simpa using g.2.2.2.2.1, fun x hx => (g.2.2.2.2.2.2.2 x hx).1⟩
      have f : ∀ o, some ({ view := { list := l } } : Open p) = some o → Fit o := by rintro _ ⟨⟩; exact ⟨a, rfl, le_rfl, Nat.zero_le _⟩
    · exact leaves_map _ fun _ => ⟨h.put rfl f, a⟩
    · exact ⟨h.put rfl f, a⟩
  case step j n toss more =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · exact ⟨h, trivial⟩
    dsimp only [Option.elim]
    by_cases g : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more
    swap
    · rw [if_neg g]; exact ⟨h, trivial⟩
    rw [if_pos g]
    refine leaves_seq _ fun picks => leaves_ite ⟨h.leave _ _ _, trivial⟩ ?_
    have q := h j n o e
    generalize hv : Open.mk _ (o.sent + more) = w
    have f : Fit w ∧ w.view.steps ≠ [] := by
      subst hv
      refine ⟨⟨q.1, ?_, ?_, g.1⟩, by simp⟩
      · simp [q.2.1]
      · have := q.2.2.1; have := g.2; simp only [List.length_append, List.length_singleton]; omega
    have all (B' : Book p) (z : B'.lists = (B.send j n w).lists) : Tidy B' ∧ ∀ o, B'.lists j n = some o → o.view.steps ≠ [] :=
      ⟨h.put z (by rintro _ ⟨⟩; exact f.1), fun o' a => by
        rw [z] at a; simp only [Book.send, update_self, Option.some.injEq] at a; exact a ▸ f.2⟩
    refine all _ ?_
    dsimp only
    generalize (B.send j n w).records n = r
    rcases r with _ | r
    · rfl
    · dsimp only; split_ifs <;> rfl
  case close => exact ⟨h.leave _ _ _, trivial⟩
  case spend j y =>
    refine ⟨?_, trivial⟩
    dsimp only
    split
    exacts [h.leave _ _ _, h, h]
  case restart j =>
    refine ⟨fun l m o g => ?_, trivial⟩
    by_cases a : l = j
    · subst a; simp at g
    · exact h l m o (by simpa [a] using g)
theorem tidy_still {B : Book p} (h : Tidy B) (j n i) : Tidy (still C D N B (.reclaim j n i)) := by
  have := tidy_step (C := C) (D := D) (N := N) (.inr ⟨j, n, i, rfl⟩) h
  unfold still
  split
  · next r e => rw [e] at this; exact this.1
  · exact h
/-- The labels of messages after Commit. -/
def Light : Label p → Prop | .commit _ => True | .list l => Paired l | .step v => Small v ∧ v.steps.sum ≤ 16
theorem sends_light {B : Book p} {x y j l} (h : Tidy B) (s : Sent B x y) (e : Keying.sends B x y = some (j, l)) : Light l := by
  unfold Keying.sends at e
  split at e
  · cases e; exact s
  · obtain ⟨o, g, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨a, b, c, d⟩ := h _ _ o g
    have := a.1
    exact ⟨⟨s o g, a, by omega⟩, by omega⟩
  · cases e

/-- The weight of a call for a shift, where a call outside the class costs `K`. -/
def shiftCost (K : ℕ) : Bytes ⊕ Two.Ask p → ℕ | .inr (.plus _ l _) => if Paired l then 17 else K | _ => 0
variable {K : ℕ}
theorem spent_mapM {Q ι β : Type} {R : Q → Type} {w : Q → ℕ} {f : ι → Prog Q R β} {a : ℕ} (h : ∀ i, (f i).Spent w a) (l : List ι) :
    (l.mapM f).Spent w (l.length * a) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Spend.bind (h i) (fun _ => Spend.last ih fun _ => trivial) (by rw [List.length_cons]; ring_nf; rfl)
theorem spent_pick (k : Public) {l : Listing p} (h : Paired l) (toss i) : (pick k l toss i).Spent (shiftCost K) 17 := by
  have z (x : Bytes) : (Two.hash (p := p) x).Spent (shiftCost K) 0 := Spend.call le_rfl
  unfold pick
  split
  · trivial
  · refine Spend.last (Spend.call (if_pos h).le) fun y => Spend.zero (Spend.zero (z _) fun _ => Spend.zero (z _) fun _ => trivial) fun mu => Spend.map ?_
    exact Spend.each (a := 0) fun j => Spend.map (Spend.zero (z _) fun _ => Spend.zero (z _) fun _ => trivial)
theorem spent_step {x : Two.Call p} (hx : Frame.Late x) (no : ∀ κ l i, x ≠ .plus κ l i) {B : Book p} (h : Tidy B) :
    (Book.step C D N x B).Spent (shiftCost K) 272 := by
  unfold Book.step
  split
  swap
  · cases x <;> first | exact hx.elim | trivial
  cases x <;> try exact hx.elim
  case plus => exact absurd rfl (no _ _ _)
  case list j l =>
    simp only [Book.act]
    exact Spend.ite (Spend.ite (Spend.map (Spend.call (Nat.zero_le _))) trivial) trivial
  case step j n toss more =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · trivial
    dsimp only [Option.elim]
    by_cases g : o.sent + more ≤ o.view.list.positions.length ∧ 0 < more
    · rw [if_pos g]
      have q := (h j n o e).1
      refine Spend.last (Spend.mono (spent_mapM (fun i => spent_pick _ q _ i) _) ?_) fun _ => Spend.ite trivial trivial
      have := q.1; have := g.1
      rw [List.length_range']; omega
    · rw [if_neg g]; trivial
  all_goals trivial
theorem spent_picks {R : Rings p} (W : Desk R) {l : Label p} (h : Light l) : (W.picks l).Spent (shiftCost K) 272 := by
  cases l
  case step v =>
    rw [Desk.picks]
    cases W.book.key
    · trivial
    · refine Spend.mono (spent_mapM (fun i => Spend.map (spent_pick _ h.1.2.1 _ i)) _) ?_
      have := h.2
      rw [List.length_range]; omega
  all_goals trivial

end MoulinTables.Two.Run.Hashing
