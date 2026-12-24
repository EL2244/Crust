import MoulinTables.Proof.Engine.Digest.Three.Defs

/-! # Digests in three rounds: the lists of the book are small, and so are the calls for shifts -/
noncomputable section
namespace MoulinTables.Run.Hashing
open Common Common.KeyOnly Finset Function Classical Wire
open _root_.MoulinTables.Run.Frame
open MoulinTables.Run.Local (leaves_map leaves_seq leaves_ite leaves_bind)
open Opened (Spend.map Spend.bind Spend.call Spend.ite Spend.zero Spend.last Spend.each Spend.mono)
variable {p : Profile} {C D : Finset p.Party} {N : ℕ}

/-- The sizes of a list at a party. -/
def Fit (o : Open p) : Prop := o.view.list.positions.length ≤ 16 ∧ o.view.steps.length ≤ o.sent + o.chals.length ∧ o.sent ≤ o.chals.length ∧
  o.chals.length ≤ o.view.list.positions.length
def Tidy (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → Fit o
/-- What a reply with a message says of its label. -/
def Sent (B : Book p) : (x : MoulinTables.Call p) → x.Reply → Prop
  | .list _ l, some _ => l.positions.length ≤ 16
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
theorem leaves_mapM {Q ι β : Type} {R : Q → Type} (f : ι → Prog Q R β) (l : List ι) : Leaves (·.length = l.length) (l.mapM f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.mapM_cons]; exact leaves_seq _ fun _ => leaves_bind ih fun _ e => congrArg (· + 1) e
theorem length_some {β : Type} {l : List (Option β)} (h : none ∉ l) : (l.filterMap id).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp_all
theorem tidy_step {x : MoulinTables.Call p} (hx : Frame.Late x ∨ (∃ j n i, x = .reclaim j n i) ∨ ∃ j y, x = .hold j y) {B : Book p} (h : Tidy B) :
    Leaves (fun o => Tidy o.2 ∧ Sent o.2 x o.1) (Book.step C D N x B) := by
  unfold Book.step
  split
  swap
  · rcases hx with hx | ⟨j, n, i, rfl⟩ | ⟨j, y, rfl⟩
    · cases x <;> first | exact hx.elim | exact ⟨h, trivial⟩
    all_goals exact ⟨h, trivial⟩
  rcases hx with hx | ⟨j, n, i, rfl⟩ | ⟨j, y, rfl⟩
  rotate_left
  · refine ⟨?_, trivial⟩
    dsimp only
    split
    · split_ifs; exacts [h.leave _ _ _, h]
    · exact h
  · refine ⟨?_, trivial⟩
    dsimp only
    split_ifs
    exacts [h, h]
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
      have a : l.positions.length ≤ 16 := g.2.2.2.2.1
      have f : ∀ o, some ({ view := { list := l } } : Open p) = some o → Fit o := by rintro _ ⟨⟩; exact ⟨a, le_rfl, le_rfl, Nat.zero_le _⟩
    · exact leaves_map _ fun _ => ⟨h.put rfl f, a⟩
    · exact ⟨h.put rfl f, a⟩
  case step j n toss reply more =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · exact ⟨h, trivial⟩
    simp only [Option.elim_some]
    by_cases g : reply.length = o.chals.length - o.sent ∧ o.chals.length + more ≤ o.view.list.positions.length ∧ 0 < reply.length + more
    swap
    · rw [if_neg g]; exact ⟨h, trivial⟩
    rw [if_pos g]
    refine leaves_bind (leaves_mapM _ _) fun picks len => ?_
    by_cases u : none ∈ picks
    · rw [if_pos u]; exact ⟨h.leave _ _ _, trivial⟩
    rw [if_neg u]
    have q := h j n o e
    generalize hv : Open.mk _ (o.chals ++ picks.filterMap id) o.chals.length = w
    have f : Fit w ∧ w.view.steps ≠ [] := by
      subst hv
      have := length_some u; have := g.1; have := g.2.1; have := g.2.2; have := q.2.1; have := q.2.2.1
      rw [List.length_range'] at len
      refine ⟨⟨q.1, ?_, ?_, ?_⟩, by simp⟩ <;> simp only [List.length_append, List.length_singleton] <;> omega
    have all (B' : Book p) (z : B'.lists = (B.send j n w).lists) : Tidy B' ∧ ∀ o, B'.lists j n = some o → o.view.steps ≠ [] :=
      ⟨h.put z (by rintro _ ⟨⟩; exact f.1), fun o' a => by
        rw [z] at a; simp only [Book.send, update_self, Option.some.injEq] at a; exact a ▸ f.2⟩
    show Leaves _ (Option.elim (B.records n) _ _)
    cases B.records n with
    | none => exact all _ rfl
    | some r => refine leaves_ite (leaves_seq _ fun _ => ?_) ?_ <;> exact all _ rfl
  case close => exact ⟨h.leave _ _ _, trivial⟩
  case spend j y =>
    refine ⟨?_, trivial⟩
    dsimp only
    split
    exacts [h.leave _ _ _, h.leave _ _ _, h, h]
  case restart j =>
    refine ⟨fun l m o g => ?_, trivial⟩
    by_cases a : l = j
    · subst a; simp at g
    · exact h l m o (by simpa [a] using g)
theorem tidy_still {B : Book p} (h : Tidy B) {x} (hx : (∃ j n i, x = .reclaim j n i) ∨ ∃ j y, x = .hold j y) : Tidy (still C D N B x) := by
  have := tidy_step (C := C) (D := D) (N := N) (.inr hx) h
  unfold still
  split
  · next r e => rw [e] at this; exact this.1
  · exact h
theorem tidy_holds (j) (ys : List Item) {B : Book p} (h : Tidy B) : Tidy (ys.foldl (fun B y => still C D N B (.hold j y)) B) := by
  induction ys generalizing B with
  | nil => exact h
  | cons y ys ih => exact ih (tidy_still h (.inr ⟨_, _, rfl⟩))
/-- The labels of messages. -/
def Light : Label p → Prop | .commit _ => True | .list l => l.positions.length ≤ 16 | .step v => Small v
theorem note_light {R : Rings p} (W : Desk R) (named) {B : Book p} {x y} (h : Tidy B) (s : Sent B x y) :
    (W.note named B x y).1.book = B ∧ ∀ j l c, (W.note named B x y).2 = some (j, l, c) → Light l := by
  cases x <;> first | exact ⟨rfl, nofun⟩ | skip
  all_goals cases y; exact ⟨rfl, nofun⟩
  · exact ⟨rfl, fun _ _ _ e => by cases e; exact s⟩
  · refine ⟨rfl, fun _ _ _ e => ?_⟩
    obtain ⟨o, g, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    obtain ⟨a, b, c, d⟩ := h _ _ o g
    exact ⟨s o g, a, by omega⟩

theorem spent_mapM {Q ι β : Type} {R : Q → Type} {w : Q → ℕ} {f : ι → Prog Q R β} {a : ℕ} (h : ∀ i, (f i).Spent w a) (l : List ι) :
    (l.mapM f).Spent w (l.length * a) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact Spend.bind (h i) (fun _ => Spend.last ih fun _ => trivial) (by rw [List.length_cons]; ring_nf; rfl)
variable {u : Toss → Listing p → ℕ → ℕ} {a : ℕ}
/-- The weight of a call for a shift. -/
def shiftCost (u : Toss → Listing p → ℕ → ℕ) : Bytes ⊕ MoulinTables.Ask p → ℕ | .inr (.plus κ l i) => u κ l i | _ => 0
theorem spent_pick (k : Public) {l : Listing p} (toss i) (h : u toss l i ≤ a) : (pick k l toss i).Spent (shiftCost u) a := by
  have z (x : Bytes) : (MoulinTables.hash (p := p) x).Spent (shiftCost u) 0 := Spend.call le_rfl
  unfold pick
  split
  · trivial
  · refine Spend.last (Spend.call h) fun y => Spend.zero (Spend.zero (z _) fun _ => Spend.zero (z _) fun _ => trivial) fun mu => Spend.map ?_
    exact Spend.each (a := 0) fun j => Spend.map (Spend.zero (z _) fun _ => Spend.zero (z _) fun _ => trivial)
theorem spent_step (hu : ∀ κ l i, l.positions.length ≤ 16 → u κ l i ≤ a) {x : MoulinTables.Call p} (hx : Frame.Late x) (no : ∀ κ l i, x ≠ .plus κ l i)
    {B : Book p} (h : Tidy B) : (Book.step C D N x B).Spent (shiftCost u) (16 * a) := by
  unfold Book.step
  split
  swap
  · cases x <;> first | exact hx.elim | trivial
  cases x <;> try exact hx.elim
  case plus => exact absurd rfl (no _ _ _)
  case list j l =>
    simp only [Book.act]
    exact Spend.ite (Spend.ite (Spend.map (Spend.call (Nat.zero_le _))) trivial) trivial
  case step j n toss reply more =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · trivial
    simp only [Option.elim_some]
    by_cases g : reply.length = o.chals.length - o.sent ∧ o.chals.length + more ≤ o.view.list.positions.length ∧ 0 < reply.length + more
    · rw [if_pos g]
      have q := (h j n o e).1
      refine Spend.last (Spend.mono (spent_mapM (fun i => spent_pick _ _ i (hu _ _ _ q)) _) ?_) fun _ => Spend.ite trivial ?_
      · have := g.2.1
        rw [List.length_range']; exact Nat.mul_le_mul_right _ (by omega)
      · show Prog.Spent _ (Option.elim (B.records n) _ _) _
        cases B.records n with
        | none => trivial
        | some r =>
          have z (x : Position × MoulinCores.Chal) : (vault (p := p) (.mask x.1.attempt x.1.kit x.2)).Spent (shiftCost u) 0 := Spend.call le_rfl
          exact Spend.ite (Spend.zero (Spend.mono (spent_mapM z _) (Nat.mul_zero _).le) fun _ => trivial) trivial
    · rw [if_neg g]; trivial
  all_goals trivial

end MoulinTables.Run.Hashing
