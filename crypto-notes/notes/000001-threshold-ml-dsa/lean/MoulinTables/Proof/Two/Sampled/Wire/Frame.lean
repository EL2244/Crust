import MoulinTables.Statement.Two.Wire.Sampled
import MoulinCores.Proof.Joined.Budget

/-! # What a call beside Commit and a pass leaves as it is, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Wire.Chained
open Common Common.KeyOnly Function Classical
open Finset hiding image
variable {p : Profile} {C F : Finset p.Party} {Q : ℕ}

abbrev Ends {Q α : Type} {R : Q → Type} (P : α → Prop) (c : Prog Q R α) : Prop := MoulinCores.Joined.Leaves P c

/-- The commits stay, and no party holds a new attempt. -/
def Calm (B B' : Book p) : Prop :=
  B'.committed = B.committed ∧ B'.tries = B.tries ∧ ∀ l a, B'.mark l (.attempt a) ≠ none → B.mark l (.attempt a) ≠ none
theorem Calm.refl (B : Book p) : Calm B B := ⟨rfl, rfl, fun _ _ h => h⟩
theorem Calm.marks {B B' : Book p} {j : p.Party} {f : Item → Option Mark} (e₁ : B'.committed = B.committed) (e₂ : B'.tries = B.tries)
    (e₃ : B'.mark = update B.mark j f) (h : ∀ a, f (.attempt a) ≠ none → B.mark j (.attempt a) ≠ none) : Calm B B' :=
  ⟨e₁, e₂, fun l a e => by
    rw [e₃] at e
    by_cases x : l = j
    · subst x; exact h a (by simpa using e)
    · simpa [x] using e⟩
theorem Calm.leave (B : Book p) (j n keep) : Calm B (B.leave j n keep) := .marks rfl rfl rfl fun a e => by
  by_cases x : B.mark j (.attempt a) = some (.listed n)
  · simp [x]
  · simpa [x] using e
theorem Calm.one (B : Book p) {j y} (m) (e : B.mark j y ≠ none) {B' : Book p} (e₁ : B'.committed = B.committed) (e₂ : B'.tries = B.tries)
    (e₃ : B'.mark = update B.mark j (update (B.mark j) y m)) : Calm B B' := .marks e₁ e₂ e₃ fun a h => by
  by_cases x : Item.attempt a = y
  · exact x ▸ e
  · simpa [x] using h

/-- Neither a commit nor a pass. -/
def Quiet : Call p → Prop | .commit .. | .hold .. => False | _ => True
theorem leaves_act (k : Public) (B : Book p) {x : Call p} (hx : Quiet x) : Ends (fun o => Calm B o.2) (B.act C F Q k x) := by
  have same := Calm.refl B
  cases x with
  | commit | hold => exact hx.elim
  | key => exact same
  | attempt | coin => simp only [Book.act]; split_ifs; exacts [same, .map (.all _ fun _ => same)]
  | plus => exact .map (.all _ fun _ => same)
  | take j a w =>
    show Calm B (if _ then _ else _)
    split_ifs with g
    · exact .one B _ (by simp [g.1]) rfl rfl rfl
    · exact same
  | list j l =>
    have c (g : ∀ x ∈ l.positions, x.kit = x.attempt ∧ B.mark j (.attempt x.attempt) = some .free ∧ B.took j x.attempt = x.commit) (a)
        {d : Decidable (∃ b ∈ l.positions.map (·.attempt), Item.attempt a = .attempt b)} (e : (if Item.attempt a = .coin l.coin then some Mark.spent else
          if ∃ b ∈ l.positions.map (·.attempt), Item.attempt a = .attempt b then some (.listed l.coin) else B.mark j (.attempt a)) ≠ none) :
        B.mark j (.attempt a) ≠ none := by
      by_cases x : ∃ b ∈ l.positions.map (·.attempt), Item.attempt a = .attempt b
      · obtain ⟨b, hb, x⟩ := x
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        rw [x, (g y hy).2.1]; simp
      · rwa [if_neg nofun, if_neg x] at e
    simp only [Book.act]
    split_ifs with g g'
    · exact .map (.all _ fun _ => .marks rfl rfl rfl fun a => c g.2.2.2.2.2.2.2 a)
    · exact Calm.marks rfl rfl rfl fun a => c g.2.2.2.2.2.2.2 a
    · exact same
  | step j n toss more =>
    simp only [Book.act]
    cases B.lists j n with
    | none => exact same
    | some o =>
      simp only [Option.elim_some]
      refine .ite (fun _ => .after _ fun picks => ?_) same
      by_cases g : none ∈ picks
      · rw [if_pos g]; exact Calm.leave ..
      · rw [if_neg g]
        show Calm B (Option.elim (B.records n) _ _)
        cases B.records n with
        | none => exact same
        | some r => simp only [Option.elim_some]; split_ifs <;> exact same
  | ask n =>
    simp only [Book.act]
    cases B.records n with
    | none => exact same
    | some r =>
      simp only [Option.elim]
      split
      · split_ifs; exacts [same, .map (.all _ fun _ => same)]
      · exact same
  | reclaim j n i =>
    show Calm B _
    split
    · split_ifs; exacts [.leave .., same]
    · exact same
  | close => exact Calm.leave ..
  | spend j y =>
    show Calm B _
    split
    exacts [.leave .., .one B _ (by simp [*]) rfl rfl rfl, same]
  | restart j => exact Calm.marks (j := j) (f := fun y => (B.mark j y).map fun _ => .spent) rfl rfl rfl fun a e => by simpa using e
theorem leaves_step (B : Book p) {x : Call p} (hx : Quiet x) : Ends (fun o => Calm B o.2) (Book.step C F Q x B) := by
  unfold Book.step
  split
  · exact leaves_act _ B hx
  · split
    · split_ifs; exacts [Calm.refl B, .map (.all _ fun _ => Calm.refl B)]
    · exact Calm.refl B

/-- The book after a pass. -/
def held (C : Finset p.Party) (B : Book p) (j : p.Party) (y : Item) : Book p :=
  if B.key ≠ none ∧ j ∈ p.preparers \ C ∧ y ∈ B.made ∧ B.mark j y = none then
    B.setMarks j (update (B.mark j) y (some (match y with | .attempt _ => .waits | _ => .free))) else B
theorem step_hold (B : Book p) (j y) : Book.step C F Q (.hold j y) B = pure ((), held C B j y) := by
  unfold Book.step held
  split
  · next k e => cases y <;> simp only [Book.act, e, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  · next e => simp [e, Call.refuse]
theorem held_marks (B : Book p) (j y) : (held C B j y).committed = B.committed ∧ (held C B j y).tries = B.tries ∧
    ∀ l z, (held C B j y).mark l z ≠ none → B.mark l z ≠ none ∨ z = y ∧ (held C B j y).mark j y ≠ none := by
  unfold held
  split_ifs
  · refine ⟨rfl, rfl, fun l z e => ?_⟩
    by_cases a : l = j ∧ z = y
    · exact .inr ⟨a.2, by simp [Book.setMarks]⟩
    · refine .inl ?_
      by_cases b : l = j
      · subst b; simpa [Book.setMarks, show z ≠ y from fun c => a ⟨rfl, c⟩] using e
      · simpa [Book.setMarks, b] using e
  · exact ⟨rfl, rfl, fun _ _ e => .inl e⟩
/-- The tests of a commit. -/
def Commits (C : Finset p.Party) (Q : ℕ) (B : Book p) (a : Name) (s : Split p) : Prop :=
  B.key ≠ none ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ s.Sums C a
theorem step_commit (B : Book p) (a s) : Book.step C F Q (.commit a s) B = if Commits C Q B a s then
    (fun e => (some e, { B with committed := insert a B.committed, tries := B.tries + 1 })) <$> vault (.commit a C s) else pure (none, B) := by
  unfold Book.step Commits
  split
  · next k e => simp only [Book.act, e, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  · next e => simp [e, Call.refuse]

end MoulinTables.Two.Wire.Chained
