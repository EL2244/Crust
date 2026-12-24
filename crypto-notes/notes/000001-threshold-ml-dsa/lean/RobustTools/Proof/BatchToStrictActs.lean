import RobustTools.Proof.BatchToStrictTools
/-! The order of acts as a caller of the steps of tallies and of locks, with shadows of what is public. -/
noncomputable section
namespace RobustTools.Proof.Batch.Strict
open Finset Function Classical Common
open SeedEngine (Setting)
open SeedEngine.Setting Extra
open Committing (State)
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {G : Setting} [G.Chosen] {E : Extra G} {τ : Type}

variable (E) in
abbrev Acts := (Plus G ⊕ Unit) ⊕ E.commits.Act E.commits.Goal ⊕ E.locks.Act
variable (E) in
abbrev ActsAns : Acts E → Type :=
  Two (Two Plus.Ans fun _ => G.Real) (Two (Committing.Act.Ans (E.commits.Key → Option E.commits.Entry)) Locking.Act.Ans)
abbrev Code (E : Extra G) := Prog (Acts E) (ActsAns E)
def tally (x : E.commits.Act E.commits.Goal) : Code E (x.Ans (E.commits.Key → Option E.commits.Entry)) :=
  call (R := ActsAns E) (.inr (.inl x))
def latch (x : E.locks.Act) : Code E x.Ans := call (R := ActsAns E) (.inr (.inr x))
def down : (c : Ask₁ E) → Code E (Ans₁ E c)
  | .inl c => call (R := ActsAns E) (.inl c)
  | .inr (.inl z) => tally (.hash z)
  | .inr (.inr z) => latch (.hash z)

variable (E τ) in
/-- The runs, the frames of the seats, the notes, and the state of the core. -/
structure Shade where
  (runs : G.H → ℕ → Option (Course G)) (frames : E.commits.Key → G.H → Option E.commits.Frame) (notes : E.locks.Name → G.H → Option G.Dg) (x : τ)
def Shade.put (s : Shade E τ) (i : G.H) (n : ℕ) (u : Course G) : Shade E τ := { s with runs := Setting.put s.runs i n (some u) }
/-- Seats that hold their frames alone. -/
def ghost (f : E.commits.Key → G.H → Option E.commits.Frame) : E.commits.State :=
  ⟨fun κ j => (f κ j).map fun a => ⟨a, 0, Classical.arbitrary _, none, False, False, False⟩, fun _ => False, fun _ => False⟩

variable (X : G.Profile) (k : GoalCore E (Ask₁ E) (Ans₁ E) τ)
def commitsC (s : Shade E τ) (i : G.H) (n : ℕ) (check : Bool) (u : Course G) : Code E (Option G.Dg × Shade E τ) :=
  let κ := tag check u.view
  let a := frame (E := E) X check u.req.prog u.view
  if (ghost s.frames).Open κ i a then do
    let y ← (k.goal s.runs ((ghost s.frames).Others κ a.P i) ((ghost s.frames).Split κ a) i n check u s.x).via down
    let h ← tally (.commit κ i a y.1)
    pure (h, { s.put i n u with frames := update s.frames κ (update (s.frames κ) i (some a)), x := y.2 })
  else pure (none, s.put i n { u with phase := .over })
def acts : (c : E.Call) → Shade E τ → Code E (Call.Ans E c × Shade E τ)
  | .inl (.inl z), s => (·, s) <$> (up₁ (.hash z)).via down
  | .inl (.inr z), s => (·, s) <$> (hash₁ z).via down
  | .inr ask, s =>
    let no : Code E (E.Answer × Shade E τ) := pure (.refused, s)
    let run (i : G.H) (n : ℕ) (f : Course G → Code E (E.Answer × Shade E τ)) := (s.runs i n).elim no f
    match ask with
    | .fix known marks => (fun x => (.done, { s with x := x })) <$> (k.fix known marks s.x).via down
    | .draw i => (fun y => (.salt y.1, { s with x := y.2 })) <$> (k.draw i s.x).via down
    | .start i name priv => do
      match ← (k.start i name priv s.x).via down with
      | (some (n, y, rid), x) =>
        (fun r => (.started rid r.1, r.2)) <$> commitsC X k { s with x := x } i n false ⟨y, ⟨rid, []⟩, .joining, 0, fun _ => rid⟩
      | (none, x) => pure (.refused, { s with x := x })
    | .root i n ρ => run i n fun u => if u.phase = .joining ∨ u.phase = .closing then
        (fun r => (r.elim .refused .reveal, s)) <$> tally (.root (tag (u.phase = .closing) u.view) i ρ) else no
    | .list i n l => run i n fun u => if u.phase = .joining ∨ u.phase = .closing then do
        let r : Option Prop ← tally (.list (tag (u.phase = .closing) u.view) i l)
        if r = none then pure (.refused, s) else
        if r ≠ some True then pure (.stop, s.put i n { u with phase := if u.phase = .closing then .failed else .over }) else
        if u.phase = .closing then
          (fun y => (.locked y, s.put i n { u with phase := .locked })) <$> latch (.lock (u.view.rid, true) i)
        else do
          let h : Option G.Dg ← latch (.note (u.view.rid, true) i)
          let y ← (k.go i n s.x).via down
          pure (.round y.1 h, { s.put i n { u with phase := .live, rounds := 1 } with
            notes := update s.notes (u.view.rid, true) (update (s.notes (u.view.rid, true)) i (h <|> s.notes (u.view.rid, true) i)), x := y.2 })
      else no
    | .reply i n e => run i n fun u => if u.phase = .live then
        let notes := if u.view.len = 0 then E.notes e else u.notes
        if s.notes (u.view.rid, true) i ≠ some (notes i) then pure (.stop, s.put i n { u with phase := .failed }) else do
        match ← (k.reply i n e s.x).via down with
        | (none, x) => pure (.stop, { s.put i n { u with phase := .failed } with x := x })
        | (some (v, some y), x) => pure (.round y none, { s.put i n { u with view := v, rounds := u.rounds + 1, notes := notes } with x := x })
        | (some (v, none), x) =>
          (fun r => (.commit r.1, r.2)) <$> commitsC X k { s with x := x } i n true { u with view := v, phase := .closing, notes := notes }
      else no
    | .ready i n pre => run i n fun u => if u.phase = .locked then do
        let r : Prop ← latch (.test (u.view.rid, true) u.req.prog.preparers u.notes pre)
        if r then (fun x => (.done, { s.put i n { u with phase := .ready } with x := x })) <$> (k.finish i n s.x).via down
        else pure (.refused, s)
      else no
    | .open i n => run i n fun u => if u.phase = .live ∨ u.phase = .closing ∨ u.phase = .failed then do
        let sums ← tally (.free (u.view.rid, true))
        (fun y => (y.1.elim .refused .opened, { s.put i n { u with phase := .dead } with x := y.2 })) <$> (k.shows s.runs sums i n u s.x).via down
      else no
    | .pads i n r => run i n fun u => if u.phase = .dead ∧ 1 ≤ r ∧ r ≤ u.rounds then
        pure (.pads (k.pads i r (u.view.upto (r - 1)).now u s.x), s) else no
    | .entry i n => run i n fun u => if u.phase = .dead then (fun r => (.entry r, s)) <$> tally (.give (tag true u.view) i) else no
    | .result i n => (.result ·, s) <$> (k.result i n s.x).via down

/-- The steps of tallies and locks, over the one hash. -/
def inner (a b : Prop) : (c : Acts E) → E.commits.State × E.locks.State →
    Prog (Ask₁ E) (Ans₁ E) (ActsAns E c × E.commits.State × E.locks.State)
  | .inl c, s => (·, s) <$> call (R := Ans₁ E) (.inl c)
  | .inr (.inl x), s => (fun r => (r.1, r.2, s.2)) <$> (Committing.steps a x s.1).via fun z => hash₁ (.inl z)
  | .inr (.inr x), s => (fun r => (r.1, s.1, r.2)) <$> (Locking.steps b x s.2).via fun z => hash₁ (.inr z)
theorem down_inner {α : Type} (a b : Prop) (p : Prog (Ask₁ E) (Ans₁ E) α) (s) : (p.via down).serve (inner a b) s = (·, s) <$> p := by
  rw [serve_via]
  have : (fun (x : Ask₁ E) s => (down x).serve (inner a b) s) = fun x s => (·, s) <$> call x := by
    funext x s
    rcases x with c | z | z <;> simp only [down, tally, latch, serve_call, inner, Committing.steps, Locking.steps, via_map, via_call,
      Functor.map_map, hash₁]
  rw [this, serve_still, via_self]

/-- The shadow of a memory. -/
def framesOf (t : E.commits.State) : E.commits.Key → G.H → Option E.commits.Frame := fun κ j => (t.seat κ j).map (·.frame)
def notesOf (t : E.locks.State) : E.locks.Name → G.H → Option G.Dg := fun b j => (t.noted b j).map (·.2)
def shade (s : E.Mem × τ) : Shade E τ × E.commits.State × E.locks.State :=
  (⟨s.1.runs, framesOf s.1.tally, notesOf s.1.locks, s.2⟩, s.1.tally, s.1.locks)

section Shadows
variable {t : E.commits.State} {κ : E.commits.Key} {j : G.H} {a : E.commits.Frame}
theorem ghost_none {l} : (ghost (framesOf t)).seat κ l = none ↔ t.seat κ l = none := by simp [ghost, framesOf]
theorem ghost_open : (ghost (framesOf t)).Open κ j a = t.Open κ j a := by simp only [State.Open, ghost_none]
theorem ghost_others {P} : (ghost (framesOf t)).Others κ P j = t.Others κ P j := by simp only [State.Others, ne_eq, ghost_none]
theorem ghost_split : (ghost (framesOf t)).Split κ a = t.Split κ a := by
  refine propext (exists_congr fun l => ?_)
  simp only [ghost, framesOf]
  cases t.seat κ l <;> simp
theorem frames_put (x : E.commits.Seat) : framesOf (t.put κ j x) = update (framesOf t) κ (update (framesOf t κ) j (some x.frame)) := by
  funext κ' l
  by_cases e : κ' = κ
  · subst e
    by_cases e' : l = j
    · subst e'; simp [framesOf, State.put]
    · simp [framesOf, State.put, e']
  · simp [framesOf, State.put, e]
theorem frames_keep {x y : E.commits.Seat} (h : t.seat κ j = some x) (e : y.frame = x.frame) : framesOf (t.put κ j y) = framesOf t := by
  rw [frames_put, e, show some x.frame = framesOf t κ j by simp [framesOf, h], update_eq_self, update_eq_self]
theorem frames_reveal (ρ) : framesOf (t.reveal κ j ρ).2 = framesOf t := by
  unfold State.reveal
  split
  · split_ifs
    · rename_i x h _; exact frames_keep h rfl
    · rfl
  · rfl
theorem frames_give : framesOf (t.give κ j).2 = framesOf t := by
  unfold State.give
  split
  · split_ifs
    · rename_i x h _; exact frames_keep h rfl
    · rfl
  · rfl
theorem frames_test (b : Prop) (l) : Leaves (fun r => framesOf r.2 = framesOf t) (t.test κ b j l) := by
  unfold State.test
  split
  · split
    · split_ifs
      · rename_i x h _ _ _ _; exact ends_any _ fun _ => frames_keep h rfl
      · rfl
    · rfl
  · rfl
theorem frames_commit (m) : Leaves (fun r => framesOf r.2 = update (framesOf t) κ (update (framesOf t κ) j (some a))) (t.commitTo κ j a m) :=
  fun _ _ => frames_put _
variable {v : E.locks.State} {b : Prop} {x : E.locks.Name}
theorem notes_note : Leaves (fun r => notesOf r.2 = update (notesOf v) x (update (notesOf v x) j (r.1 <|> notesOf v x j)))
    (Locking.steps b (.note x j) v) := by
  simp only [Locking.steps]
  split_ifs
  · intro y h
    funext x' l
    by_cases e : x' = x
    · subst e
      by_cases e' : l = j
      · subst e'; simp [notesOf]
      · simp [notesOf, e']
    · simp [notesOf, e]
  · show notesOf v = _
    simp
theorem locks_test {P y z} : Leaves (fun r => r.2 = v) (Locking.steps b (.test x P y z) v) := ends_any _ fun _ => rfl
end Shadows

end RobustTools.Proof.Batch.Strict
