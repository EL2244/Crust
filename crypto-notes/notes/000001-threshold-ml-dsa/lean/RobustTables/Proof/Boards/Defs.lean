import RobustTables.Proof.Boards.Plan

/-! # Tests on keys as one more operation

The boards between pads and locks are callers of a family of operations with two hosts. A test on a key is one more operation. The first host reads the
tables. The second compares open keys with their cells. If a key in the test is not open, it logs one guess and answers no. -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Locks Finset Function Classical
open scoped ENNReal
variable {p : Profile} (X : Firm p)

/-! ## The operations and their two hosts -/
abbrev Op' := Op X.R ⊕ Probe X
variable {X} in
abbrev Op'.Val : Op' X → Type := Two Op.Val fun _ => Prop
abbrev Ops' := Prog (Op' X) Op'.Val
abbrev Env' := Prog (Post' X) Post'.Reply Prop
variable {X} (C C' : Finset p.Party)
/-- The keys that a test holds, with its values for them. -/
def Probe.guesses (y : Probe X) : List (Guess X.R) := match y.k with
  | .chain k => Locks.guesses (.body y.v y.i y.j k)
  | .seed false k => [⟨.rej (position y.v y.i).kit y.j, k⟩]
  | .seed true k => [⟨.acc (position y.v y.i).kit y.j, k⟩]
/-- The lists in a test have the lengths of the true chain. -/
def Probe.Shaped (y : Probe X) : Prop := match y.k with | .chain k => Locks.Shaped (.body y.v y.i y.j k) | _ => True
/-- A test on cells. -/
def probeCells (y : Probe X) (S : Side X.R) : Code X.R (Prop × Side X.R) :=
  if y.j ∈ C' ∨ ¬ y.Shaped then pure (False, S) else match y.guesses.find? fun g => decide (g.1 ∉ S.opened) with
    | some g => pure (False, { S with log := g :: S.log })
    | none => (·, S) <$> allTrue y.guesses
def first' : (x : Op' X) → Tbl X.R → PMF (x.Val × Tbl X.R)
  | .inl x, T => first x T
  | .inr y, T => lawWith tab (y.truth C') T
def onCells' (eager : Bool) : (x : Op' X) → Side X.R → Code X.R (x.Val × Side X.R)
  | .inl x, S => onCells C' eager x S
  | .inr y, S => if eager then secretCells y.v >>= fun _ => probeCells C' y S else probeCells C' y S
abbrev second' (eager : Bool) := under (ro (Cell.law X.R)) (onCells' (X := X) C' eager)
def win₁' (E : Ops' X Prop) : ℝ≥0∞ := mean (lawWith (first' C') E fun _ => none) fun r => ind r.1
def win₂' (eager : Bool) (E : Ops' X Prop) : ℝ≥0∞ := mean (lawWith (second' C' eager) E ({}, fun _ => none)) fun r => ind r.1
def lose₂' (eager : Bool) (E : Ops' X Prop) : ℝ≥0∞ := mean (lawWith (second' C' eager) E ({}, fun _ => none)) fun r => risk r.2
def Owned' : Op' X → Prop | .inl x => Owned C' x | .inr _ => True

/-! ## The boards as callers -/
/-- A board with tests, where a yes needs `g` too. -/
def probingO (g : Board X.R → Probe X → Prop) (h : (x : Post X.R) → Board X.R → Ops X.R (x.Reply × Board X.R)) :
    (x : Post' X) → Board X.R → Ops' X (x.Reply × Board X.R)
  | .inl x, B => lift (h x B)
  | .inr y, B => (fun t : Prop => (t ∧ g B y, B)) <$> own (V := fun _ => Prop) y
def around' (h : (x : Post' X) → Board X.R → Ops' X (x.Reply × Board X.R)) (D : Env' X) : Ops' X Prop := Prod.fst <$> D.serve h {}
/-- The caller with `H` as its own draws. -/
def absorb' (D : Caller' X Prop) : Env' X := Prod.fst <$> D.serve (σ := Bytes → Option Out)
  (fun | .inl z, T => sample (ro (fun _ => unif Out) z T) | .inr x, T => (·, T) <$> call x) fun _ => none
/-- Calls of `Hash`, showings and tests. -/
def counted' : Post' X → Bool | .inl x => counted x | .inr _ => true
/-- The two rules for tests. -/
abbrev always : Board X.R → Probe X → Prop := fun _ _ => True
abbrev shut : Board X.R → Probe X → Prop := fun B y => ∀ c ∈ y.keys, Opened C B c

/-! ## The hosts on joint states -/
theorem first_lift {α : Type} (c : Ops X.R α) (T : Tbl X.R) : lawWith (first' C') (lift c : Ops' X α) T = lawWith first c T := by
  rw [lift, lawWith_via]; exact congrArg (lawWith · c T) (funext fun x => funext fun T => lawWith_call _ _ _)
theorem second_lift {α : Type} (eager : Bool) (c : Ops X.R α) (t : Side X.R × Cells X.R) :
    lawWith (second' C' eager) (lift c : Ops' X α) t = lawWith (second C' eager) c t := by
  rw [lift, lawWith_via]; exact congrArg (lawWith · c t) (funext fun x => funext fun T => lawWith_call _ _ _)
variable (g : Board X.R → Probe X → Prop) (h : (x : Post X.R) → Board X.R → Ops X.R (x.Reply × Board X.R))
/-- The board on cells, with late draws. -/
abbrev cellHost := under (second' C' false) (probingO g h)
theorem cellHost_post (x : Post X.R) (s : Board X.R × Side X.R × Cells X.R) :
    cellHost C' g h (.inl x) s = under (second C' false) h x s := congrArg (PMF.map _) (second_lift C' false (h x s.1) s.2)
theorem cellHost_probe (y : Probe X) (s : Board X.R × Side X.R × Cells X.R) : cellHost C' g h (.inr y) s =
    (lawWith (ro (Cell.law X.R)) (probeCells C' y s.2.1) s.2.2).map fun r => (r.1.1 ∧ g s.1 y, s.1, r.1.2, r.2) := by
  simp only [cellHost, under, probingO, lawWith_map, PMF.map_comp]
  erw [lawWith_call]
  simp only [under, onCells', Bool.false_eq_true, if_false, PMF.map_comp]; rfl
theorem win_cells (D : Env' X) : win₂' C' false (around' (probingO g h) D) =
    mean (lawWith (cellHost C' g h) D ({}, {}, fun _ => none)) fun r => ind r.1 := by
  simp only [win₂', around', mean_lawWith_map, mean_lawWith_serve]
theorem lose_cells (D : Env' X) : lose₂' C' false (around' (probingO g h) D) =
    mean (lawWith (cellHost C' g h) D ({}, {}, fun _ => none)) fun r => risk r.2.2 := by
  simp only [lose₂', around', mean_lawWith_map, mean_lawWith_serve]

/-! ## The steps -/
/-- Pads under either rule for tests. It is an equation. -/
def Pads' : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller' X Prop), Fine (R := X.R) C C' ε →
  Pr (run' (truthful C' (realBoard C C')) D) = Pr (run' (truthful C' (padBoard C C')) D) ∧
  Pr (run' (strict C C' (realBoard C C')) D) = Pr (run' (strict C C' (padBoard C C')) D)
/-- The two hosts agree until a guess is true. -/
def Swap' : Prop := ∀ (p : Profile) (X : Firm p) (C' : Finset p.Party) (E : Ops' X Prop), Only (Owned' C') E →
  win₁' C' E ≤ win₂' C' false E + lose₂' C' false E ∧ win₂' C' false E ≤ win₁' C' E + lose₂' C' false E
/-- The boards are callers of the first host. -/
def Forms' : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (g : Board X.R → Probe X → Prop) (D : Caller' X Prop),
  Pr (run' (probing C' g (padBoard C C')) D) = (win₁' C' (around' (probingO g (padO C C')) (absorb' D))).toReal ∧
  Pr (run' (probing C' g (lockBoard C C')) D) = (win₁' C' (around' (probingO g (lockO C C')) (absorb' D))).toReal ∧
  (∀ D : Env' X, Only (Owned' C') (around' (probingO g (padO C C')) D) ∧ Only (Owned' C') (around' (probingO g (lockO C C')) D)) ∧
  ∀ n, D.Calls n → Law.Calls counted' (absorb' D) n
/-- On cells, the completing role moves to the keeper apart, and the locks are set late. -/
def Moves' : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (D : Env' X), Fine (R := X.R) C C' ε →
  win₂' C' false (around' (probingO always (padO C C')) D) ≤ win₂' C' false (around' (probingO always (lockO C C')) D) ∧
  lose₂' C' false (around' (probingO always (padO C C')) D) ≤ lose₂' C' false (around' (probingO always (lockO C C')) D)
/-- On cells a test is true on open keys alone. -/
def Shuts : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (D : Env' X), Fine (R := X.R) C C' ε →
  lawWith (cellHost C' always (padO C C')) D ({}, {}, fun _ => none) = lawWith (cellHost C' (shut C) (padO C C')) D ({}, {}, fun _ => none)
/-- Each call of `Hash`, each showing and each test adds at most `ε`. -/
def Rare' : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (D : Env' X) (n : ℕ), Fine (R := X.R) C C' ε →
  Law.Calls counted' D n → lose₂' C' false (around' (probingO always (lockO C C')) D) ≤ n * .ofReal ε

end RobustTables.Boards
