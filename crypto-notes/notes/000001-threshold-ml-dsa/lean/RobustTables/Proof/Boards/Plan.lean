import RobustTables.Statement.Layers
import MoulinTables.Proof.Wire.Locks.Facts

/-! # The boards of Frazil on messages, with tests on keys

A caller may also test a value against a key of a party outside `C⁺`, at any view and at any time. The three boards answer truly. A strict board answers yes
only if each key in the test was shown by a view on which all honest signers have sent. -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical
open MoulinTables.Wire.Locks (Complete shows firsts kitOf)
variable {p : Profile} (X : Firm p)

/-- A test on a key: the view, the position, the owner and the value. -/
structure Probe where (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed)
/-- The calls of the board, and tests on keys. -/
abbrev Post' := Post X.R ⊕ Probe X
variable {X} in
abbrev Post'.Reply : Post' X → Type := Two Post.Reply fun _ => Prop
abbrev Caller' := Prog (Bytes ⊕ Post' X) (Two (fun _ => Out) Post'.Reply)
abbrev Host' := (x : Post' X) → Board X.R → Code' X.R (x.Reply × Board X.R)
variable {X} (C C' : Finset p.Party)

/-- The true answer. It reads the hidden tables alone. -/
def Probe.truth {Z : Type} {Y : Z → Type} (y : Probe X) : With X.R Z Y Prop := Firm.probed C' {} y.v y.i y.j y.k
/-- The keys that a test holds. -/
def Probe.keys (y : Probe X) : Set (Locks.Key p) := match y.k with
  | .chain _ => {c | c = .gate y.v.list.coin y.j ∨ (y.j ∈ keepers y.v.list.signers ∧ ∃ n ∈ firsts y.v, c = .guard (kitOf y.v n) y.j) ∨
      ∃ n < y.i.val, c = .rej (kitOf y.v n) y.j}
  | .seed false _ => {.rej (position y.v y.i).kit y.j}
  | .seed true _ => {.acc (position y.v y.i).kit y.j}
/-- A view on which all honest signers have sent shows the key. -/
def Opened (B : Board X.R) (c : Locks.Key p) : Prop := ∃ w J, Complete C B w J ∧ c ∈ shows J w
/-- A board that also answers tests, where a yes needs `g` too. -/
def probing (g : Board X.R → Probe X → Prop) (h : Host X.R) : Host' X
  | .inl x, B => h x B
  | .inr y, B => (fun t => (t ∧ g B y, B)) <$> y.truth C'
/-- Tests are answered truly. -/
def truthful (h : Host X.R) : Host' X := probing C' (fun _ _ => True) h
/-- A test comes out true only if each key in it is open. -/
def strict (h : Host X.R) : Host' X := probing C' (fun B y => ∀ c ∈ y.keys, Opened C B c) h
/-- The run of a caller beside a board. -/
def run' (h : Host' X) (D : Caller' X Prop) : P Prop := Prod.fst <$> aside Table.law (D.serve (σ := Board X.R)
  (fun | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, B => h x B) {})
/-- Calls of `Hash`, showings and tests. -/
def tries : Bytes ⊕ Post' X → Bool | .inl _ | .inr (.inl (.send ..)) => false | _ => true
/-- At most `n` such calls. -/
def Caller'.Calls (D : Caller' X Prop) (n : ℕ) : Prop := Law.Calls tries D n

/-- The answer to a test does not read the desk. -/
theorem probed_eq {Z : Type} {Y : Z → Type} (W : Desk X.R) (v : View p) (i : Fin 16) (j : p.Party) (k : X.Keyed) :
    (Firm.probed C' W v i j k : With X.R Z Y Prop) = Probe.truth C' ⟨v, i, j, k⟩ := by
  refine congrArg (· <$> _) (funext fun t => propext (and_congr_right fun hj => ?_))
  cases k <;> simp only [Firm.Keyed.Right, Setting.chain, Named.gateKey, Named.guardKey, Named.accept, Named.seeds, if_neg hj]

/-- Pads, and the sums of weighted points. It is exact. -/
def StepPads' : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller' X Prop), p.Ok → X.R.Ok ε → C ⊆ C' → #C' = p.f →
  Pr (run' (truthful C' (realBoard C C')) D) ≤ Pr (run' (truthful C' (padBoard C C')) D)
/-- Keys, seeds, streams, locks, showings and tests. -/
def StepLocks' : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller' X Prop) (n : ℕ), p.Ok → X.R.Ok ε →
  C ⊆ C' → #C' = p.f → D.Calls n → Pr (run' (truthful C' (padBoard C C')) D) ≤ Pr (run' (truthful C' (lockBoard C C')) D) + 2 * n * ε
/-- A test on a key that is not open comes out false, but for a guess. The strict board may be the real or the padded one. -/
def StepShut : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (D : Caller' X Prop) (n : ℕ), p.Ok → X.R.Ok ε →
  C ⊆ C' → #C' = p.f → D.Calls n →
  Pr (run' (truthful C' (realBoard C C')) D) ≤ Pr (run' (strict C C' (realBoard C C')) D) + 2 * n * ε ∧
  Pr (run' (truthful C' (realBoard C C')) D) ≤ Pr (run' (strict C C' (padBoard C C')) D) + 2 * n * ε
/-- The same under any environment in place of `H`, which boards do not call. -/
def StepShutEnv : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (E : Env Bytes fun _ => Out) (D : Caller' X Prop) (n : ℕ),
  p.Ok → X.R.Ok ε → C ⊆ C' → #C' = p.f → D.Calls n →
  E.Pr (run' (truthful C' (realBoard C C')) D) ≤ E.Pr (run' (strict C C' (realBoard C C')) D) + 2 * n * ε
/-- The same under a fixed function in place of `H`. -/
def StepShutFixed : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (ε : ℝ) (g : Bytes → Out) (D : Caller' X Prop) (n : ℕ),
  p.Ok → X.R.Ok ε → C ⊆ C' → #C' = p.f → D.Calls n →
  (Env.fixed (R := fun _ => Out) g).Pr (run' (truthful C' (realBoard C C')) D) ≤
    (Env.fixed (R := fun _ => Out) g).Pr (run' (strict C C' (realBoard C C')) D) + 2 * n * ε
theorem StepShutEnv.fixed (h : StepShutEnv) : StepShutFixed := fun p X C C' ε _ => h p X C C' ε _

end RobustTables.Boards
