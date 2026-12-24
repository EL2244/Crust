import LargeTables.Proof.Wire.Board
import Common.Tools.OracleTable

/-! # Operations on cells, and their two hosts

All boards are callers of one family of operations. The first host answers as the tables do. The second holds the stream at each true point of Hash in a cell
of its own, answers a call that holds a key that is not open from a table apart, refuses tests that are not known to be sound, and logs them. -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} (R : Rings p)

/-- A key, by use, view, position and owner. -/
structure KeyAt (p : Profile) where (use : Use) (view : View p) (pos : ℕ) (owner : p.Party)
/-- The place of a stream. -/
inductive Spot (p : Profile) | wrap (v : View p) (j : p.Party) | lock (v : View p) (i : Fin 16) (j : p.Party) | body (v : View p) (i : Fin 16) (j : p.Party)
abbrev Spot.Val : Spot p → Type | wrap .. => Numbers R × Terms R | lock .. => Vec 5 Fq | body .. => (Terms R × Terms R) × Vec 5 Fq
/-- All values that are drawn once: the tables, blinds, covers and the streams at true points. -/
inductive Cell | table (z : Table R) | blind (a : Name) | cover (κ : Name) | spot (y : Spot p)
variable {R} in
abbrev Cell.Val : Cell R → Type | table z => z.Val | blind _ => Fin p.T → R.K | cover _ => LinearMap.ker R.long.tr | spot y => y.Val R
variable {R} in
def Cell.law : (c : Cell R) → PMF c.Val
  | table z => z.law | blind _ | cover _ | spot (.wrap ..) | spot (.lock ..) | spot (.body ..) => unif _
abbrev OnCells := Prog (Cell R) Cell.Val
abbrev Cells := Tab (Cell.Val (R := R))
/-- Code of the statement that calls the tables alone. -/
abbrev Plain := With R Empty fun _ => Unit
/-- A test on hidden values: a guess at a key, or the test of a keeper. -/
inductive Probe | key (c : KeyAt p) (k : R.K) | keeper (g : p.Party) (v : View p) (π : Proof R) (J : Job R) (chals : List Chal)
/-- A cell other than a value of Hash or a stream, the stream of an honest party at its true point, a call of Hash, keys that show, and a test with a mark
that says whether it is known to be sound. -/
inductive Op | cell (c : Cell R) | own (y : Spot p) | hash (z : Hash R) | opens (U : Set (KeyAt p)) | probe (ok : Prop) (q : Probe R)
variable {R} in
abbrev Op.Val : Op R → Type | cell c => c.Val | own y => y.Val R | hash z => z.Val | opens _ => Unit | probe .. => Prop
abbrev Ops := Prog (Op R) Op.Val
/-- The open keys and the log. -/
structure Side where (opened : Set (KeyAt p) := ∅) (log : List (Probe R) := [])

variable {R} (C C' : Finset p.Party)
def cell (c : Cell R) : OnCells R c.Val := call (R := Cell.Val) c
def op (x : Op R) : Ops R x.Val := call (R := Op.Val) x
def KeyAt.cell (c : KeyAt p) : Cell R := .table (.key c.use c.view c.pos c.owner)
def keyCell (c : KeyAt p) : OnCells R R.K := cell (.table (.key c.use c.view c.pos c.owner))
/-- Plain code on cells, and as a caller of the operations. -/
def onTables {α : Type} (q : Plain R α) : OnCells R α := q.via fun | .inr z => cell (.table z)
def ops {α : Type} (q : Plain R α) : Ops R α := q.via fun | .inr (.hash z) => op (.hash z) | .inr z => op (.cell (.table z))
/-- The covers of the kits of a view. Positions past the end read none. -/
def coversWith {M : Type → Type _} [Monad M] (get : Name → M (LinearMap.ker R.long.tr)) (v : View p) : M (Covers R) :=
  each 16 fun i => if i.val < v.list.positions.length then get (position v i).kit else pure 0
def Probe.check : Probe R → OnCells R Prop
  | .key c k => (k = ·) <$> keyCell c
  | .keeper g v π J chals => do
    let z ← coversWith (fun κ => cell (.cover κ)) v
    onTables (π.holds C v g (J.numbersOf C' chals v (J.masked chals z) g))
/-- The true point of Hash at a spot, and the value there. -/
def Spot.read : (y : Spot p) → Plain R (y.Val R)
  | .wrap v j => do look (.hash (.wrap v j (← look (.key .wrap v 0 j))))
  | .lock v i j => do look (.hash (.lock v i j (← look (.key .lock v i j))))
  | .body v i j => do look (.hash (.body v i j (← chain v i j)))
def spotOf : Hash R → Spot p | .wrap v j _ => .wrap v j | .lock v i j _ => .lock v i j | .body v i j _ => .body v i j
def uncast : (z : Hash R) → (spotOf z).Val R → z.Val | .wrap .., x | .lock .., x | .body .., x => x
/-- The list in a call has the length of the true chain. -/
def Shaped : Hash R → Prop | .body _ i _ k => k.2.length = i | _ => True
/-- The keys that a call holds, with its values for them. -/
def guesses : Hash R → List (KeyAt p × R.K)
  | .wrap v j k => [(⟨.wrap, v, 0, j⟩, k)]
  | .lock v i j k => [(⟨.lock, v, i, j⟩, k)]
  | .body v i j k => (⟨.wrap, numbered v, 0, j⟩, k.1) :: k.2.zipIdx.map fun x => (⟨.next, home v x.2, x.2, j⟩, x.1)
/-- The keys of a spot. -/
def Spot.keys : Spot p → List (KeyAt p)
  | .wrap v j => [⟨.wrap, v, 0, j⟩] | .lock v i j => [⟨.lock, v, i, j⟩]
  | .body v i j => ⟨.wrap, numbered v, 0, j⟩ :: (List.range i).map fun n => ⟨.next, home v n, n, j⟩
def allTrue : List (KeyAt p × R.K) → OnCells R Prop
  | [] => pure True
  | g :: l => do let x ← keyCell g.1; let b ← allTrue l; pure (g.2 = x ∧ b)
def anyTrue : List (Probe R) → OnCells R Prop
  | [] => pure False
  | q :: l => do let a ← q.check C C'; let b ← anyTrue l; pure (a ∨ b)
/-- The first host. -/
def first : (x : Op R) → Side R → OnCells R (x.Val × Side R)
  | .cell c, S => (·, S) <$> cell c
  | .own y, S => (·, S) <$> onTables y.read
  | .hash z, S => (·, S) <$> cell (.table (.hash z))
  | .opens _, S => pure ((), S)
  | .probe _ q, S => (·, S) <$> q.check C C'
/-- The second host. -/
def second : (x : Op R) → Side R → OnCells R (x.Val × Side R)
  | .cell c, S => (·, S) <$> cell c
  | .own y, S => (·, S) <$> cell (.spot y)
  | .hash z, S => if Shaped z then match (guesses z).find? fun g => decide (g.1 ∉ S.opened) with
      | some g => (·, { S with log := .key g.1 g.2 :: S.log }) <$> cell (.table (.hash z))
      | none => do if ← allTrue (guesses z) then (fun x => (uncast z x, S)) <$> cell (.spot (spotOf z)) else (·, S) <$> cell (.table (.hash z))
    else (·, S) <$> cell (.table (.hash z))
  | .opens U, S => pure ((), { S with opened := S.opened ∪ U })
  | .probe ok q, S => if ok then (·, S) <$> q.check C C' else pure (False, { S with log := q :: S.log })
/-- The run of a caller under a host. -/
def under' (h : (x : Op R) → Side R → OnCells R (x.Val × Side R)) (E : Ops R Prop) : PMF ((Prop × Side R) × Cells R) :=
  lawWith (ro Cell.law) (E.serve h {}) fun _ => none
/-- The chance that a test in the log holds. -/
def risk (S : Side R) (T : Cells R) : ℝ≥0∞ := lazy Cell.law (anyTrue C C' S.log) T True
def win₁ (E : Ops R Prop) : ℝ≥0∞ := mean (under' (first C C') E) fun r => ind r.1.1
def win₂ (E : Ops R Prop) : ℝ≥0∞ := mean (under' (second C C') E) fun r => ind r.1.1
def lose₂ (E : Ops R Prop) : ℝ≥0∞ := mean (under' (second C C') E) fun r => risk C C' r.1.2 r.2
/-- The caller reads no value of Hash and no stream as a plain cell. -/
def Op.Proper : Op R → Prop | .cell (.table (.hash _)) | .cell (.spot _) => False | _ => True
def Proper {α : Type} : Ops R α → Prop | .ret _ => True | .draw _ k => ∀ b, Proper (k b) | .ask x k => x.Proper ∧ ∀ r, Proper (k r)

/-- **The two hosts agree until a test in the log holds.** -/
def Swap : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (E : Ops R Prop), Proper E →
  win₁ C C' E ≤ win₂ C C' E + lose₂ C C' E ∧ win₂ C C' E ≤ win₁ C C' E + lose₂ C C' E

end LargeTables.Wire
