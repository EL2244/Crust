import NistP.Small.Aeneas.Basic
import NistP.Small.Seam.Lemmas
import NistP.Small.Check.Over
import NistP.Small.Check.Pace
/-! # What the crate takes of a machine and of a layout (statements) -/
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp
open Isa (W)

abbrev Mach := Slice U64 → machine.Memory → Slice U64 → Slice U8 × Slice U8 → Slice U8 → Result (Bool × machine.Memory × Slice U8)

variable (C : Curve) (D : Dump) (X : Format C.p)

/-- The programs that are run are below this number. -/
def _root_.NistP.Small.Dump.count (D : Dump) : ℕ := if D.has 6 then 18 else if D.has 3 then 19 else if D.method = 0 then 15 else 18

/-- The constants are there, but for the words free, which the machine does not promise to keep.  Of these it may read PACE, whose bits from 4 on are h. -/
def Constant (m : machine.Memory) (free : List ℕ) (h := 0) : Prop := (∀ c < D.constants.length, c ∉ free → (nl m.val)[c]? = D.constants[c]?) ∧ (m.val[119]!).val / 16 = h
/-- Between two runs the bit COLD of PACE may be cleared. -/
def Warmed (m m' : machine.Memory) : Prop := m' = m ∨ nl m'.val = (nl m.val).set 119 ((m.val[119]!).val &&& (2 ^ 64 - 1 - 4))

/-- The call brings the program, the constants, and tables, inputs and output of the sizes of the run. -/
structure Asked (r : Run) (prog : Slice U64) (m : machine.Memory) (t : Slice U64) (a b out : Slice U8) (free : List ℕ) (h := 0) : Prop where
  program : r.prog <+: nl prog.val
  constants : Constant D m free h
  tables : r.tables ≤ t.length
  in0 : r.in0 ≤ a.length
  in1 : r.in1 ≤ b.length
  out : out.length = r.out

/-- The words that a run is given and those that it gives, as Check/Tape orders them. -/
def argsOf (r : Run) (m : machine.Memory) (t : Slice U64) (a b : Slice U8) : List W :=
  words (wl m.val) r.memIn ++ (wl t.val).take r.tables ++ packed a.val r.in0 ++ packed b.val r.in1
def resultsOf (r : Run) (y : Bool × machine.Memory × Slice U8) : List W :=
  (if y.1 then 0 else 1) :: packed y.2.2.val r.out ++ words (wl y.2.1.val) r.memOut

/-- The runs l, one after the other from the memory m, end, keep the constants and show the values r. -/
def Chain (run : Mach) (free : List ℕ) : List (List ℕ × List Arg) → machine.Memory → List (List ℕ) → Prop
  | [], _, _ => True
  | x :: l, m, r => ∀ prog t a b out, x.1 <+: nl prog.val → out.length = 0 → run prog m t (a, b) out ⦃ y =>
      Constant D y.2.1 free ∧ Shows X (wl y.2.1.val) x.2 (r.take x.2.length) ∧ ∀ m', Warmed y.2.1 m' → Chain run free l m' (r.drop x.2.length) ⦄

/-- Run i gives what `Says` says of it. -/
def Runs (run : Mach) (free : List ℕ) (i : ℕ) : Prop :=
  ∀ h ∈ D.highs i, ∀ prog m t a b out ι, Asked D (D.run i) prog m t a b out free h → (∀ g ∈ (D.run i).given, g.Holds X ι (argsOf (D.run i) m t a b)) →
    Meets C D.consts ι i ∨ i = 3 → run prog m t (a, b) out ⦃ y => y.2.2.length = out.length ∧
      (∀ c ∈ (D.run i).keeps, y.2.1.val[c]? = m.val[c]?) ∧ (¬ (D.run i).secret → Constant D y.2.1 free h) ∧
      (Meets C D.consts ι i → ∃ r, Shows X (resultsOf (D.run i) y) (D.run i).want r ∧ Says C D.consts ι i r) ∧
      (i = 3 → ∀ u v, ι 0 = values u → ι 1 = values v → u.length = C.bytes → v.length = C.bytes → ¬ (InRange C u ∧ InRange C v) → y.1 = false) ⦄

/-- Promise, Digests, Wipes and Builds, for a function on the crate's memory. -/
structure Obeys (run : Mach) (free : List ℕ) : Prop where
  runs : ∀ i < D.count, Runs C D X run free i
  digest : ∀ n ≤ D.form.size, ∀ h ∈ D.highs 100, ∀ prog m t a b out, Asked D (digestRun D n) prog m t a b out free h → run prog m t (a, b) out ⦃ y =>
    slotOf y.2.1 19 = beNat ((bl a.val).take n) ∧ ∀ c ∈ (digestRun D n).keeps, y.2.1.val[c]? = m.val[c]? ⦄
  wipe : ∀ h ∈ D.highs 99, ∀ prog m t a b out, Asked D (wipeRun D) prog m t a b out free h → run prog m t (a, b) out ⦃ _ => True ⦄
  builds : ∀ i ∈ [0, 1, 3], ∀ m (P : C.Point), Constant D m free → slotOf m 17 < C.p → slotOf m 18 < C.p → slotOf m 20 = (4 * C.b : C.F).val →
    IsAff P (slotOf m 17 : C.F) (slotOf m 18) → (i = 3 → 0 < slotOf m 19 ∧ slotOf m 19 < C.p) →
    ∃ r, Spread C D.consts (if i = 3 then slotOf m 19 else 1) i P r ∧ Chain C D X run free (D.pieces i) m r

def Inside (e : ℕ) : Prop := ∀ c ∈ D.form.element e, fieldAt ≤ c ∧ c < memoryWords

/-- The words tb hold the entries t of comb i, and the start if it is kept. -/
def Tabled (split : Bool) (i : ℕ) (tb : List U64) (t : List (List (C.F × C.F))) : Prop :=
  Seam.words D i ≤ tb.length ∧ ∀ m < (D.comb i).at'.length - 1, ∀ e (he : e < (t.getD m []).length),
    X.rep 0 (Seam.entry D split i (wl tb) (m, e, 0)) (t.getD m [])[e].1 ∧ X.rep 0 (Seam.entry D split i (wl tb) (m, e, 1)) (t.getD m [])[e].2

/-- table and pick of the field f, as Seam.Writes and Seam.Picks. -/
structure Lays (f : field.Field) (split : Bool) : Prop where
  table : ∀ i < 4, ∀ k < (D.comb i).at'.length - 1, ∀ (e size : Usize) (x n : machine.Run) (m : machine.Memory) (t : List U64) (s : Slice U64) u v,
    e.val < Seam.size D i k → size.val = Seam.size D i k → x.n.val = 1 → n.n.val = 1 → Inside D x.at.val → Inside D n.at.val →
    Seam.words D i ≤ t.length → s.val = t.drop ((D.comb i).at'.getD k 0) →
    X.rep D.form.entryClass (words (wl m.val) (D.form.element x.at.val)) u → X.rep D.form.entryClass (words (wl m.val) (D.form.element n.at.val)) v →
    field.Field.table f m x n s e size (i ≠ 0) ⦃ s' => s'.length = s.length ∧ let t' := t.take ((D.comb i).at'.getD k 0) ++ s'.val
      X.rep 0 (Seam.entry D split i (wl t') (k, e.val, 0)) u ∧ X.rep 0 (Seam.entry D split i (wl t') (k, e.val, 1)) v ∧
      (∀ q ∈ Seam.places D i, (q.1, q.2.1) ≠ (k, e.val) → Seam.entry D split i (wl t') q = Seam.entry D split i (wl t) q) ∧
      t'.drop (Seam.words D i) = t.drop (Seam.words D i) ⦄
  pick : ∀ (x n : machine.Run) (size first : Usize) (m : machine.Memory) (t : Slice U64), [x.at.val, n.at.val, x.n.val, size.val, first.val] ∈ Seam.picks D → n.n = x.n →
    D.form.entry * size.val ≤ t.length → field.Field.pick f m x n t size first ⦃ m' =>
      Seam.Picks X D [x.at.val, n.at.val, x.n.val, size.val, first.val] (wl m.val ++ wl t.val) (wl m'.val) ⦄
  halves : Seam.Halves X D split

end NistP.Small.Aeneas
