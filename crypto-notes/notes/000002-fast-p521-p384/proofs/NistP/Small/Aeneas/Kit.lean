import NistP.Small.Aeneas.Contract
/-! # A field with its dump and format, and what the writers of programs owe (statements) -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std WP fastp

structure Kit (C : Curve) where
  f : field.Field
  D : Dump
  X : Format C.p
  split : Bool
  R : ℕ
  free : List ℕ
  layout : ℕ      -- of the kept combs: the method of Curve::with from bit 8 on

variable {C : Curve} (K : Kit C)

/-- Where the tables begin.  A kept comb without a start has its end twice. -/
def padded (c : Comb) : List ℕ :=
  let l := if c.shape.join = 0 then c.at' else c.at' ++ [c.at'.getLastD 0]
  l ++ .replicate (18 - l.length) 0

/-- The shape of comb i of the dump. -/
structure Shaped (D : Dump) (i : ℕ) (h : ℕ) (s : comb.Shape) : Prop where
  columns : s.columns.val = (D.comb i).shape.columns
  teeth : s.teeth.val + (if s.shift.val = 0 then 0 else 1) = (D.comb i).shape.teeth
  count : s.count.val = (D.comb i).shape.count
  secret : s.secret = (i != 0)
  sides : s.sides.val = h
  once : s.once = (i == 2)
  offset : s.offset.val = (D.comb i).offset
  at' : s.at.val.map (·.val) = padded (D.comb i)
  join : s.join.val = if i = 0 then (if h = 2 then D.top.toNat else 0) else (D.comb i).shape.join
  shift : s.shift.val = (D.comb i).shape.shift

def Shapes (D : Dump) (s : Std.Array comb.Shape 4#usize) : Prop :=
  ∃ a b c d, s.val = [a, b, c, d] ∧ Shaped D 0 2 a ∧ (Shaped D 1 1 b ∧ Shaped D 3 1 b) ∧ Shaped D 2 1 c ∧ Shaped D 0 1 d

structure Params (c : comb.Parameters) : Prop where
  field : c.field = K.f
  method : c.method.val = K.D.method + 256 * K.layout ∧ K.D.method ≤ 10
  shapes : Shapes K.D c.shapes
  constants : nl c.constants.val = K.D.constants
  b : num c.b.val = K.D.b

/-- Program j, in the order of curve.rs, begins at word start j; one more may stand before program 15. -/
def Programs (D : Dump) (start : Std.Array Usize 22#usize) (w : List U64) : Prop :=
  (∀ j < 21, D.programs.getD j [] <+: (nl w).drop (start.val[j]!).val) ∧
    (D.programs.getD 21 [] ≠ [] → 13 ≤ (start.val[15]!).val ∧ D.programs.getD 21 [] <+: (nl w).drop ((start.val[15]!).val - 13))

/-- Under another method, its three numbers and then the program for its tables stand in w. -/
def Tabling (D : Dump) (win : Std.Array Usize 2#usize) (w : List U64) : Prop :=
  if D.method = 0 then win.val.map (·.val) = [0, 0] else ∃ a, win.val.map (·.val) = [a + 27, D.tabled] ∧ D.extra ++ D.tabling <+: (nl w).drop a
/-- The tables of the method in the place of comb 2 -/
def _root_.NistP.Small.Dump.swap (D : Dump) : Dump := { D with combs := D.combs.set 2 (D.comb 4) }

/-- The room for the programs: what Curve::new leaves of its words beside the two combs. -/
def Kit.room : ℕ := 40880 - (Seam.words K.D 0 + 7) / 8 * 8 - Seam.words K.D 1

def WritesPrograms : Prop := ∀ (p : comb.Program) c (w : Slice U64), p.field = K.f → p.live = false → p.length.val = 0 → p.top.val = 0 → Params K c → K.room ≤ w.length →
  curve.Program.write_programs p c w ⦃ y => y.1.2.1.val = K.D.made ∧ Tabling K.D y.1.2.2 (y.2.2.val.take (y.1.1.val[21]!).val) ∧ y.2.2.length = w.length ∧ ((y.1.1.val[21]!).val + 7) / 8 * 8 ≤ K.room ∧
    Programs K.D y.1.1 (y.2.2.val.take (y.1.1.val[21]!).val) ⦄

/-- Counts to n from both ends in turn. -/
def fromEnds (k n : ℕ) : ℕ := if k % 2 = 1 then n - 1 - k / 2 else k / 2
/-- Calls of table for different elements are taken from both ends in turn; the copies of a start stay. -/
def turn (b : List Event) : List Event := match b with
  | .table (x :: _) :: .table (y :: _) :: _ => if x = y then b else (List.range b.length).map fun k => b.getD (fromEnds k b.length) default
  | _ => b
/-- The calls of table before the first run, and what follows with its calls turned. -/
def split (l : List Event) : List Event × List Event := l.foldr (init := ([], [])) fun
  | .run p, x => ([], .run p :: (turn x.1 ++ x.2))
  | e, x => (e :: x.1, x.2)
/-- The dumps list the calls of table between two runs by element; the crate makes them in this order. -/
def turned (l : List Event) : List Event := turn (split l).1 ++ (split l).2

/-- new_comb on memory makes the runs and the calls of table that the dump lists behind the test on the curve: what they lead to holds at the end. -/
def WritesCombs : Prop := ∀ i ∈ [0, 1, 3], ∀ I : List Event → machine.Memory → List U64 → Prop,
  (∀ q l m t, I (.run q :: l) m t → ∀ prog u a b out, q <+: nl prog.val → out.length = 0 → system.Field.run K.f prog m u (a, b) out ⦃ y => I l y.2.1 t ⦄) →
  (∀ (x n : machine.Run) (e size : Usize) off secret l m t, I (.table [x.at.val, n.at.val, 1, off, e.val, size.val, Bool.toNat secret] :: l) m t → x.n.val = 1 → n.n.val = 1 →
    off ≤ t.length ∧ ∀ s : Slice U64, s.val = t.drop off → field.Field.table K.f m x n s e size secret ⦃ s' => s'.length = s.length ∧ I l m (t.take off ++ s'.val) ⦄) →
  ∀ (p : comb.Program) s (t : Slice U64), p.field = K.f → p.live = true → p.length.val = 0 → p.top.val = 0 → Shaped K.D i (if i = 0 then 2 else 1) s → I (turned (K.D.writers.getD i []).tail) p.m t.val →
    comb.Program.new_comb p s t (i == 3) ⦃ y => I [] y.2.1.m y.2.2.val ⦄

/-- The field names routines for BASE, TIMES and DIVIDE as the dump does. -/
def Named : Prop := ∀ code : U64, 31 ≤ code.val → code.val ≤ 33 → field.Field.routine K.f code ⦃ r => (r.number = 0#usize ↔ K.D.has (code.val - 29) = false) ⦄

structure Kit.Good : Prop where
  ok : K.D.Ok C K.R
  obeys : Obeys C K.D K.X (system.Field.run K.f) K.free
  lays : Lays C K.D K.X K.f K.split
  programs : WritesPrograms K
  combs : WritesCombs K
  named : Named K
  opened : K.D.has 6 → Runs C K.D K.X (system.Field.run { K.f with kind := .Open384 }) K.free 18
  wide : K.D.method ≠ 0 → Lays C K.D.swap K.X K.f K.split

end NistP.Small.Aeneas
