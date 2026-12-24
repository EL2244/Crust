import MoulinTables.Statement.Engine.Gates
import MoulinTables.Statement.Two.Numbers
import Rust.Std.Bytes
import Rust.Frazil.Funs.Tables
/-! # The circuits of a batch and their tables

Section 4 of specs/frazil.md, on tables and circuits. A circuit is a script of sums and kept places over any kind of wire.
Scripts and Factors say that the code makes these calls in this order, and Laws that the written tables give the nonce and the coin of
the model on fair bits. Statement.Gates says what the outputs hold if wires hold bits. A function of the index is given by its values. -/
noncomputable section
namespace Refine.Frazil.Tables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil
open frazil.tables (Gates Value Terms Table)
open Common (unif)
open _root_.MoulinCores.Circuits (Bit Pick bitAt)
open _root_.MoulinTables (Row)

/-! ## Scripts -/
/-- A free sum, with one if asked, and a kept place. -/
structure Ops (m : Type → Type) (B : Type) where
  sum : List B → Bool → m B
  keep : List (B × B) → Option B → m B
/-- Products, a linear part and a constant. -/
structure Form (B : Type) where
  products : List (B × B)
  linear : List B
  one : Bool
/-- A product with a constant joins the linear part or falls away. -/
def Form.add {B : Type} (t : Form B) : Value B × Value B → Form B
  | (.Bits x, .Bits y) => { t with products := t.products ++ [(x, y)] }
  | (.Fixed a, .Bits x) | (.Bits x, .Fixed a) => if a then { t with linear := t.linear ++ [x] } else t
  | (.Fixed a, .Fixed b) => { t with one := t.one ^^ (a && b) }
def Form.zero {B : Type} : Form B := ⟨[], [], false⟩
/-- Whether product a is a term of the normal form of f. -/
def coeff (f : ℕ → Bool) (a : ℕ) : Bool := ((List.range (a + 1)).filter fun j => j &&& a = j ∧ f j).length % 2 = 1
/-- The factors that a names, and the number that names these factors. -/
def factors (a : ℕ) : List ℕ := (List.range 8).filter a.testBit
def naming (l : List ℕ) : ℕ := (l.map (2 ^ ·)).sum
/-- The most of 1, 2 and 4 under a degree. -/
def most (d : ℕ) : ℕ := if d ≤ 2 then 1 else if d ≤ 4 then 2 else 4
/-- At most n groups of the bits that are left, from the last one up. -/
def sizes : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, left, size => if left = 0 then [] else min left size :: sizes n (left - min left size) (size + 1)
/-- The threshold and the alias of cell j. -/
def threshold (T : Table) (j : ℕ) : ℕ := (T.cells.val[j]!).1.val
def other (T : Table) (j : ℕ) : ℕ := (T.cells.val[j]!).2.val

section
variable {m : Type → Type} [Monad m] {B : Type} [Inhabited B] (o : Ops m B)
/-- A sum, or a constant if it has no part. -/
def total (parts : List B) (one : Bool) : m (Value B) := if parts.isEmpty then pure (.Fixed one) else .Bits <$> o.sum parts one
/-- The products and the linear part, with a further term. A lone constant is the sum of a factor with itself and one. -/
def close (t : Form B) (further : Option B) : m (List (B × B) × Option B) :=
  let linear := t.linear ++ further.toList
  let linear := if linear.isEmpty && t.one then [t.products[0]!.1, t.products[0]!.1] else linear
  if linear.isEmpty then pure (t.products, none) else (fun x => (t.products, some x)) <$> o.sum linear t.one
def kept (t : Form B) : m B := do let x ← close o t none; o.keep x.1 x.2
/-- A form with no product is a sum. -/
def settle (t : Form B) : m (Value B) := if t.products.isEmpty then total o t.linear t.one else .Bits <$> kept o t
/-- The products of the index bits by rising number. Entry 0 repeats the first bit and is not read. -/
def products (bits : List B) : m (List B) := (List.range' 1 (2 ^ bits.length - 1)).foldlM (init := [bits[0]!]) fun before a =>
  let l := factors a
  (before ++ [·]) <$> if l.length = 1 then pure bits[l[0]!]!
    else o.keep [(before[naming (l.take (most l.length))]!, before[naming (l.drop (most l.length))]!)] none
def function (all : List B) (f : ℕ → Bool) : m (Value B) :=
  total o (((List.range' 1 (all.length - 1)).filter (coeff f)).map (all[·]!)) (coeff f 0)
def prefixes (fair : List B) : m (List B) := do
  (List.range' 1 (fair.length - 1)).foldlM (init := [← o.sum [fair[0]!] true]) fun before i => do
    let next ← o.sum [fair[i]!] true
    (before ++ [·]) <$> o.keep [(before[i - 1]!, next)] none
/-- The form of one bit, where c g a says whether product a is a term in row g. -/
def bitForm (all zeros : List B) (c : ℕ → ℕ → Bool) : m (Form B) := (List.range all.length).foldlM (init := .zero) fun t a =>
  (fun s => t.add (if a = 0 then .Fixed true else .Bits all[a]!, s)) <$>
    total o (((List.range zeros.length).filter fun g => c g a != c (g + 1) a).map (zeros[·]!)) (c 0 a)
/-- Rows: the forms of the bits of a magnitude, lowest first. -/
def rows (table : List ℕ) (index fair : List B) : m (List (Form B)) := do
  let all ← products o index
  let zeros ← prefixes o fair
  (List.range (index.length + 1)).mapM fun i => bitForm o all zeros fun g => coeff fun j => table[2 ^ index.length * g + j]!.testBit i
/-- A group of fair bits, whose first one meets bit top of the thresholds. -/
def group (T : Table) (top : ℕ) (all fair : List B) (below : Value B) : m (Value B) := do
  let zeros ← prefixes o fair
  let t ← (List.range fair.length).foldlM (init := .zero) fun (t : Form B) i => do
    let here ← if i = 0 then pure fair[0]! else o.sum [zeros[i - 1]!, zeros[i]!] false
    (fun τ => t.add (.Bits here, τ)) <$> function o all fun j => (threshold T j).testBit (top - i)
  settle o (t.add (.Bits zeros[fair.length - 1]!, below))
/-- All groups, for w index bits. -/
def keeps (T : Table) (w : ℕ) (all fair : List B) : m (Value B) :=
  (·.1) <$> (sizes T.bits.val T.bits.val (Nat.clog 2 w + 1)).foldlM (init := (.Fixed false, T.bits.val)) fun x size =>
    (·, x.2 - size) <$> group o T (T.bits.val - 1 - (x.2 - size)) all ((fair.take x.2).drop (x.2 - size)) x.1
/-- Alias: the forms of some functions of the value that the table draws. -/
def «alias» (T : Table) (functions : List (ℕ → Bool)) (index fair : List B) : m (List (Form B)) := do
  let all ← products o index
  let R ← keeps o T index.length all fair
  functions.mapM fun φ => do
    let gap ← function o all fun j => φ j ^^ φ (other T j)
    (fun x => (Form.zero.add (R, gap)).add (.Fixed true, x)) <$> function o all fun j => φ (other T j)
/-- The form of b_j, from the cells hot and the bits above of the high part of the coin. -/
def verdict (hot above : List (Value B)) (k₀ j : ℕ) : Form B :=
  let G := hot.length
  ((List.range' 1 (G - k₀ - 1)).map (fun i => (hot.getD ((j + G - i) % G) (.Fixed false), above.getD (i - 1) (.Fixed false))) ++
    (List.range (k₀ + 1)).map fun i => (hot.getD ((j + i) % G) (.Fixed false), Value.Fixed true)).foldl Form.add .zero
def verdicts (T : Table) (k₀ : ℕ) (cell index fair : List B) : m (List B) := do
  let G := 2 ^ cell.length
  let above ← (← «alias» o T ((List.range' 1 (G - k₀ - 1)).map fun i x => i ≤ x ∧ x < G) index fair).mapM (settle o)
  let all ← products o cell
  let hot ← (List.range G).mapM fun x => function o all (· = x)
  (List.range G).mapM fun j => kept o (verdict hot above k₀ j)
/-- The same with the call last for the places of the verdict bits. -/
def verdictsBy (last : List (B × B) → Option B → m B) (T : Table) (k₀ : ℕ) (cell index fair : List B) : m (List B) := do
  let G := 2 ^ cell.length
  let above ← (← «alias» o T ((List.range' 1 (G - k₀ - 1)).map fun i x => i ≤ x ∧ x < G) index fair).mapM (settle o)
  let all ← products o cell
  let hot ← (List.range G).mapM fun x => function o all (· = x)
  (List.range G).mapM fun j => kept ⟨o.sum, last⟩ (verdict hot above k₀ j)
/-- The same calls up to the cells hot and the bits above, with no verdict bit. -/
def halves (T : Table) (k₀ : ℕ) (cell index fair : List B) : m (List (Value B) × List (Value B)) := do
  let G := 2 ^ cell.length
  let above ← (← «alias» o T ((List.range' 1 (G - k₀ - 1)).map fun i x => i ≤ x ∧ x < G) index fair).mapM (settle o)
  let all ← products o cell
  (·, above) <$> (List.range G).mapM fun x => function o all (· = x)
end

/-! ## Values -/
/-- The number with these bits, and the place of the first 1, which is the length if there is none. -/
def number (l : List Bit) : ℕ := Nat.ofDigits 2 (l.map ZMod.val)
def first (l : List Bit) : ℕ := l.findIdx (· = 1)
/-- The magnitude in the row of the first 1. -/
def atRow (table : List ℕ) (index fair : List Bit) : ℕ := table[2 ^ index.length * first fair + number index]!
/-- The cell if the digit of its threshold at the first 1 is set, and else its alias. -/
def drawn (T : Table) (index fair : List Bit) : ℕ :=
  let j := number index
  if first fair < T.bits.val ∧ (threshold T j).testBit (T.bits.val - 1 - first fair) then j else other T j
/-- The verdict bit b_j at a cell, as in Kit.Passes and Two.Attempt.Passes. -/
def Passes (G k₀ cell high : ℕ) (j : ℤ) : Prop := 0 ≤ (cell - j - k₀ - 1) % G + k₀ - G + 1 + high
def bit (p : Prop) : Bit := open Classical in if p then 1 else 0
def Form.value (t : Form Bit) : Bit := (t.products.map fun p => p.1 * p.2).sum + t.linear.sum + bit t.one

/-! ## Readings of the code -/
section
variable {C B : Type}
def slice (l : List B) : Slice B := .from (l.take Usize.max) (by simp)
def vector (l : List B) : alloc.vec.Vec B := .from (l.take Usize.max) (by simp)
/-- The calls of a gate set of the code. -/
def calls (G : Gates C B) : Ops (StateT C Result) B := ⟨fun l one c => G.sum c (slice l) one, fun p x c => G.keep c (vector p) x⟩
def form (t : Terms B) : Form B := ⟨t.products.val, t.linear.val, t.one⟩
/-- The call of the code gives what the script gives, read through f, and fails or runs on where it does. -/
def Runs {α β : Type} (code : Result (α × C)) (f : α → β) (script : Result (β × C)) : Prop :=
  (fun r => (f r.1, r.2)) <$> code = script
/-- A table with 2^w cells. -/
structure Fit (T : Table) (w : ℕ) : Prop where
  cells : T.cells.val.length = 2 ^ w ∧ 1 ≤ w ∧ w ≤ 7
  bits : T.bits.val ≤ 64
  others : ∀ j < 2 ^ w, other T j < 2 ^ w
/-- Rows on w index bits and t fair bits. -/
def FitRows (table : List U8) (w t : ℕ) : Prop := 1 ≤ w ∧ w ≤ 7 ∧ 1 ≤ t ∧ t ≤ 64 ∧ table.length = 2 ^ w * (t + 1)
/-- The wires of the terms hold bits on which the form has the value x. -/
def Worth (holds : B → Bit → Prop) (t : Terms B) (x : Bit) : Prop := ∃ v : Form Bit, v.value = x ∧ v.one = t.one ∧
  List.Forall₂ (fun a b => holds a.1 b.1 ∧ holds a.2 b.2) t.products.val v.products ∧ List.Forall₂ holds t.linear.val v.linear
/-- A constant is the bit x, or a wire holds it. -/
def Has (holds : B → Bit → Prop) : Value B → Bit → Prop
  | .Fixed b, x => x = bit b
  | .Bits w, x => holds w x
end

/-! ## Claims -/
/-- **The code makes the calls of the scripts.** form needs a product where the form is a lone constant. The forms of an alias table
have no constant if cell 0 is its own alias and the functions vanish there. -/
def Scripts : Prop := ∀ (C B : Type) [Inhabited B] (G : Gates C B) (c : C) (index fair : Slice B),
  (∀ (t : Terms B) x, t.linear.val.length < 2 ^ 30 → (t.one = true → t.products.val ≠ [] ∨ t.linear.val ≠ [] ∨ x ≠ none) →
    Runs (Terms.form G.coremarkerCopyInst G t c x) (fun r => (r.1.val, r.2)) (close (calls G) (form t) x c)) ∧
  (∀ table : Slice U8, FitRows table.val index.val.length fair.val.length →
    Runs (tables.rows G c table index fair) (·.val.map form) (rows (calls G) (nats table.val) index.val fair.val c)) ∧
  ∀ T, Fit T index.val.length → fair.val.length = T.bits.val →
    (∀ functions : Slice U128, let code := tables.alias G c T functions index fair
      Runs code (·.val.map form) («alias» (calls G) T (functions.val.map (·.val.testBit)) index.val fair.val c) ∧
      (other T 0 = 0 → (∀ φ ∈ functions.val, φ.val.testBit 0 = false) → ∀ r, code = .ok r → ∀ t ∈ r.1.val, t.one = false)) ∧
    ∀ (k₀ : Usize) (cell : Slice B), cell.val.length = index.val.length → k₀.val < 2 ^ index.val.length →
      Runs (tables.verdicts G c T k₀ cell (index, fair)) (·.val)
        (verdictsBy (calls G) (fun p x c => G.last c (vector p) x) T k₀.val cell.val index.val fair.val c)

/-- index counts the index bits, and digits gives the binary digits of a number. -/
def Digits : Prop := (∀ T w, Fit T w → Table.index T ⦃ r => r.val = w ⦄) ∧
  ∀ n : Usize, n.val ≤ 7 → tables.digits n ⦃ r => r.val.length = n.val ∧ ∀ i < n.val, ∀ x, (r.val[i]!).val.testBit x = (x < 2 ^ n.val ∧ x.testBit i) ⦄

/-- **Products and the factors of the verdict bits** make the calls of the scripts, on one to seven bits of a cell, with a table, index and
fair bits that fit this width and k₀ under 2^w. -/
def Factors : Prop := ∀ (C B : Type) [Inhabited B] (G : Gates C B) (c : C) (cell : Slice B), let w := cell.val.length
  1 ≤ w → w ≤ 7 → Runs (tables.products G c cell) (·.val) (products (calls G) cell.val c) ∧
  ∀ T (k₀ : Usize) (index fair : Slice B), Fit T w → index.val.length = w → fair.val.length = T.bits.val → k₀.val < 2 ^ w →
    Runs (tables.factors G c T k₀ cell (index, fair)) (·.val.map (·.val))
      ((fun r => [r.1, r.2]) <$> halves (calls G) T k₀.val cell.val index.val fair.val <| c)

/-- The value on fair bits, from rows and from an alias table. -/
def rowLaw (table : List U8) (w t : ℕ) : PMF ℕ := (unif (Pick w t)).map fun ω => atRow (nats table) (.ofFn ω.1) (.ofFn ω.2)
def cellLaw (T : Table) (w : ℕ) : PMF ℕ := (unif (Pick w T.bits.val)).map fun ω => drawn T (.ofFn ω.1) (.ofFn ω.2)
/-- A place: the w bits of a magnitude, each plus a fair sign s, less (2^w - 1) s. -/
def placeLaw (w : ℕ) (magnitude : PMF ℕ) : PMF ℤ := do
  let x ← magnitude; let s ← unif Bit
  pure (number ((List.range w).map fun i => bitAt x i + s) - (2 ^ w - 1) * s.val)
/-- The digits of the coin from bit s on, with their widths. -/
def lowLaw : ℕ → List (Table × ℕ) → PMF ℕ
  | _, [] => pure 0
  | s, x :: l => do let j ← cellLaw x.1 x.2; pure (2 ^ s * j + (← lowLaw (s + x.2) l))
def model : profile.Row → Row | .Three => .three | .Two => .two | .Small => .twoSmall
/-- The shapes of the written tables of row r. Cell 0 of a table of a digit is its own alias, and thresholds lie under 2^bits. -/
structure Shaped (k : tables.Constants) (r : Row) : Prop where
  rows : FitRows (k.rows.val[0]!).val 3 r.t₁ ∧ FitRows (k.rows.val[1]!).val 4 59
  cells : ∃ a b, k.cells.val = [a, b] ∧ Fit a 4 ∧ a.bits.val = r.t₁ - 1 ∧ Fit b 5 ∧ b.bits.val = 58
  digits : List.Forall₂ (fun T d => Fit T d.1 ∧ T.bits.val = d.2 ∧ other T 0 = 0) k.digits.val r.digits
  top : Fit k.top (Nat.log 2 r.cells) ∧ k.top.bits.val = 44
  thresholds : ∀ T ∈ k.cells.val ++ k.digits.val ++ [k.top], ∀ j < T.cells.val.length, threshold T j < 2 ^ T.bits.val
/-- **The written tables give the laws of the model.** Rows and alias tables give the places of Row.table, and a fair bit, the digits
and the top table give Row.coin. The claim fixes shapes and laws, and not which tables with these laws are written. -/
def Laws : Prop := ∀ row, tables.constants row ⦃ k => let r := model row
  Shaped k r ∧
  placeLaw 4 (rowLaw (k.rows.val[0]!).val 3 r.t₁) = Row.signed r.wideMasses ∧
  placeLaw 5 (rowLaw (k.rows.val[1]!).val 4 59) = Row.signed r.narrowMasses ∧
  (∀ a b, k.cells.val = [a, b] → placeLaw 4 (cellLaw a 4) = Row.signed r.wideMasses ∧ placeLaw 5 (cellLaw b 5) = Row.signed r.narrowMasses) ∧
  (do let b ← unif Bit; let low ← lowLaw 1 (k.digits.val.zip (r.digits.map (·.1))); let high ← cellLaw k.top (Nat.log 2 r.cells)
      pure (b.val + low, high)) = r.coin ⦄

/-- **The verdict bit is that of the model,** in three and in two rounds. -/
def Joined : Prop := (∀ m (κ : MoulinTables.Kit m) (r : Row) j, κ.Passes r j ↔ Passes r.cells r.k₀ (κ.cell r) κ.coin.2 j) ∧
  ∀ (r : Row) (m : ℕ) (t : MoulinTables.Two.Attempt r m) j, t.Passes j ↔ Passes r.cells r.k₀ t.cell t.coin.2 j

/-! ## How the tables are written

Section 4 of specs/frazil.md leaves the rules to code/frazil/vectors/make.py, which takes the dealing to rows and the alias rule from code/calc/variants. These are its rules. -/
/-- The first of the places 0 to n - 1 where f is greatest. -/
def firstMax (n : ℕ) (f : ℕ → ℤ) : ℕ := (List.range n).foldl (fun b i => if f b < f i then i else b) 0
/-- One level of the dealing: the cells that each value takes. Each takes its lowest bit. Then values other than 0 whose next bit is set
take two more, the least mass first and in order among equals, and then each further pair goes to the value with the most mass left, the
first among equals. -/
def dealLevel (left : List ℕ) (cells : ℕ) : Option (List ℕ) :=
  let n := left.map (· % 2)
  if cells < n.sum ∨ (cells - n.sum) % 2 = 1 then none else
  let spare := (cells - n.sum) / 2
  let pairs := (((List.range left.length).filter fun i => 0 < i ∧ left[i]! / 2 % 2 = 1).insertionSort
    fun i i' => left[i]! ≤ left[i']!).take spare
  (List.range (spare - pairs.length)).foldlM (init := n.mapIdx fun i x => if i ∈ pairs then x + 2 else x) fun n _ =>
    let i := firstMax n.length fun i => (left[i]! : ℤ) - n[i]!
    if left[i]! < n[i]! + 2 then none else some (n.modify i (· + 2))
/-- Each value, as many times as it takes cells. -/
def names (n : List ℕ) : List ℕ := n.zipIdx.flatMap fun x => List.replicate x.1 x.2
/-- Rows 1 to bits and the last row, from masses in units of the last row: row G has cells of mass 2^(bits - G), the first level fills
rows bits and bits + 1, and each level halves what is left. -/
def deal (mass : List ℕ) (bits cells : ℕ) : Option (List (List ℕ)) := do
  let r ← (List.range bits).foldlM (init := (mass, ([] : List (List ℕ)), ([] : List ℕ))) fun s level => do
    let n ← dealLevel s.1 (cells * if level = 0 then 2 else 1)
    pure (List.zipWith (fun a b => (a - b) / 2) s.1 n, (names n).take cells :: s.2.1, if level = 0 then (names n).drop cells else s.2.2)
  if r.1.all (· = 0) then some (r.2.1 ++ [r.2.2]) else none
/-- Alias tables on masses in units of 2^-n of one cell. While a cell lies under the full mass, the last such cell takes the last cell
at or above it as its alias and keeps its own mass as its threshold, and that cell gives up the rest and, if it then lies under the full mass, counts as the
last such cell. A full cell keeps the threshold 0 and
is its own alias. -/
def aliasOf (masses : List ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  let idx := List.range masses.length
  let r := idx.foldl (init := (masses, idx.filter (masses[·]! < 2 ^ n), idx.filter (2 ^ n ≤ masses[·]!), List.replicate masses.length 0, idx))
    fun s _ => match s.2.1.getLast?, s.2.2.1.getLast? with
      | some a, some b =>
        let m := s.1.set b (s.1[b]! - (2 ^ n - s.1[a]!))
        let small := s.2.1.dropLast; let large := s.2.2.1.dropLast
        (m, if m[b]! < 2 ^ n then small ++ [b] else small, if m[b]! < 2 ^ n then large else large ++ [b],
          s.2.2.2.1.set a s.1[a]!, s.2.2.2.2.set a b)
      | _, _ => s
  r.2.2.2.1.zip r.2.2.2.2
/-- A table as pairs of numbers. -/
def cellsOf (T : Table) : List (ℕ × ℕ) := T.cells.val.map fun x => (x.1.val, x.2.val)
/-- The bits from which each digit of the coin starts. -/
def starts (r : Row) : List ℕ := (r.digits.map (·.1)).scanl (· + ·) 1
/-- **The written tables follow these rules** on the masses of the model, so each number is fixed. -/
def Written : Prop := ∀ row, tables.constants row ⦃ k => let r := model row
  (deal (List.ofFn r.wideMasses) r.t₁ 8).map List.flatten = some (nats (k.rows.val[0]!).val) ∧
  (deal (List.ofFn r.narrowMasses) 59 16).map List.flatten = some (nats (k.rows.val[1]!).val) ∧
  k.cells.val.map cellsOf = [aliasOf (List.ofFn r.wideMasses) (r.t₁ - 1), aliasOf (List.ofFn r.narrowMasses) 58] ∧
  List.Forall₂ (fun T x => cellsOf T = aliasOf (List.ofFn (r.digitMasses x.2 x.1.1 x.1.2)) x.1.2) k.digits.val (r.digits.zip (starts r)) ∧
  cellsOf k.top = aliasOf (List.ofFn r.highMasses ++ List.replicate r.k₀ 0) 44 ⦄

end Refine.Frazil.Tables
