import Aggregate.Statement.QuantumLists
import Quantum.Lift.Statement.Circuits
/-! # The database as a sorted list, and the steps on it

A database is the list of its entries, sorted by input. An operation on some cells makes one pass over the list: it sorts
the inputs, splits their entries off, acts on them and merges them back. `stepped` is the named program of
`Statement.QuantumBuilt`, written with such operations: a layer reflects the cells that its slots name, adds their values
and reflects again, and a classical call measures one cell. `Runs` counts passes, cells and comparisons of inputs, about
`(3 d + n) (3 q + 5 n)` for `q` queries in `d` layers and `n` classical calls, the verifier's among them. This is about
`9 d q` only where `n` stays below `d`. `Keeps` carries the count to the reductions around the program.

Limits. A comparison counts as one step, though it reads two inputs of the hash. Moves of entries, tests for repeated
inputs and the making of new entries are not counted, and the list code as written is sequential. No
claim counts gates or depth, shows that the list code runs reversibly with scratch space, or prices `swap` and `probe` on one
cell. A circuit would use sorting and merging networks, at a further factor of about `log (q + n)` to its square, and these
set its depth. The test of `shorten` has no price, since it never fails. The order on inputs and `out`, which holds the
extractor, are free. With 2^12 classical calls and `q = 2^64` the count is 2^107.2 comparisons at `d = 2^40` and 2^131.2 at
`d = q`. At inputs of 2^24 bits, steps on bits are 2^24 times as many. -/
noncomputable section
namespace Aggregate.Quantum.Steps
open Classical Common Function Matrix _root_.Quantum
open _root_.Quantum.Extract (DB db onDB onOwn part look swap measuring empty Thin)
variable {C Y V W Q α β ι : Type} [LinearOrder C] {A : Q → Type} {S : Regs} {K : ℕ}

/-! ## Lists -/
/-- Splits a sorted list of entries by a sorted list of inputs. It gives the entries at the inputs, the other entries and the
number of comparisons. -/
def split : List C → List (C × Y) → List (C × Y) × List (C × Y) × ℕ
  | [], l => ([], l, 0)
  | _ :: _, [] => ([], [], 0)
  | c :: cs, e :: l => if c < e.1 then let r := split cs (e :: l); (r.1, r.2.1, r.2.2 + 1) else
      let r := split (c :: cs) l; if c = e.1 then (e :: r.1, r.2.1, r.2.2 + 2) else (r.1, e :: r.2.1, r.2.2 + 2)
/-- Merges two sorted lists, and sorts a list in `h` rounds of merging, each with the number of comparisons. -/
def merge (key : ι → C) : List ι → List ι → List ι × ℕ
  | [], l => (l, 0)
  | a :: l, [] => (a :: l, 0)
  | a :: l, b :: l' => if key a ≤ key b then let r := merge key l (b :: l'); (a :: r.1, r.2 + 1)
      else let r := merge key (a :: l) l'; (b :: r.1, r.2 + 1)
@[inherit_doc merge] def sort : ℕ → List C → List C × ℕ
  | 0, l => (l, 0)
  | h + 1, l => let a := sort h (l.take (l.length / 2)); let b := sort h (l.drop (l.length / 2))
      ((merge id a.1 b.1).1, a.2 + b.2 + (merge id a.1 b.1).2)
variable [Fintype C]
/-- The entries of a database, sorted by input, and the database on the cells `T`. -/
def listOf (D : DB C Y) : List (C × Y) := Finset.univ.sort.filterMap fun c => (D c).map (c, ·)
@[inherit_doc listOf] def keep (T : Finset C) (D : DB C Y) : DB C Y := fun c => if c ∈ T then D c else none
/-- One pass at the inputs `xs`, which writes the contents of `D'` there: what it splits off, what it keeps, the new list and
the number of comparisons. -/
def pass (xs : List C) (D D' : DB C Y) : List (C × Y) × List (C × Y) × List (C × Y) × ℕ :=
  let a := sort (Nat.clog 2 xs.length) xs; let r := split a.1 (listOf D)
  let b := merge Prod.fst (listOf (keep xs.toFinset D')) r.2.1
  (r.1, r.2.1, b.1, a.2 + r.2.2 + b.2)
variable (C Y) in
/-- **Lists.** The list fixes the database and has one pair for each entry. A pass reads and writes the named cells. -/
def Lists : Prop := Injective (listOf (C := C) (Y := Y)) ∧ ∀ D : DB C Y,
  ((listOf D).Pairwise (·.1 < ·.1) ∧ (∀ c y, (c, y) ∈ listOf D ↔ D c = some y) ∧
    (listOf D).length = (Finset.univ.filter fun c => D c ≠ none).card) ∧
  ∀ xs D', let r := pass xs D D'; let T := xs.toFinset
    r.1 = listOf (keep T D) ∧ r.2.1 = listOf (keep Tᶜ D) ∧ r.2.2.1 = listOf (fun c => if c ∈ T then D' c else D c) ∧
      r.2.2.2 ≤ xs.length * (Nat.clog 2 xs.length + 2) + 3 * (listOf D).length

/-! ## Operations on named cells -/
variable [Fintype Y] [Fintype V] [Inhabited V] [AddCommGroup V] [Fintype W]
/-- The matrix `M c` on each cell `c` of `T`, and the identity on the other cells. -/
def atCells (T : Finset C) (M : C → Matrix (Option Y) (Option Y) ℂ) : Matrix (DB C Y) (DB C Y) ℂ :=
  fun D D' => if keep Tᶜ D = keep Tᶜ D' then ∏ c ∈ T, M c (D c) (D' c) else 0
/-- The reflection of the cell `c`, which leaves out the cells in `L`. -/
def unpack (L : Finset C) (c : C) : Matrix (Option Y) (Option Y) ℂ := if c ∈ L then 1 else swap
/-- Measures the content of a cell. An empty cell gets a uniform value. -/
def probe : Y ⊕ Y → Matrix (Option Y) (Option Y) ℂ
  | .inl y => fun a b => if a = some y ∧ b = some y then 1 else 0
  | .inr y => fun a b => if a = some y ∧ b = none then 1 / (√(Fintype.card Y) : ℝ) else 0
variable (C V W K) in
abbrev Op := Matrix (dbRegs C V W K).Basis (dbRegs C V W K).Basis ℂ
/-- The inputs in the slots `l`. -/
def inputs (l : Finset (Fin K)) (z : (dbRegs C V W K).Basis) : List C := l.toList.map z.1
/-- Reflects the cells that the slots `l` name, and adds the values of these cells to the slots' outputs. -/
def reflect (L : Finset C) (l : Finset (Fin K)) : Op C V W K := fun z => onDB (atCells (inputs l z).toFinset (unpack L)) z
@[inherit_doc reflect] def add (l : Finset (Fin K)) : Op C V W K := fun z z' =>
  if z = (z'.1, fun i => if i ∈ l then z'.2.1 i + (db z' (z'.1 i)).getD default else z'.2.1 i, z'.2.2) then 1 else 0
variable (C V W K A) in
/-- **Cells.** A layer of plain queries is three operations on its cells, and a classical call is one on its cell. -/
def Cells : Prop := ∀ L : Finset C,
  (∀ l : Finset (Fin K), Extract.query (S := regs C V W K) (T := Unit) (R := A) L l (fun c => .ask (.hash c) .ret) =
    reflect L l * add l * reflect L l) ∧
  ∀ c v, look (S := regs C V W K) (Y := V) L c v = onDB (atCells {c} fun c => probe v * unpack L c)

/-! ## Whole runs -/
/-- The named program, step by step. -/
def stepped (out : α → (C → Option V) → DB C V → β) :
    Program C V W K Q A α → (C → Option V) → Finset C → Tree (dbRegs C V W K) Q A β
  | .ret a, R, _ => measuring (fun D => onDB (part (· = D))) fun D => .ret (out a R D)
  | .draw p k, R, L => .draw p fun b => stepped out (k b) R L
  | .ask (.inl x) k, R, L => .ask x fun r => stepped out (k r) R L
  | .ask (.inr c) k, R, L => measuring (fun v => onDB (atCells {c} fun c => probe v * unpack L c)) fun v : V ⊕ V =>
      stepped out (k (v.elim id id)) (update R c (some (v.elim id id))) (insert c L)
  | .act m op k, R, L => .act m (fun i => onOwn (op i)) fun i => stepped out (k i) R L
  | .layer l f k, R, L => if f = query then .act 0 (fun _ => reflect L l) fun _ => .act 0 (fun _ => add l) fun _ =>
      .act 0 (fun _ => reflect L l) fun _ => stepped out k R L
    else .layer l (fun x => others (f x)) (stepped out k R L)
/-- The most comparisons of a pass at the inputs `xs z`, over the basis states `z` in `φ`. -/
def visit (xs : (dbRegs C V W K).Basis → List C) (φ : (dbRegs C V W K).Basis → ℂ) : ℕ :=
  (Finset.univ.filter (φ · ≠ 0)).sup fun z => Finset.univ.sup fun D' => (pass (xs z) (db z) D').2.2.2
/-- The price of an operation on `φ`: passes, cells and comparisons. The test for `L` is one more split. -/
inductive Price (φ : (dbRegs C V W K).Basis → ℂ) : (ι → Op C V W K) → ℕ × ℕ × ℕ → Prop
  | own (M : ι → Matrix (regs C V W K).Basis _ ℂ) : Price φ (fun o => onOwn (M o)) 0
  | reflect (L l) : Price φ (fun _ => reflect L l) (1, l.card, l.card + 2 * L.card + visit (inputs l) φ)
  | look (L c) (v : ι → V ⊕ V) : Price φ (fun o => onDB (atCells {c} fun c => probe (v o) * unpack L c))
      (1, 1, 1 + 2 * L.card + visit (fun _ => [c]) φ)
  | add (l) : Price φ (fun _ => add l) (1, l.card, visit (inputs l) φ)
/-- The price of `q` queries in `d` layers and `n` classical calls. -/
def price (q d n : ℕ) : ℕ × ℕ × ℕ :=
  (3 * d + n, 3 * q + n, (3 * d + n) * (3 * (q + n) + 2 * n) + (3 * q + n) * (Nat.clog 2 q + 3))
/-- On each branch from `φ` the prices add up to at most `w`. Only the last operation measures the whole database,
and classical code follows it. -/
def Costs : Tree (dbRegs C V W K) Q A β → ((dbRegs C V W K).Basis → ℂ) → ℕ × ℕ × ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, φ, w => ∀ b ∈ p.support, Costs (k b) φ w
  | .ask _ k, φ, w => ∀ r, Costs (k r) φ w
  | .act _ op k, φ, w => (∀ o, ∃ D r, op o = onDB (part (· = D)) ∧ k o = after r .ret) ∨
      ∃ x y, x + y ≤ w ∧ Price φ op x ∧ ∀ o, Costs (k o) (op o *ᵥ φ) y
  | .layer l _ k, φ, w => ∀ v, Costs k (shift l v φ) w
/-- On each branch at most `a` operations act on the database. -/
def Acts : Tree (Extract.regs S C Y) Q A β → ℕ → Prop
  | .ret _, _ => True
  | .draw p k, a => ∀ b ∈ p.support, Acts (k b) a
  | .ask _ k, a => ∀ r, Acts (k r) a
  | .act _ op k, a => ((∀ o, ∃ M, op o = onOwn M) ∧ ∀ o, Acts (k o) a) ∨ 0 < a ∧ ∀ o, Acts (k o) (a - 1)
  | .layer _ _ k, a => Acts k a
/-- At each operation on the run from `φ`, the first outcome has no weight. In `shorten` it is the failed test. -/
def Passes : Tree S Q A β → (S.Basis → ℂ) → Prop
  | .ret _, _ => True
  | .draw p k, φ => ∀ b ∈ p.support, Passes (k b) φ
  | .ask _ k, φ => ∀ r, Passes (k r) φ
  | .act _ op k, φ => op 0 *ᵥ φ = 0 ∧ ∀ o, Passes (k o) (op o *ᵥ φ)
  | .layer l _ k, φ => ∀ v, Passes k (shift l v φ)
variable (C V W K A α β) in
/-- **Runs.** The named program acts on the database at most `d + n + 1` times. Step by step it keeps its distribution, its
other layers and calls and its bound on entries, at the stated price. In both forms it runs on the short register, where no
test fails. -/
def Runs : Prop := ∀ (out : α → (C → Option V) → DB C V → β) (p : Program C V W K Q A α) ψ ok (q d n t e : ℕ),
  Spends ok p q d n t e → let s := q + n; let φ := empty ψ
  let B := named out p (fun _ => none) ∅; let B' := stepped out p (fun _ => none) ∅
  Acts B (d + n + 1) ∧ Same (B.shadow φ) (B'.shadow φ) ∧
  (∀ o h, Law.Calls (Sum.elim o fun _ => false) p.skel h → B'.Caps o ok t e h) ∧ Thin s B' φ ∧
  Costs B' φ (price q d n) ∧ Passes (shorten s B) (φ ∘ widen s) ∧
  Passes (shorten s B') (φ ∘ widen s) ∧ Same (B'.shadow φ) ((shorten s B').shadow (φ ∘ widen s))
/-- The tree is the short form of a tree whose price from `φ` is at most `w`, and no test fails on its run. -/
def Priced (s : ℕ) (w : ℕ × ℕ × ℕ) (φ : (dbRegs C V W K).Basis → ℂ) (T : Tree (shortRegs C V (regs C V W K) s) Q A β) : Prop :=
  ∃ B, T = shorten s B ∧ Costs B φ w ∧ Passes T (φ ∘ widen s)
variable (C V W K) in
/-- **Reductions keep the price:** code around a program, and keyed tables for its private oracles. -/
def Keeps : Prop := ∀ s w (φ : (dbRegs C V W K).Basis → ℂ) (I Q β : Type) (A : Q → Type),
  (∀ (t : I → Tree _ Q A β) (J G γ : Type) (RG : G → Type) (c : Code I A β J RG γ), (∀ i, Priced s w φ (t i)) →
    ∀ j, Priced s w φ ((Attacker.inside ⟨_, φ ∘ widen s, t⟩ c).tree j)) ∧
  ∀ (Z κ : Type) (E : Z → Type) (t : I → Tree _ (Q ⊕ Z) (Two A E) β) (ω : PMF κ) tab, (∀ i, Priced s w φ (t i)) →
    ∀ i, Priced s w φ ((Attacker.keyed ⟨_, φ ∘ widen s, t⟩ ω tab).tree i)
end Aggregate.Quantum.Steps
