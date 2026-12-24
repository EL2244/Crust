import Refine.NunatakCores.Statement.Profile
import Refine.SeedEngine.Statement.Build
import Rust.NunatakCores.Funs.Circuit
/-! # The binary circuits

Algorithm 1, step 4 of Algorithm 2 and step 6 of Algorithm 3 of specs/nunatak-cores.md, as scripts that call the gates of a program
under construction. A script fails where a gate fails, or where it names an item that its list lacks. -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine
open Refine.SeedEngine.Batch.Build (vec)

/-- A script on the state C. -/
abbrev Script (C α : Type) := StateT C Result α
/-- Item i of a list. -/
def item {C α : Type} (l : List α) (i : ℕ) : Script C α := fun c => match l[i]? with
  | some x => .ok (x, c)
  | none => .fail .panic

namespace Gate
variable {C B P : Type} (G : circuit.Gates C B P)
def ready (a : B) : Script C ℕ := fun c => do let r ← G.ready c a; .ok (r.val, c)
def xor (a b : B) : Script C B := (G.xor · a b)
def not (a : B) : Script C B := (G.not · a)
def and (a : B) (p : P) : Script C B := (G.and · a p)
def flip (a : B) (p : P) : Script C B := (G.flip · a p)
def keep (products : List (B × B)) (linear : Option B) : Script C B := (G.keep · (vec products) linear)

/-- Takes out the wire that stands first. Ties go by place in the list. -/
def first (column : List B) : Script C (B × List B) := do
  let rounds ← column.mapM (ready G)
  let i := rounds.idxOf (rounds.min?.getD 0)
  pure (← item column i, column.eraseIdx i)
/-- Step 1 of Algorithm 1 for one column and the next, in at most n turns. -/
def shrink : (n : ℕ) → (column next : List B) → Script C (List B × List B)
  | 0, column, next => pure (column, next)
  | n + 1, column, next => if column.length ≤ 1 then pure (column, next) else do
    let (x, column) ← first G column
    let (y, column) ← first G column
    if column.isEmpty then
      let carry ← keep G [(x, y)] none
      shrink n [← xor G x y] (next ++ [carry])
    else
      let (z, column) ← first G column
      let left ← xor G x z
      let carry ← keep G [(left, ← xor G y z)] (some z)
      shrink n (column ++ [← xor G left y]) (next ++ [carry])
/-- The sum of a column x₀, …, x_l, and the products x_j (x₀ + … + x_{j-1}). -/
def total (column : List B) : Script C (B × List (B × B)) := do
  column.tail.foldlM (init := (← item column 0, [])) fun s x => do pure (← xor G s.1 x, s.2 ++ [(x, s.1)])
/-- **Algorithm 1** on a column and one or more further ones. -/
def addFrom (column : List B) : List (List B) → Script C (List B)
  | [] => fun _ => .fail .panic
  | [last] => do
    let (digit, products) ← total G column
    let last ← if products.isEmpty then pure last else do pure (last ++ [← keep G products none])
    pure [digit, (← total G last).1]
  | next :: more :: rest => do
    let (column, next) ← shrink G column.length column next
    pure ((← item column 0) :: (← addFrom next (more :: rest)))
def add (columns : List (List B)) : Script C (List B) := addFrom G columns.head! columns.tail
/-- Column i lists digit i of each word of an addition. A subtracted word has each digit complemented. -/
def columns (words : List (List B)) (terms : List ℤ) : Script C (List (List B)) := do
  (List.range (← item words 0).length).mapM fun i => terms.mapM fun t => do
    let digit ← item (← item words t.natAbs) i
    if t < 0 then not G digit else pure digit
/-- The inner additions, then the lines. Line r takes the further bits more[r] in its last columns. -/
def lines (chain : Adds) (words : List (List B)) (more : List (List (List B))) : Script C (List (List B)) := do
  let words ← chain.inner.foldlM (init := words) fun words a => do pure (words ++ [← add G (← columns G words a)])
  chain.lines.zipIdx.mapM fun a => do
    let all ← columns G words a.1
    let further ← item more a.2
    let low := all.length - further.length
    add G (all.take low ++ List.zipWith (· ++ ·) (all.drop low) further)
/-- g_i and p_i of group i. -/
def group (y pairs : List B) (j : List P) (i : ℕ) : Script C (B × B) := do
  let (a, u) := (← item y (2 * i), ← item j (2 * i))
  if 2 * i + 1 < y.length then
    let (b, v) := (← item y (2 * i + 1), ← item j (2 * i + 1))
    let low ← and G a v
    let high ← and G b v
    let t ← xor G (← item pairs i) low
    let both ← and G t u
    let flipped ← flip G b v
    let g ← xor G both high
    pure (g, ← xor G t (← and G flipped u))
  else
    let g ← and G a u
    pure (g, ← flip G a u)
/-- **The carry** of step 6. -/
def carry (y pairs : List B) (j : List P) : Script C B := do
  (List.range ((y.length + 1) / 2)).foldlM (init := ← item y 0) fun out i => do
    let (g, p) ← group G y pairs j i
    if i = 0 then pure g else keep G [(p, out)] (some g)
end Gate

/-- The lists of a vector of vectors. -/
def lists {α : Type} (l : List (alloc.vec.Vec α)) : List (List α) := l.map (·.val)
/-- The count of all items. -/
def weight {α : Type} (l : List (List α)) : ℕ := (l.map List.length).sum

/-- **The calls of circuit.rs run the scripts**, for all gates, wherever a script returns. Lists are short, and no line has more further
columns than digits. -/
def RunsCircuits : Prop := Words64 → ∀ (C B P : Type) (G : circuit.Gates C B P) (c c' : C),
  (∀ (columns : alloc.vec.Vec (alloc.vec.Vec B)) out, weight (lists columns.val) < 2 ^ 32 → Gate.add G (lists columns.val) c = .ok (out, c') →
    circuit.add G c columns ⦃ r d => r.val = out ∧ d = c' ⦄) ∧
  (∀ chain a (words : alloc.vec.Vec (alloc.vec.Vec B)) (more : Slice (alloc.vec.Vec (alloc.vec.Vec B))) out, IsChain chain a →
    weight a.inner + weight a.lines + words.val.length < 2 ^ 16 → (∀ w ∈ words.val[0]?, w.val.length < 2 ^ 8 ∧
      ∀ m ∈ more.val, m.val.length ≤ w.val.length ∧ weight (lists m.val) < 2 ^ 16) →
    Gate.lines G a (lists words.val) (more.val.map (lists ·.val)) c = .ok (out, c') →
    circuit.lines G c chain words more ⦃ r d => lists r.val = out ∧ d = c' ⦄) ∧
  ∀ (y pairs : Slice B) (j : Slice P) out, y.val.length < 2 ^ 32 → Gate.carry G y.val pairs.val j.val c = .ok (out, c') →
    circuit.carry G c y pairs j ⦃ r d => r = out ∧ d = c' ⦄

/-! ## Values -/
abbrev Bit := ZMod 2
/-- The values v of wires and u of public vectors are true for the gates of a program. Good c says so for all gates in c. -/
structure Lawful {C B P : Type} (G : circuit.Gates C B P) (Good : C → Prop) (v : B → Bit) (u : P → Bit) : Prop where
  xor : ∀ c a b w c', G.xor c a b = .ok (w, c') → Good c' → Good c ∧ v w = v a + v b
  not : ∀ c a w c', G.not c a = .ok (w, c') → Good c' → Good c ∧ v w = 1 + v a
  and : ∀ c a p w c', G.and c a p = .ok (w, c') → Good c' → Good c ∧ v w = v a * u p
  flip : ∀ c a p w c', G.flip c a p = .ok (w, c') → Good c' → Good c ∧ v w = v a + u p
  keep : ∀ c l e w c', G.keep c l e = .ok (w, c') → Good c' → Good c ∧ v w = (l.val.map fun x => v x.1 * v x.2).sum + e.elim 0 v
/-- The number with these digits, lowest first, and the sum of all bits of some columns with their weights. -/
def numeral {B : Type} (v : B → Bit) (digits : List B) : ℕ := Nat.ofDigits 2 (digits.map fun x => (v x).val)
def summed {B : Type} (v : B → Bit) (columns : List (List B)) : ℕ := Nat.ofDigits 2 (columns.map fun l => (l.map fun x => (v x).val).sum)

/-- **The scripts add**, on short lists. On n columns, add gives the n digits of the sum modulo 2^n. On words of n digits, line r is the output of the
chain plus its further bits, modulo 2^n. On true products of pairs, carry is the carry out of y + j. -/
def Adding : Prop := ∀ (C B P : Type) (G : circuit.Gates C B P) Good v u, Lawful G Good v u → ∀ c c', Good c' →
  (∀ columns out, weight columns < 2 ^ 32 → Gate.add G columns c = .ok (out, c') →
    Good c ∧ out.length = columns.length ∧ numeral v out = summed v columns % 2 ^ columns.length) ∧
  (∀ (a : Adds) words more out n, weight a.inner + weight a.lines < 2 ^ 16 → n < 2 ^ 8 → (∀ w ∈ words, w.length = n) →
    (∀ m ∈ more, m.length ≤ n ∧ weight m < 2 ^ 16) → Gate.lines G a words more c = .ok (out, c') → Good c ∧ out.length = a.lines.length ∧ ∀ r < out.length, out[r]!.length = n ∧
      (numeral v out[r]! : ℤ) = (a.out (words.map (numeral v ·)) r + 2 ^ (n - more[r]!.length) * summed v more[r]!) % 2 ^ n) ∧
  ∀ (y pairs : List B) (j : List P) out, (∀ i a b x, y[2 * i]? = some a → y[2 * i + 1]? = some b → pairs[i]? = some x → v x = v a * v b) →
    Gate.carry G y pairs j c = .ok (out, c') → Good c ∧ (v out).val = (numeral v y + numeral u (j.take y.length)) / 2 ^ y.length

end Refine.NunatakCores
