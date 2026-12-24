import Refine.Serac.Statement.Cells
import Refine.NunatakCores.Statement.Circuit
import MoulinCores.Statement.Circuits
import Rust.Serac.Funs.Tables
/-! # Tables and the circuits that draw from them

Algorithm 1 and steps 4 to 6 of Algorithm 3 of specs/serac.md, as scripts that call the gates of a program under
construction. On true values the scripts give the wires that MoulinCores.Circuits writes, and the tables draw its masses. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Script item Lawful Bit Gate.xor Gate.and Gate.flip Gate.keep Gate.add)
open Refine.SeedEngine.Batch.Build (vec)
open _root_.MoulinCores (Scale magnitudes digitMasses topMasses)
open _root_.MoulinCores.Circuits (Table bitAt coinBit topSix)

/-! ## Tables -/
/-- Thresholds and aliases. -/
abbrev Cell := ℕ × ℕ
def cellsOf (l : List (U64 × U8)) : List Cell := l.map fun x => (x.1.val, x.2.val)
/-- The table of the nonce, and for the scale k those of the digits and the threshold of the top bit. -/
def nonceCells : List Cell := cellsOf tables.data.NONCE.val
def rowOf (k : ℕ) : ℕ := [320, 384, 480].idxOf k
def digitCells (k g : ℕ) : List Cell := cellsOf ((tables.data.DIGITS.val[rowOf k]!).val[g]!).val
def topCell (k : ℕ) : ℕ := (nats tables.data.TOP.val)[rowOf k]!
/-- Cells as a table of the model. -/
def tableOf (n t : ℕ) (l : List Cell) : Table n t := ⟨fun j => .ofNat _ l[j.val]!.1, fun j => .ofNat _ l[j.val]!.2⟩
/-- Bit k of the values, as a sum of products of the index bits. -/
def column (values : List ℕ) (k : ℕ) : ℕ := normal (Nat.log 2 values.length) (Nat.ofDigits 2 (values.map fun x => x / 2 ^ k % 2))
/-- The bits that a names, and its lowest 1, 2 or 4 bits, the most that lie under their count. -/
def ones (a : ℕ) : List ℕ := (List.range 6).filter a.testBit
def lowest (a : ℕ) : ℕ := (((ones a).take (if (ones a).length ≤ 2 then 1 else if (ones a).length ≤ 4 then 2 else 4)).map (2 ^ ·)).sum

/-! ## Scripts -/
namespace Draw
variable {C B P : Type}
/-- Step 1 of Algorithm 1. Entry a is the product of the bits that a names, and entry 0 is not read. -/
def products (G : nunatak_cores.circuit.Gates C B P) (bits : List B) : Script C (List B) := do
  (List.range' 1 (2 ^ bits.length - 1)).foldlM (init := [← item bits 0]) fun out a => do
    let next ← (if (ones a).length = 1 then item bits (ones a)[0]!
      else do Gate.keep G [(← item out (lowest a), ← item out (a - lowest a))] none)
    pure (out ++ [next])
variable (S : tables.Sums C B P)
abbrev gates := S.nunatak_corescircuitGatesInst
/-- The sum that a form names, with further terms, or none if only the constant is left. -/
def terms (all : List B) (form : ℕ) (further : List B) : Script C (Option B) :=
  let parts := further ++ (all.zipIdx.filter fun x => 0 < x.2 ∧ form.testBit x.2).map (·.1)
  if parts.isEmpty then pure none else some <$> (S.sum · (vec parts).slice (form.testBit 0))
def some' {α : Type} (o : Option α) : Script C α := item o.toList 0
/-- Step 2. -/
def below (cells : List Cell) (all fair : List B) : Script C B := do
  some' (← fair.zipIdx.foldlM (init := none) fun carry y =>
    let form := column (cells.map (·.1)) y.2
    match carry with
    | some x => do
      let left ← Gate.xor (gates S) y.1 x
      some <$> Gate.keep (gates S) [(left, (← terms S all form [x]).getD x)] (some x)
    | none => do
      match ← terms S all form [] with
      | some t => some <$> Gate.keep (gates S) [(y.1, t)] none
      | none => pure (if form = 1 then some y.1 else none))
/-- Step 3: for each bit of the value, plus the further terms, a product and a linear part. -/
def choice (cells : List Cell) (all : List B) (keep : B) (further : List B) : Script C (List (B × B × Option B)) :=
  (List.range (Nat.log 2 cells.length)).mapM fun i => do
    let form := column (cells.map (·.2)) i
    let both ← some' (← terms S all (form ^^^ 2 ^ 2 ^ i) [])
    pure (keep, both, ← terms S all form further)
/-- Algorithm 1 on n index bits and the fair bits after them. -/
def draw (cells : List Cell) (n : ℕ) (bits further : List B) : Script C (List (B × B × Option B)) := do
  let all ← products (gates S) (bits.take n)
  choice S cells all (← below S cells all (bits.drop n)) further
/-- Step 4 of Algorithm 3: the 41 bits of E. -/
def coin (k : ℕ) (fair : List B) : Script C (List B) := do
  let digits ← (List.range 10).mapM fun g => do
    (← draw S (digitCells k g) 4 ((fair.drop (51 * g)).take 51) []).mapM fun x => Gate.keep (gates S) [(x.1, x.2.1)] x.2.2
  let top ← below S [(topCell k, 0)] [] (fair.drop 510)
  let high ← (digits.flatten.drop 29).mapM fun x => Gate.keep (gates S) [(x, top)] (some x)
  pure (digits.flatten.take 29 ++ high ++ [top])
/-- Steps 5 and 6. -/
def cells (e : List P) (β E : List B) : Script C (List B) := do
  let first := [← Gate.flip (gates S) (← item β 0) (← item e 0), ← item E 0]
  let start ← Gate.and (gates S) (← item β 0) (← item e 0)
  let all ← (List.range' 1 40).foldlM (init := ([first], start)) fun a i => do
    let both ← Gate.xor (gates S) (← item β i) a.2
    let next := [← Gate.flip (gates S) both (← item e i), ← item E i]
    let carry ← (if i < 40 then do Gate.keep (gates S) [(← item β i, a.2)] (some (← Gate.and (gates S) both (← item e i))) else pure a.2)
    pure (a.1 ++ [next], carry)
  products (gates S) ((← Gate.add (gates S) all.1).drop 35)
end Draw

/-! ## Claims -/
/-- **The calls run the scripts**, for all gates, wherever a script returns. A copy of a name is the name, products takes at most 6 bits, a table has 1, 16 or
32 cells, below and choice take lists of at most 64 wires, and coin takes one of the three scales and 557 bits. -/
def RunsTables : Prop := Words64 → ∀ (C B P : Type) (S : tables.Sums C B P) (c c' : C),
  (∀ x, (Draw.gates S).coremarkerCopyInst.cloneInst.clone x = .ok x) →
  (∀ (bits : Slice B) out, bits.val.length ≤ 6 → Draw.products (Draw.gates S) bits.val c = .ok (out, c') →
    tables.products (Draw.gates S) c bits ⦃ r d => r.val = out ∧ d = c' ⦄) ∧
  (∀ (cells : Slice (U64 × U8)) (all more : Slice B), cells.val.length ∈ [1, 16, 32] → all.val.length ≤ 64 → more.val.length ≤ 64 →
    (∀ out, Draw.below S (cellsOf cells.val) all.val more.val c = .ok (out, c') → tables.below S c cells all more ⦃ r d => r = out ∧ d = c' ⦄) ∧
    ∀ keep out, Draw.choice S (cellsOf cells.val) all.val keep more.val c = .ok (out, c') →
      tables.choice S c cells all keep more ⦃ r d => r.val = out ∧ d = c' ⦄) ∧
  (∀ (k : Usize) (fair : Slice B) out, Scale k.val → fair.val.length = 557 → Draw.coin S k.val fair.val c = .ok (out, c') →
    kits.coin S c k fair ⦃ r d => r.val = out ∧ d = c' ⦄) ∧
  ∀ (e : Slice P) (β E : Slice B) out, Draw.cells S e.val β.val E.val c = .ok (out, c') → kits.cells S c e β E ⦃ r d => r.val = out ∧ d = c' ⦄

/-- The values v and u are true for the gates, and for sums too. -/
structure Summing {C B P : Type} (S : tables.Sums C B P) (Good : C → Prop) (v : B → Bit) (u : P → Bit) : Prop
    extends Lawful (Draw.gates S) Good v u where
  sum : ∀ c l one w c', S.sum c l one = .ok (w, c') → Good c' → Good c ∧ v w = (l.val.map v).sum + one.toNat
/-- The index bits from place a on, and the complements of the fair bits after them. -/
def pickAt (y : ℕ → Bit) (n t a : ℕ) : MoulinCores.Circuits.Pick n t := (fun i => y (a + i), fun i => 1 + y (a + n + i))
/-- The sources of a coin. -/
def coinOf (y : ℕ → Bit) : MoulinCores.Circuits.CoinSources := (fun g => pickAt y 4 47 (51 * g), fun i => 1 + y (510 + i))

/-- **The scripts give the wires of the model.** On 65 bits and the sign s, form i is the chosen bit plus s. On 557 bits, the coin has the bits
of E, and with the bits of e and the β_i entry a is the product of those among the top six bits of o that a names. -/
def DrawsTrue : Prop := ∀ (C B P : Type) (S : tables.Sums C B P) Good v u, Summing S Good v u → ∀ c c', Good c' → ∀ fair : List B,
  let y i := (fair.map v)[i]!
  (∀ s out, fair.length = 65 → Draw.draw S nonceCells 5 fair [s] c = .ok (out, c') → Good c ∧ out.length = 5 ∧ ∀ i : Fin 5, ∀ x ∈ out[i.val]?,
    v x.1 * v x.2.1 + x.2.2.elim 0 v = (tableOf 31 60 nonceCells).chosen (pickAt y 5 60 0) i + v s) ∧
  ∀ k, Scale k → fair.length = 557 → let D (g : Fin 10) := tableOf 15 47 (digitCells k g)
    (∀ out, Draw.coin S k fair c = .ok (out, c') → Good c ∧ out.map v = (List.range 41).map (coinBit k D (coinOf y))) ∧
    ∀ e (shown : List P) (β E : List B) out, shown.map u = (List.range 41).map (bitAt e) → β.length = 41 →
      E.map v = (List.range 41).map (coinBit k D (coinOf y)) → Draw.cells S shown β E c = .ok (out, c') → Good c ∧ out.length = 64 ∧
      ∀ a, 0 < a → ∀ x ∈ out[a]?, v x = ∏ i : Fin 6 with a.testBit i, topSix k D e (fun i => (β.map v)[i.val]!, coinOf y) i

/-- **The tables draw the masses of the model.** Thresholds and aliases lie in range. -/
def TablesDraw : Prop :=
  ((tableOf 31 60 nonceCells).Draws magnitudes ∧ nonceCells.length = 32 ∧ ∀ x ∈ nonceCells, x.1 < 2 ^ 60 ∧ x.2 < 32) ∧
  ∀ k, Scale k → topCell k = topMasses k 1 ∧ ∀ g : Fin 10, (tableOf 15 47 (digitCells k g)).Draws (digitMasses k g) ∧
    (digitCells k g).length = 16 ∧ ∀ x ∈ digitCells k g, x.1 < 2 ^ 47 ∧ x.2 < 16

end Refine.Serac
