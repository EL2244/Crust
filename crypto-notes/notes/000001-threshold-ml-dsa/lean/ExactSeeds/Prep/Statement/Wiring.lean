import ExactSeeds.Prep.Statement.Sized
/-! # Written programs on bits: wires, gates, adders and folds

A *wire* is a sum of bits. It names inputs and gates, and adds a constant. Both may read the public values, from a round on that the
wire states. A *gate* is a kept bit, with a list of products of two wires and one more wire. It stands in the round after the last
round that its wires need. A *program* gets the number of gates that are built, and returns a result and its new gates. So gates
are numbered in the order in which they are built. Each program below follows a form of `Statement.Lines`, with one gate for each
carry and each product. No step makes a choice among programs, and all definitions compile to code. -/
namespace ExactSeeds.Prep.Wiring
open Finset Function Lines
open scoped BigOperators

/-- The last round that the wire needs, its inputs and gates under the public values `v`, and its constant. -/
structure Wire (V A : Type) where
  ready : ℕ
  terms : V → Multiset (A ⊕ ℕ)
  const : V → Bit
abbrev Row (V A : Type) := ℕ → Wire V A
variable {V A α ι : Type}
instance : Zero (Wire V A) := ⟨0, 0, 0⟩
instance : One (Wire V A) := ⟨0, 0, 1⟩
instance : Add (Wire V A) := ⟨fun a b => ⟨max a.ready b.ready, a.terms + b.terms, a.const + b.const⟩⟩
instance : Inhabited (Wire V A) := ⟨0⟩
namespace Wire
/-- An input that enters in round `τ`. -/
def input (τ : ℕ) (a : A) : Wire V A := ⟨τ, fun _ => {.inl a}, 0⟩
def sum (s : Finset ι) (f : ι → Wire V A) : Wire V A := ⟨s.sup fun i => (f i).ready, ∑ i ∈ s, (f i).terms, ∑ i ∈ s, (f i).const⟩
/-- The wire, if a condition holds that is public after round `τ`, and else 0. -/
def when (τ : ℕ) (p : V → Prop) [DecidablePred p] (a : Wire V A) : Wire V A :=
  ⟨max τ a.ready, fun v => if p v then a.terms v else 0, fun v => if p v then a.const v else 0⟩
/-- The wire among the first `n` that an index names, which is public after round `τ`, and else 0. -/
def route (τ n : ℕ) (o : V → Option ℕ) (g : Row V A) : Wire V A :=
  ⟨max τ ((range n).sup fun l => (g l).ready), fun v => ((o v).filter (· < n)).elim 0 fun l => (g l).terms v,
    fun v => ((o v).filter (· < n)).elim 0 fun l => (g l).const v⟩
end Wire

structure Gate (V A : Type) where (prods : List (Wire V A × Wire V A)) (lin : Wire V A)
def Gate.round (g : Gate V A) : ℕ := (g.prods.map fun t => max t.1.ready t.2.ready).foldr max g.lin.ready + 1
/-- From the number of gates that are built, a result and the new gates. -/
def Build (V A α : Type) := ℕ → α × List (Gate V A)
instance : Monad (Build V A) where
  pure x := fun _ => (x, [])
  bind p f := fun n => let a := p n; let b := f a.1 (n + a.2.length); (b.1, a.2 ++ b.2)
/-- One new gate, and the wire that names it. -/
def gate (prods : List (Wire V A × Wire V A)) (lin : Wire V A := 0) : Build V A (Wire V A) := fun n =>
  (⟨Gate.round ⟨prods, lin⟩, fun _ => {.inr n}, 0⟩, [⟨prods, lin⟩])
def mul (a b : Wire V A) : Build V A (Wire V A) := gate [(a, b)]
/-- One gate for the sum of the first `n` products. -/
def dot (n : ℕ) (f g : Row V A) : Build V A (Wire V A) := gate ((List.range n).map fun i => (f i, g i))
/-- One program for each member of a list. -/
def each [Inhabited α] [DecidableEq ι] (f : ι → Build V A α) : List ι → Build V A (ι → α)
  | [] => pure default
  | i :: l => do
    let r ← each f l
    let x ← f i
    pure (update r i x)
/-- One program for each number under `n`. -/
def upTo [Inhabited α] (n : ℕ) (f : ℕ → Build V A α) : Build V A (ℕ → α) := each f (List.range n)

/-- The gates of a program that stand in the rounds up to `depth`. These are its nodes. -/
abbrev Node (l : List (Gate V A)) (depth : ℕ) := {i : Fin l.length // l[i].round ≤ depth}
/-- The coefficient of an input or node in a wire: the number of times that the wire names it, modulo 2. -/
def Wire.coef [DecidableEq A] {l : List (Gate V A)} {depth : ℕ} (w : Wire V A) (v : V) (y : A ⊕ Node l depth) : Bit :=
  ((w.terms v).count (y.map id fun i => i.1.1) : ℕ)

/-! ## Adders and products -/

/-- The first `n` wires, and zeros above. -/
def below (n : ℕ) (x : Row V A) : Row V A := fun i => if i < n then x i else 0
def fullCarry (a b c : Wire V A) : Build V A (Wire V A) := gate [(a + c, b + c)] c
/-- The carries into digits 0 to `n` of a ripple, and zeros above. -/
def carries (x y : Row V A) (c : Wire V A) : ℕ → Build V A (Row V A)
  | 0 => pure fun i => if i = 0 then c else 0
  | n + 1 => do
    let k ← carries x y c n
    let g ← fullCarry (x n) (y n) (k n)
    pure (update k (n + 1) g)
/-- The digits of a sum under `2 ^ (n + 1)`. -/
def adder (n : ℕ) (x y : Row V A) (c : Wire V A) : Build V A (Row V A) := do
  let k ← carries x y c n
  pure fun i => x i + y i + k i
/-- The product of the first `n` wires, one after the other. -/
def product (f : Row V A) : ℕ → Build V A (Wire V A)
  | 0 => pure 1
  | 1 => pure (f 0)
  | n + 2 => do mul (← product f (n + 1)) (f (n + 1))
/-- The bit that says that digits `m` to `m + n` agree. -/
def agrees (x : Row V A) (m n : ℕ) : Build V A (Wire V A) := product (fun i => 1 + x (m + i) + x (m + i + 1)) n

/-! ## Lines and folds -/

deriving instance DecidableEq for Chain
/-- The adders of a chain. Each stands before the adders under it. -/
def adderList : Chain ι → List (Chain ι)
  | .col _ => []
  | .add a b => .add a b :: (adderList a ++ adderList b)
  | .neg a | .two a => adderList a
/-- The digits of a chain on numbers of `w` bits, from the columns `v` and the digits `m` of its adders. -/
def digits (w : ℕ) (v : ι → Row V A) (m : Chain ι → Row V A) : Chain ι → Row V A
  | .col d => below w (v d)
  | .add a b => m (.add a b)
  | .neg a => below (a.most w).size fun i => 1 + digits w v m a i
  | .two a => fun i => if i = 0 then 0 else digits w v m a (i - 1)
/-- The adders of a list, from its end. -/
def adders [DecidableEq ι] (w : ℕ) (v : ι → Row V A) : List (Chain ι) → Build V A (Chain ι → Row V A)
  | [] => pure 0
  | .add a b :: l => do
    let m ← adders w v l
    let x ← adder (((a.add b).most w).size - 1) (digits w v m a) (digits w v m b) 0
    pure (update m (a.add b) x)
  | _ :: l => adders w v l
/-- The digits of the rows of a code. An adder that several rows share is built once. -/
def chains [DecidableEq ι] (rows : List (Chain ι)) (w : ℕ) (v : ι → Row V A) : Build V A (Chain ι → Row V A) := do
  pure (digits w v (← adders w v (rows.flatMap adderList).dedup))
/-- A bound on the number of terms in a digit of a chain. -/
def terms : Chain ι → ℕ | .col _ => 1 | .add a b => terms a + terms b + 1 | .neg a | .two a => terms a
/-- The fold modulo `q`: its digits 0 to 19, and digit 20. -/
def foldLarge (t : Row V A) : Build V A (Row V A × Wire V A) := do
  let y : Row V A := fun i => if i < 13 then 1 + t (23 + i) else t (23 + (i - 13))
  let k ← carries (below 23 t) y 0 20
  pure (fun i => below 23 t i + y i + k i, t 20 + k 20)
/-- The fold modulo `p`, by two ripples: `(2 Q + 1) + Q + 1`, and then `L` plus this sum plus 1. -/
def foldSmall (x : Row V A) : Build V A (Row V A) := do
  let s ← adder 5 (fun i => if i = 0 then 1 else x (10 + (i - 1))) (fun i => x (10 + i)) 1
  adder 10 (below 10 x) s 1

/-! ## The rounding -/

structure Mid (V A : Type) where (H0 eq σ t0 β : Wire V A) (l : Row V A)
/-- Steps 1 and 2, as in `Lines.firstSteps`. -/
def firstSteps (k : ℕ) (t : Row V A) : Build V A (Mid V A) := do
  let c ← carries (fun i => t (13 + i)) (fun i => t (23 + i)) 0 k
  let H : Row V A := fun i => t (13 + i) + t (23 + i) + c i
  let u : Row V A := fun i => t (13 + k + i)
  let t0 ← mul (c k) (← product u (9 - k + 1))
  let Q : Row V A := fun i => if i < k then 1 + t (23 + i) else 1
  let c' ← carries t Q (1 + t0) 13
  let a ← agrees u 1 (8 - k)
  let b ← agrees H 1 (k - 2)
  let p ← mul (u 0) (c k)
  let d ← gate [(1 + u (9 - k) + u 0, 1 + u 0 + c k), (H (k - 1), 1 + c k + u (9 - k) + u 0 + p)]
  let eq ← mul (← mul a b) d
  pure ⟨H 0, eq, H (k - 1), t0, 1 + c' 13, fun i => t i + Q i + c' i⟩
/-- The borrows 0 to `n` of step 4. -/
def borrows (l : Row V A) (z : Wire V A) : ℕ → Build V A (Row V A)
  | 0 => pure fun _ => z
  | n + 1 => do
    let k ← borrows l z n
    pure (update k (n + 1) (← mul (k n) (1 + l n)))
/-- The flag, the payload and the digits of `w₁` at one place. -/
structure Spot (V A : Type) where (flag : Wire V A) (pay w1 : Row V A)
instance : Inhabited (Spot V A) := ⟨0, 0, 0⟩
/-- Steps 3 and 4, as in `Lines.Mid`. -/
def lastSteps (x : Mid V A) : Build V A (Spot V A) := do
  let j ← mul x.σ (x.H0 + x.β)
  let g ← gate [(x.H0, x.β), (x.t0, 1 + x.H0 + x.β)]
  let flag ← mul x.eq (1 + x.H0 + g + j)
  let b ← borrows x.l (← mul flag j) 4
  pure ⟨flag, fun i => if i < 9 then x.l (4 + i) else if i = 9 then b 4 else if i = 10 then x.σ + j else 0, fun i => x.l i + b i⟩
def rounding (k : ℕ) (t : Row V A) : Build V A (Spot V A) := do lastSteps (← firstSteps k t)
end ExactSeeds.Prep.Wiring
