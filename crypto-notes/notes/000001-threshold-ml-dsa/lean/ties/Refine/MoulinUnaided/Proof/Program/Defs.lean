import Refine.MoulinUnaided.Proof.CoreField
import Moulin.Statement.Nonce
/-! # What a program means

Each wire of a program denotes a function of the base values: the slots of ciphertexts and pairs, and the constant 1.
The opened values are read from one fixed sequence vals, of which the values that have returned are a prefix. So a wire
that still waits has a meaning already. -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset

deriving instance Inhabited for program.Wires, program.Term, program.Source, program.Factor, program.Input, program.Kind,
  program.Node
instance : Inhabited program.outside.Outside := ⟨⟨default, default, fun _ => fail .panic, fun _ => fail .panic⟩⟩

/-- A value, as a function of the base values. -/
abbrev Val := (ℕ → Fp) → Fp
/-- Base value number w. -/
def cell (w : ℕ) : Val := fun σ => σ w
def fp (x : U64) : Fp := x.val
/-- All opened values of a run, and this party's shares of the base values. -/
structure Run where (vals σ : ℕ → Fp)

/-! ## Maps -/
/-- The matrix of a map. -/
def mat : maps.Map → ℕ → ℕ → Fp
  | .Ntt, i, j => if i / 256 = j / 256 then psi ^ ((2 * (i % 256) + 1) * (j % 256)) else 0
  | .InverseNtt, i, j => if i / 256 = j / 256 then (256 : Fp)⁻¹ * psi⁻¹ ^ ((2 * (j % 256) + 1) * (i % 256)) else 0
  | .Hadamard, i, j => (paley (i / 256) (j / 256) * if ones (i % 256 &&& j % 256) 8 % 2 = 0 then 1 else -1 : ℤ)
  | .OneHot, i, j => if i &&& j = i then (-1) ^ ones (j - i) 7 else 0
/-- The lengths on which a map acts. -/
def Fits : maps.Map → ℕ → Prop
  | .Ntt, n | .InverseNtt, n => 256 ∣ n
  | .Hadamard, n => n = 11264
  | .OneHot, n => n = 128

/-- The words l hold the first n values of x. -/
def Fps (l : List U64) (n : ℕ) (x : ℕ → Fp) : Prop := l.length = n ∧ ∀ i < n, Word l[i]! (x i)
/-- A map that a design supplies takes n values to len values by the matrix M, and weights back by its transpose. -/
structure Acts (m : program.outside.supplied.Supplied) (n len : ℕ) (M : ℕ → ℕ → Fp) : Prop where
  shares : ∀ (x : Slice U64) f, Fps x.val n f →
    m.onShares x ⦃ r => Fps (alloc.vec.Vec.val r) len fun i => ∑ j ∈ range n, M i j * f j ⦄
  weights : ∀ (y : Slice U64) g, Fps y.val len g → m.onWeights y ⦃ r => Fps r.val n fun j => ∑ i ∈ range len, M i j * g i ⦄
/-- Its matrix. -/
def matOf (m : program.outside.supplied.Supplied) (n len : ℕ) : ℕ → ℕ → Fp := Classical.epsilon (Acts m n len)

/-! ## Layouts -/
/-- The layout holds cts ciphertexts, these pairs, and these opened places of pairs, rising. -/
structure LayoutIs (L : layout.Layout) (cts : ℕ) (pairs : List (ℕ × ℕ)) (shown : List ℕ) : Prop where
  cts_eq : L.ciphertexts.val = cts
  small : cts ≤ 656 ∧ pairs.length ≤ 728
  pairs_eq : L.pairs.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = pairs
  inside : ∀ x ∈ pairs, x.1 ≤ x.2 ∧ x.2 < cts
  index_len : L.index.val.length = cts * cts
  index : ∀ p a b, pairs[p]? = some (a, b) → L.index.val[cts * a + b]!.val = p ∧ L.index.val[cts * b + a]!.val = p
  ranges : (L.shown.val.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)) = shown
  rising : shown.Pairwise (· < ·)
  nonempty : ∀ r ∈ L.shown.val, r.start.val < r.end.val ∧ r.start.val / 16384 = (r.end.val - 1) / 16384 ∧
    16384 * cts ≤ r.start.val ∧ r.end.val ≤ 16384 * (cts + pairs.length)
  before : nats L.before.val = (List.range (L.shown.val.length + 1)).map fun r =>
    ((L.shown.val.take r).map fun x => x.end.val - x.start.val).sum
  first : nats L.first.val = (List.range (pairs.length + 1)).map fun p =>
    L.shown.val.countP fun r => r.start.val < 16384 * (cts + p)
/-- Pair number p joins the ciphertexts of the places a and b, which lie at one slot. -/
def Joins (pairs : List (ℕ × ℕ)) (p a b : ℕ) : Prop :=
  a % 16384 = b % 16384 ∧ (pairs[p]? = some (a / 16384, b / 16384) ∨ pairs[p]? = some (b / 16384, a / 16384))

/-! ## Wires, factors and nodes -/
variable (R : Run) (p : program.Program)
/-- The wire of the constant 1. The slots come before it. -/
def oneAt : ℕ := 16384 * (p.layout.ciphertexts.val + p.layout.pairs.val.length)
def wireAt (ws : program.Wires) (i : ℕ) : ℕ :=
  if ws.listed.val = 0 then ws.at.val + ws.step.val * i else p.lists.val[ws.at.val + i]!.val
def source : program.Source → ℕ → Fp
  | .Nothing _ _, _ => 1
  | .Opened first step, i => R.vals (first.val + step.val * i)
  | .Stored first _, i => fp p.stored.val[first.val + i]!
def lane (f : program.Factor) (i : ℕ) : Fp := fp f.scale * source R p f.first i * source R p f.second i
/-- Output i of a node, on the values d of earlier wires. -/
def output (d : ℕ → Val) (n : program.Node) (i : ℕ) : Val := match n.kind with
  | .Terms => ∑ j ∈ range n.count.val, let t := p.terms.val[n.first.val + j]!; fp t.factor • d t.wire.val
  | .Lanes => ∑ j ∈ range n.count.val, let x := p.inputs.val[n.first.val + j]!; lane R p x.factor i • d (wireAt p x.wires i)
  | .Mapped m => ∑ j ∈ range n.len.val, mat m i j • d (wireAt p p.inputs.val[n.first.val]!.wires j)
open Classical in
/-- What supplied maps add to it. -/
def supplied (d : ℕ → Val) (n : program.Node) (i : ℕ) : Val := (p.outside.val.map fun o =>
  if p.nodes.val[o.node.val]! = n then
    ∑ j ∈ range o.input.len.val, matOf o.map o.input.len.val n.len.val i j • d (wireAt p o.input j) else 0).sum
/-- The values of all wires after these nodes. -/
def after (nodes : List program.Node) : ℕ → Val := nodes.foldl (fun d n w => if n.out.val ≤ w ∧ w < n.out.val + n.len.val
  then output R p d n (w - n.out.val) + supplied p d n (w - n.out.val) else d w) cell
/-- The value of each wire. -/
def den : ℕ → Val := after R p p.nodes.val
/-- The wire does not wait for the next return. -/
def Rdy (w : ℕ) : Prop := ∀ k ∈ p.waiting.val, let n := p.nodes.val[k.val]!; ¬ (n.out.val ≤ w ∧ w < n.out.val + n.len.val)
/-- All values that open, in order. -/
def opens : List Val := p.opening.val.flatMap fun ws => (List.range ws.len.val).map fun i => den R p (wireAt p ws i)
/-- The slot has masked an opened value. -/
def Used (s : ℕ) : Prop := p.used.val[s / 64]!.val.testBit (s % 64)
/-- One bound for all counts that the program keeps in 32 bits. -/
def size : ℕ := p.wires.val + p.nodes.val.length + p.terms.val.length + p.inputs.val.length + p.lists.val.length +
  p.greatest.val.length + p.stored.val.length + p.opening.val.length + p.count.val + p.outside.val.length

/-! ## The invariant -/
/-- The vector reads wires below b. -/
structure Under (b : ℕ) (ws : program.Wires) : Prop where
  below : ∀ i < ws.len.val, wireAt p ws i < b
  run : ws.listed.val = 0 → ws.step.val ≤ 2 ∧ ws.at.val + ws.step.val * ws.len.val ≤ b + 2
  listed : ws.listed.val ≠ 0 → ws.listed.val ≤ p.greatest.val.length ∧ ws.at.val + ws.len.val ≤ p.lists.val.length ∧
    ∀ i < ws.len.val, wireAt p ws i ≤ p.greatest.val[ws.listed.val - 1]!.val
  one : ws.listed.val ≠ 0 → ws.step.val = 1
abbrev Valid (ws : program.Wires) : Prop := Under p p.wires.val ws
/-- The source reads, in len lanes, opened values below n and stored numbers. -/
def SourceOk (n len : ℕ) : program.Source → Prop
  | .Nothing _ _ => True
  | .Opened first step => 0 < len → first.val + step.val * (len - 1) < n
  | .Stored first _ => first.val + len ≤ p.stored.val.length
def FactorOk (n len : ℕ) (f : program.Factor) : Prop :=
  f.scale.val < Moulin.P ∧ SourceOk p n len f.first ∧ SourceOk p n len f.second
def NodeOk (n : program.Node) : Prop := match n.kind with
  | .Terms => n.len.val = 1 ∧ n.first.val + n.count.val ≤ p.terms.val.length ∧ ∀ j < n.count.val,
      let t := p.terms.val[n.first.val + j]!; t.wire.val < n.out.val ∧ t.factor.val < Moulin.P
  | .Lanes => n.first.val + n.count.val ≤ p.inputs.val.length ∧ ∀ j < n.count.val,
      let x := p.inputs.val[n.first.val + j]!
      x.wires.len = n.len ∧ Under p n.out.val x.wires ∧ FactorOk p p.count.val n.len.val x.factor
  | .Mapped m => n.first.val < p.inputs.val.length ∧ Fits m n.len.val ∧
      let x := p.inputs.val[n.first.val]!
      x.wires.len = n.len ∧ Under p n.out.val x.wires ∧ x.factor = ⟨1#u64, .Nothing 0#u32 0#u32, .Nothing 0#u32 0#u32⟩
/-- A supplied map serves a node with no inputs of its own, which does not wait. -/
structure OutOk (o : program.outside.Outside) : Prop where
  node : o.node.val < p.nodes.val.length
  bare : p.nodes.val[o.node.val]!.kind = .Lanes ∧ p.nodes.val[o.node.val]!.count.val = 0
  input : Under p p.nodes.val[o.node.val]!.out.val o.input
  acts : ∃ M, Acts o.map o.input.len.val p.nodes.val[o.node.val]!.len.val M
  ready : ∀ k ∈ p.waiting.val, k.val ≠ o.node.val
/-- The program is well formed, and the values that have returned begin the run's sequence. -/
structure Formed : Prop where
  small : p.layout.ciphertexts.val ≤ 656 ∧ p.layout.pairs.val.length ≤ 728 ∧ size p < 2 ^ 31
  outs : ∀ k < p.nodes.val.length, p.nodes.val[k]!.out.val = oneAt p + 1 + ((p.nodes.val.take k).map (·.len.val)).sum
  wires : p.wires.val = oneAt p + 1 + (p.nodes.val.map (·.len.val)).sum
  nodes : ∀ n ∈ p.nodes.val, NodeOk p n
  stored : ∀ x ∈ p.stored.val, x.val < Moulin.P
  values : ∀ i < p.values.val.length, Word p.values.val[i]! (R.vals i)
  opening : ∀ ws ∈ p.opening.val, Valid p ws ∧ ∀ i < ws.len.val, Rdy p (wireAt p ws i)
  count : p.count.val = (p.opening.val.map (·.len.val)).sum
  returned : p.returned.val ≤ p.opening.val.length ∧
    p.values.val.length = ((p.opening.val.take p.returned.val).map (·.len.val)).sum
  waiting : (nats p.waiting.val).Pairwise (· < ·) ∧ ∀ k ∈ p.waiting.val,
    k.val < p.nodes.val.length ∧ 0 < p.nodes.val[k.val]!.len.val
  floor : p.floor.val = match p.waiting.val with | [] => Usize.max | k :: _ => p.nodes.val[k.val]!.out.val
  used : p.used.val.length = 256 * p.layout.ciphertexts.val
  outside : ∀ o ∈ p.outside.val, OutOk p o
/-- A party holds its share of each wire that does not wait. The coordinator reads each share as 0. -/
def Shares : Prop := if p.holds_shares then p.shares.val.length = p.wires.val ∧ ∀ w < p.wires.val,
    (Rdy p w → Word p.shares.val[w]! (den R p w R.σ)) ∧ (¬ Rdy p w → p.shares.val[w]!.val = 0)
  else R.σ = 0
structure Good : Prop extends Formed R p where
  shares : Shares R p

/-! ## Growth -/
/-- p' comes after p: all that p holds keeps its meaning. -/
structure Later (p' : program.Program) : Prop where
  layout : p'.layout = p.layout
  holds : p'.holds_shares = p.holds_shares
  wires : p.wires.val ≤ p'.wires.val
  den : ∀ w < p.wires.val, den R p' w = den R p w
  rdy : ∀ w < p.wires.val, Rdy p w → Rdy p' w
  lists : p.lists.val <+: p'.lists.val
  greatest : p.greatest.val <+: p'.greatest.val
  stored : p.stored.val <+: p'.stored.val
  count : p.count.val ≤ p'.count.val
  values : p.values.val <+: p'.values.val
/-- A step inside a round: it costs c at most, opens new, and uses these masks at most. -/
structure Step (p' : program.Program) (c : ℕ) (new : List Val) (masks : Set ℕ) : Prop extends Later R p p' where
  good : Good R p'
  same : p'.values = p.values
  opens : opens R p' = opens R p ++ new
  used : ∀ s, Used p' s → Used p s ∨ s ∈ masks
  size : size p' ≤ size p + c
/-- A step that opens nothing. -/
abbrev Quiet (p' : program.Program) (c : ℕ) : Prop := Step R p p' c [] ∅

/-! ## What vectors hold -/
/-- The vector has n wires, which denote X. -/
structure Has (ws : program.Wires) (n : ℕ) (X : ℕ → Val) : Prop where
  valid : Valid p ws
  len : ws.len.val = n
  den : ∀ i < n, den R p (wireAt p ws i) = X i
/-- No wire of the vector waits. -/
def Rdys (ws : program.Wires) : Prop := ∀ i < ws.len.val, Rdy p (wireAt p ws i)
/-- The vector has the n wires a. -/
structure At (ws : program.Wires) (n : ℕ) (a : ℕ → ℕ) : Prop where
  valid : Valid p ws
  len : ws.len.val = n
  wire : ∀ i < n, wireAt p ws i = a i
/-- One wire denotes x. -/
def Is (w : U32) (x : Val) : Prop := w.val < p.wires.val ∧ den R p w.val = x
/-- The store holds the n numbers x from s on. -/
def Holds (s : U32) (n : ℕ) (x : ℕ → Fp) : Prop :=
  s.val + n ≤ p.stored.val.length ∧ ∀ i < n, fp p.stored.val[s.val + i]! = x i
/-- The constant 1. -/
def unit : Val := cell (oneAt p)
end Refine.MoulinUnaided.Prog
