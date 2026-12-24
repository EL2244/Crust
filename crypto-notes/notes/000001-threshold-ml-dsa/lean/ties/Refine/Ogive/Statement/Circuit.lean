import Refine.Ogive.Statement.State
/-! # The circuit of a kit and its wires (section 7)

The program is built step by step in the order of specs/ogive.md, and a wire is named by the number of the step that makes it. Wire 0
is the constant 1. Sums need no message, so that file leaves their places free, and here they stand where the code makes them. -/
namespace Refine.Ogive
open Common

/-- A random wire with its number, the constant 1, the piece of one group, a sum, or a gate with its products. -/
inductive Op | rand (f : ℕ) | one | only (x g : ℕ) | sum (x : List ℕ) | dot (x : List (ℕ × ℕ)) deriving DecidableEq
instance : Inhabited Op := ⟨.one⟩
/-- The steps with their layers, the number of random wires, and the wires of the gates, the masks and the verdict bits. -/
structure Program where (ops : List Op) (layer : List ℕ) (rands : ℕ) (gates masks verdicts : List ℕ) deriving DecidableEq

/-! ## The lists thr and alias -/
/-- The integers n_i of specs/ogive.md, rounded down, at g = 3 and at g = 4. -/
def masses (g : ℕ) : List ℕ :=
  if g = 3 then [0x153f391822dbc6d12fd28, 0x137bca1d0686ce3a9686e, 0x11ddd2b981969016fb7bb, 0x106236dd5b287658e4ad4,
    0xf061c8a488d2b9a3cc00, 0xdc6e65823988f7ad6105, 0xca22e6da32cd2884ac8c, 0xb95c1e3ea8bd6e6fbe46]
  else [0x15b505d5b6f267a708c5e, 0x14c96c5a8ec525fb56df2, 0x13e7cff7651eb03b93a9c, 0x130fc442a7eeec3999641,
    0x1240e16b6e31d420aee21, 0x117ac40794fb4c0d48156, 0x10bd0ce3f9f5483d2b536, 0x100760d6bc5ba4749e072, 0xf5968936e7a337c1ff9c,
    0xeb2d08122a023b859865, 0xe1348923f604e78f858c, 0xd7a841e07d0d07cb3c7f, 0xce839bbc54dcc726dac9, 0xc5c231f810bd89e27e4e,
    0xbd5fcf83c86b7a46c360, 0xb5586cf9890f6298b92b]
/-- The integers are those of the formula. -/
def Massed : Prop := ∀ g ∈ [3, 4], ∀ i : ℕ, i < 2 ^ g →
  (masses g)[i]! = ⌊(2 : ℝ) ^ (81 + g) * 2 ^ (-i / 2 ^ g : ℝ) * (1 - 2 ^ (-1 / 2 ^ g : ℝ))⌋₊
/-- The rule Table. While an index with a mass under 2^80 is left, the last one takes its mass as threshold and the last large
index as alias, which gives up what the small one lacks. Lists of indexes stand with the last one first. -/
def settleAlias : ℕ → (n thr other small large : List ℕ) → List ℕ × List ℕ
  | k + 1, n, thr, other, s :: small, big :: large =>
    let left := n[big]! - (2 ^ 80 - n[s]!)
    settleAlias k (n.set big left) (thr.set s n[s]!) (other.set s big) (if left < 2 ^ 80 then big :: small else small)
      (if left < 2 ^ 80 then large else big :: large)
  | _, _, thr, other, _, _ => (thr, other)
def aliasTable (g : ℕ) : List ℕ × List ℕ :=
  let n := (masses g).modify 0 (· + (2 ^ (80 + g) - (masses g).sum))
  let all := (List.range n.length).reverse
  settleAlias n.length n (n.map fun _ => 0) all.reverse (all.filter (n[·]! < 2 ^ 80)) (all.filter (2 ^ 80 ≤ n[·]!))

/-! ## The program -/
abbrev Make := StateM Program
namespace Make
def wire (op : Op) (layer : ℕ) : Make ℕ := fun c => (c.ops.length, { c with ops := c.ops ++ [op], layer := c.layer ++ [layer] })
/-- The largest layer among the wires x. -/
def top (x : List ℕ) : Make ℕ := fun c => ((x.map (c.layer[·]!)).foldl max 0, c)
def rand : Make ℕ := fun c => wire (.rand c.rands) 0 { c with rands := c.rands + 1 }
def sum (x : List ℕ) : Make ℕ := do wire (.sum x) (← top x)
def dot (x : List (ℕ × ℕ)) : Make ℕ := do
  let w ← wire (.dot x) ((← top (x.flatMap fun y => [y.1, y.2])) + 1)
  modify fun c => { c with gates := c.gates ++ [w] }
  pure w
/-- The wires f a to f (b - 1), in turn. -/
def each {α : Type} (a b : ℕ) (f : ℕ → Make α) : Make (List α) :=
  (List.range' a (b - a)).foldlM (fun l j => do pure (l ++ [← f j])) []
def prefixes (n : ℕ) : Make (List ℕ) := do
  (List.range' 1 (n - 1)).foldlM (fun p j => do let r ← rand; pure (p ++ [← dot [(p[j]!, r)]])) [0, ← rand]
/-- The places of the set bits of s, for s below 2^16. -/
def setBits (s : ℕ) : List ℕ := (List.range 16).filter s.testBit
def mono (x : List ℕ) : Make (List ℕ) := (List.range' 1 (2 ^ x.length - 1)).foldlM (fun m s => do
  let u := (((setBits s).take ((setBits s).length / 2)).map (2 ^ ·)).sum
  pure (m ++ [← if u = 0 then pure x[(setBits s).head!]! else dot [(m[u]!, m[s - u]!)]])) [0]
/-- The coefficient at s of the algebraic normal form of a function f of k bits. It is the sum of f over the subsets of s, taken one
bit at a time. -/
def anf (f : ℕ → Bool) : (k s : ℕ) → Bool
  | 0, s => f s
  | k + 1, s => if s.testBit k then anf f k s ^^ anf f k (s ^^^ 2 ^ k) else anf f k s
def table (m : List ℕ) (f : ℕ → Bool) : Make ℕ := sum (((List.range m.length).filter (anf f m.length.log2)).map (m[·]!))
def add (x y : List ℕ) (out : Bool) : Make (List ℕ × ℕ) := do
  let s ← sum [x[0]!, y[0]!]
  (List.range' 1 (x.length - 1)).foldlM (fun (s, c) j => do
    let s := s ++ [← sum [x[j]!, y[j]!, c]]
    if j < x.length - 1 ∨ out then pure (s, ← sum [← dot [(← sum [x[j]!, c], ← sum [y[j]!, c])], c]) else pure (s, c))
    ([s], ← dot [(x[0]!, y[0]!)])
/-- Line 2 of Kit, for one k: val_k and full_k. -/
def block (m thr : List ℕ) (k : ℕ) : Make (ℕ × ℕ) := do
  let p ← prefixes 8
  let terms ← each 0 8 fun j => do pure (← sum [p[j]!, p[j + 1]!], ← table m fun i => thr[i]!.testBit (79 - 8 * k - j))
  pure (← dot terms, p[8]!)
/-- Lines 2 and 3. The products t hold before_k and val_(k + 1). -/
def keep (m thr : List ℕ) : Make ℕ := do
  let blocks ← each 0 10 (block m thr)
  let t ← (List.range' 1 8).foldlM (fun t k => do
    pure (t ++ [(← dot [(t[k - 1]!.1, blocks[k]!.2)], blocks[k + 1]!.1)])) [(blocks[0]!.2, blocks[1]!.1)]
  sum [blocks[0]!.1, ← dot t]
/-- Lines 1 to 4. -/
def low (g : ℕ) : Make (List ℕ) := do
  let idx ← each 0 g fun _ => rand
  let m ← mono idx
  let keep ← keep m (aliasTable g).1
  each 0 g fun b => do
    let al ← table m fun i => (aliasTable g).2[i]!.testBit b
    sum [al, ← dot [(keep, ← sum [idx[b]!, al])]]
/-- Lines 5 and 6. -/
def number (g nb a : ℕ) : Make (List ℕ) := do
  let low ← low g
  let nc := 2 ^ (nb - g) - a
  let p ← prefixes nc
  let e ← each 0 g fun b => do sum [low[b]!, p[nc]!, ← dot [(low[b]!, p[nc]!)]]
  let hot := (← each 0 (nc - 1) fun j => sum [p[j]!, p[j + 1]!]) ++ [p[nc - 1]!]
  pure (e ++ (← each 0 (nb - g) fun b => sum (((List.range nc).filter fun j => (j + a).testBit b).map (hot[·]!))))
/-- Line 7, and from of line 8. -/
def masked (nb : ℕ) : Make (List ℕ) := do
  let r ← each 0 nb fun _ => rand
  modify fun c => { c with masks := r }
  let cy ← each 0 (nb - 1) fun j => do
    let x ← wire (.only r[j]! 0) 0; let y ← wire (.only r[j]! 1) 0; let z ← wire (.only r[j]! 2) 0
    sum [← dot [(← sum [x, z], ← sum [y, z])], z]
  pure (r[0]! :: (← add (r.drop 1) cy false).1)
/-- Table(m, f t) for each t. -/
def tables (m : List ℕ) (f : ℕ → ℕ → Bool) : Make (List ℕ) := each 0 m.length fun t => table m (f t)
def kit (g nb a : ℕ) : Make Unit := do
  let _ ← wire .one 0
  let e ← number g nb a
  let src ← masked nb
  let (dst, wrap) ← add src e true
  let h := nb - nb / 2
  let fh ← mono (src.drop h); let fl ← mono (src.take h); let th ← mono (dst.drop h); let tl ← mono (dst.take h)
  let fb ← tables fh fun u x => x < u; let tb ← tables th fun u x => x < u
  let fe ← tables fh fun u x => x = u; let te ← tables th fun u x => x = u
  let fw ← tables fl fun w x => x ≤ w; let tw ← tables tl fun w x => x < w
  let _ ← each 0 (2 ^ nb) fun v => do
    let u := v / 2 ^ h; let w := v % 2 ^ h
    let b ← sum [fb[u]!, tb[u]!, wrap, ← dot [(fe[u]!, fw[w]!), (te[u]!, tw[w]!)]]
    modify fun c => { c with verdicts := c.verdicts ++ [b] }
end Make
/-- The program of a row of three signers. -/
def Row.program (ρ : Row) : Program := (Make.kit ρ.g ρ.bits ρ.a ⟨[], [], 0, [], [], []⟩).2

namespace Program
variable (c : Program)
def layers : ℕ := c.layer.foldl max 0
/-- The numbers of the gates of a layer, and how many these are. -/
def inLayer (layer : ℕ) : List ℕ := (List.range c.gates.length).filter fun t => c.layer[c.gates[t]!]! = layer
def width (layer : ℕ) : ℕ := (c.inLayer layer).length
/-- The products of gate t, and the slots of the relations of one kit, two for each product. -/
def products (t : ℕ) : List (ℕ × ℕ) := match c.ops[c.gates[t]!]! with | .dot x => x | _ => []
def slots : ℕ := (upTo c.gates.length fun t => 2 * (c.products t).length).sum
/-- The pieces of group g of all wires at one kit, from those of the random wires and of the gates, by their numbers. -/
def bits (g : ℕ) (rand gate : ℕ → Bool) : List Bool := c.ops.foldl (fun v op => v ++ [match op with
  | .rand f => rand f
  | .one => g = 0
  | .only x h => h = g && v[x]!
  | .sum x => x.foldl (fun s y => s ^^ v[y]!) false
  | .dot _ => gate (c.gates.idxOf v.length)]) []
end Program

/-- The program has the gates and the layers that specs/ogive.md counts. -/
def Counted : Prop := ∀ ρ ∈ rows, ρ.n ≠ 0 → (ρ.program.gates.length, ρ.program.layers) = if ρ.g = 3 then (199, 26) else (289, 27)

/-! ## Wires -/
/-- What place p holds of the wires of J kits. Side 0 is the group that it leads and side 1 the group that it holds. rand and blind
join the strings of a side, and got side t n is the piece of gate t at kit n, which is 0 until it is known. -/
structure Wires where (program : Program) (p J : ℕ) (rand blind : ℕ → Bytes) (got : ℕ → ℕ → ℕ → Bool)
namespace Wires
noncomputable def new (φ : Fns) (ρ : Row) (p J : ℕ) (links : List Link) : Wires :=
  ⟨ρ.program, p, J, fun side => links[side]!.H φ "pool/bit" [] (ρ.program.rands * (J / 8)),
    fun side => links[side]!.H φ "pool/blind" [] (ρ.program.gates.length * (J / 8)), fun _ _ _ => false⟩
noncomputable section
variable (W : Wires)
/-- The piece of wire x at kit n, and eta of gate t. -/
def bit (side x n : ℕ) : Bool :=
  (W.program.bits ((W.p + 2 * side) % 3) (fun f => bitAt (W.rand side) (W.J * f + n)) fun t => W.got side t n)[x]!
def eta (side t n : ℕ) : Bool := bitAt (W.blind side) (W.J * t + n)
/-- The bit z that the place sends for gate t at kit n. -/
def term (t n : ℕ) : Bool := (W.program.products t).foldl (fun s y => s ^^ (W.bit 0 y.1 n && W.bit 0 y.2 n) ^^
  (W.bit 0 y.1 n && W.bit 1 y.2 n) ^^ (W.bit 1 y.1 n && W.bit 0 y.2 n)) (W.eta 0 t n ^^ W.eta 1 t n)
/-- The message of a layer, and its bytes. -/
def terms (layer : ℕ) : Bytes := bitString ((W.program.inLayer layer).flatMap fun t => upTo W.J (W.term t))
def len (layer : ℕ) : ℕ := W.program.width layer * (W.J / 8)
/-- The strings of a message of a layer become the pieces of its gates on one side. -/
def keep (layer side : ℕ) (b : Bytes) : Wires :=
  let gates := W.program.inLayer layer
  { W with got := fun s t n => if s = side ∧ t ∈ gates then bitAt b (W.J * gates.idxOf t + n) else W.got s t n }
/-- The strings z of all gates of a side, by number. -/
def sent (side : ℕ) : Bytes := bitString ((List.range W.program.gates.length).flatMap fun t => upTo W.J (W.got side t))
/-- The slots of each relation of a lane, which lists its kits in order. -/
def shape : List ℕ := (List.range (W.J / 16)).flatMap fun _ => upTo W.program.gates.length fun t => 2 * (W.program.products t).length
/-- The tables of the check go lane by lane, and kit n lies in lane n mod 16. Each entry is one bit in a byte. -/
def byLane (f : (t n : ℕ) → List Bool) : Bytes :=
  ((List.range W.J).flatMap fun m => (List.range W.program.gates.length).flatMap fun t =>
    f t (16 * (m % (W.J / 16)) + m / (W.J / 16))).map fun b => if b then 1 else 0
/-- The factors on one side: x then y of each product for the first verifier (turn 0), and y then x for the second. -/
def factors (side turn : ℕ) : Bytes := W.byLane fun t n => (W.program.products t).flatMap fun y =>
  if turn = 0 then [W.bit side y.1 n, W.bit side y.2 n] else [W.bit side y.2 n, W.bit side y.1 n]
/-- The linear terms: eta for the first verifier, which reads side 0, and eta, z and the products of its pieces for the second. -/
def rests (side : ℕ) : Bytes := W.byLane fun t n => [if side = 0 then W.eta 0 t n else
  (W.program.products t).foldl (fun s y => s ^^ (W.bit 1 y.1 n && W.bit 1 y.2 n)) (W.eta 1 t n ^^ W.got 1 t n)]
/-- The number whose bit v is the piece of wire number v of the list at kit n. -/
def gather (x : List ℕ) (side n : ℕ) : ℕ := ∑ v ∈ Finset.range x.length, if W.bit side x[v]! n then 2 ^ v else 0
def kits : List Kit := upTo W.J fun n =>
  ⟨(W.gather W.program.masks 0 n, W.gather W.program.masks 1 n), (W.gather W.program.verdicts 0 n, W.gather W.program.verdicts 1 n)⟩
end
end Wires
end Refine.Ogive
