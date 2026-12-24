import Refine.Yedoma.Statement.Adders
import ExactSeeds.Statement.Sorting
import ExactSeeds.Statement.Circuits
/-! # The sorting into slots, and the tables of a slot

Section 4 of specs/yedoma.md (Algorithm 4) as steps over a program, for n parts of one kind side by side. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.ExactSeeds.Lines (Bit)
open _root_.ExactSeeds.Sorter (Layout lowLayout keptLayout freshLayout)
open profile (Kind)

/-! ## Shapes -/
/-- Places and slots of a part, the bits of ι and of h, the levels below the root, and the fans and caps of the tree from the blocks
up. prefixes caps the first 1, 2, ... children of the root. -/
structure Shape where (places slots inner outer levels : ℕ) (fans caps prefixes : List ℕ)
def shape : Kind → Shape
  | .Low => ⟨1536, 26, 6, 5, 4, [2, 2, 2, 4, 6], [8, 9, 11, 12, 17], [17, 20, 23, 25, 26, 26]⟩
  | .Kept => ⟨768, 17, 5, 5, 4, [2, 2, 2, 4, 3], [7, 8, 10, 11, 14], [14, 17, 17, 0, 0, 0]⟩
  | .Fresh => ⟨512, 15, 5, 4, 3, [2, 2, 4, 4, 0], [7, 8, 9, 12, 0], [12, 14, 15, 15, 0, 0]⟩
def Shape.of (s : profile.Shape) : Shape :=
  ⟨s.places.val, s.slots.val, s.inner.val, s.outer.val, s.levels.val, nats s.fans.val, nats s.caps.val, nats s.prefixes.val⟩
namespace Shape
variable (s : Shape)
/-- The blocks of eight places, and the children of the root. -/
def blocks : ℕ := s.places / 8
def wide : ℕ := s.fans[s.levels]!
/-- The position of a block: the child of the root, and then the digits of the block from the lowest level up. -/
def position (b : ℕ) : ℕ :=
  let x := (List.range s.levels).foldl (init := (b, 0)) fun x i => (x.1 / s.fans[i]!, x.2 * s.fans[i]! + x.1 % s.fans[i]!)
  x.1 * (s.blocks / s.wide) + x.2
/-- The lane of place p of part a among n parts. -/
def lane (n p a : ℕ) : ℕ := (p % 8 * s.blocks + s.position (p / 8)) * n + a
end Shape

/-- Counts of some nodes. Entry k is run number start + k stride of the vector, for runs of outer lanes. -/
structure Counts (W : Type) where (wire : W) (outer start stride len : ℕ)
namespace Counts
variable {W : Type} (c : Counts W)
def whole (w : W) (outer len : ℕ) : Counts W := ⟨w, outer, 0, 1, len⟩
/-- Child k of m, whose number is the first digit of the nodes. -/
def child (m k : ℕ) : Counts W := ⟨c.wire, c.outer / m, c.start * m + k, c.stride * m, c.len⟩
/-- The lanes of entry k from lane i on, or zeros. -/
def entry (k i : ℕ) (zeros : W) : Run W :=
  if k < c.len then (c.wire, (c.start + k * c.stride) * c.outer + i, c.outer - i) else (zeros, 0, c.outer - i)
/-- The first len entries of some counts, entry by entry. -/
def entries (l : List (Counts W)) (len : ℕ) (zeros : W) : List (Run W) := (List.range len).flatMap fun e => l.map (·.entry e 0 zeros)
/-- The offsets of the next blocks, entry by entry. The block after the last child of a node is the first block of the next node. -/
def next (s : Shape) (ends : List (List (Counts W))) (zeros : W) : List (Run W) :=
  (List.range s.slots).flatMap fun e => ends.flatMap fun l =>
    ((List.range s.levels).filterMap fun i => l[s.levels - i]?.map fun c => c.entry e (c.outer / s.fans[i]!) zeros) ++
      (l.take 1).map (·.entry e 0 zeros)
end Counts

/-- The slots of n parts. Slot j of part a has lane j n + a. -/
structure Sorted (W : Type) where (place payload : List W) (live lambda : W)

namespace Gates
variable {σ W S : Type} (G : Gates σ W S)
/-! ## Lists of vectors on the same lanes -/
/-- Run number i of len lanes, the first k such runs, and some vectors one after another. -/
def cut (w : W) (i len : ℕ) : Does σ (Member W) := .Is <$> G.concat [(w, i * len, len)]
def cuts (w : W) (k len : ℕ) : Does σ (List (Member W)) := (List.range k).mapM (G.cut w · len)
def join (l : List (Member W)) (len : ℕ) : Does σ W := do G.concat ((← G.wires l len).map (·, 0, len))
/-- The sums of the first 1, 2, ... members. -/
def sums (l : List (Member W)) : Does σ (List (Member W)) :=
  Prod.fst <$> l.foldlM (init := ([], (.Zero : Member W))) fun x a => do
    let b ← G.sum [x.2, a]
    pure (x.1 ++ [b], b)
/-- Adds entry k + step to each entry k that lacks the digit step. -/
def lowerBy (l : List (Member W)) (step : ℕ) : Does σ (List (Member W)) :=
  (List.range (l.length - step)).foldlM (init := l) fun l k =>
    if k &&& step = 0 then (l.set k ·) <$> G.sum [l[k]!, l[k + step]!] else pure l
/-- The bits [count = k] from the symmetric forms. -/
def hot (e : List (Member W)) : Does σ (List (Member W)) := (List.range (Nat.clog 2 e.length)).foldlM (fun l i => G.lowerBy l (2 ^ i)) e
/-- The bits [count > k] for k under the last entry. -/
def more (l : List (Member W)) : Does σ (List (Member W)) :=
  (List.range' 1 (l.length - 2)).foldlM (init := l.tail) fun out i =>
    (out.set (l.length - 2 - i) ·) <$> G.sum [out[l.length - 2 - i]!, out[l.length - 1 - i]!]
/-- The symmetric forms of two lists joined. -/
def both (a b : List (Member W)) : Does σ (List (Member W)) := (List.range (a.length + b.length - 1)).mapM fun s =>
  G.place (((List.range a.length).filter fun i => i ≤ s ∧ s - i < b.length).map fun i => (a[i]!, b[s - i]!)) []
def inner (a b : List (Member W)) : Does σ (Member W) := G.place (a.zip b) []
/-- A list whose entries sum to ν, from all entries but the first. -/
def fill (ν : Member W) (l : List (Member W)) : Does σ (List (Member W)) := (l.set 0 ·) <$> G.sum (l.set 0 ν)
/-- The sums of two lists, where the second one may be shorter. -/
def gaps (a b : List (Member W)) : Does σ (List (Member W)) :=
  (List.range a.length).mapM fun r => if r < b.length then G.sum [a[r]!, b[r]!] else pure a[r]!

/-! ## Steps 1 to 3: counts and offsets -/
def blocks (flags : W) (len cap : ℕ) : Does σ (List (Member W)) := do
  let digits := (← G.add [← G.cuts flags 8 len] 4 .Joined).1
  let e ← (List.range' 1 8).foldlM (init := [.One]) fun e r => do pure (e ++ [← G.mul digits[r.log2]! e[r - 2 ^ r.log2]!])
  pure ((← G.hot e).take (cap + 1))
/-- The counts of the sums, up to a cap. -/
def convolve (a b : Counts W) (cap : ℕ) : Does σ (Counts W) := do
  let (a, b) := if a.len ≤ b.len then (a, b) else (b, a)
  let cols := min cap (a.len + b.len - 2) + 1
  let w ← G.dot ⟨a.wire, a.start, 0, a.stride⟩ ⟨b.wire, b.start, b.stride, -b.stride⟩ ⟨a.outer, 1, cols, min a.len cols⟩
  pure (.whole w a.outer cols)
/-- The counts of the first 1, 2, ... children. -/
def prefixes (children : List (Counts W)) (caps : List ℕ) : Does σ (List (Counts W)) := do
  (List.range' 1 (children.length - 1)).foldlM (init := [← entry children 0]) fun out k => do
    pure (out ++ [← G.convolve (← entry out (k - 1)) (← entry children k) caps[k]!])
/-- Step 2 under one child of the root: the prefixes of each level, and the count of this child. -/
def upward (s : Shape) (blocks : Counts W) : Does σ (List (List (Counts W)) × Counts W) :=
  (List.range s.levels).foldlM (init := ([], blocks)) fun x i => do
    let m := s.fans[i]!
    let l ← G.prefixes ((List.range m).map (x.2.child m)) (.replicate m s.caps[i + 1]!)
    pure (x.1 ++ [l], ← entry l (m - 1))
/-- The offsets of the children of some nodes as one count, cut at cap + 1 entries, which changes no kept place. The offset of the nodes
is zero if first is set. -/
def spread (nodes : Counts W) (l : List (Counts W)) (cap : ℕ) (first : Bool) (zeros : W) : Does σ (Counts W) := do
  let all := nodes :: (← l.dropLast.mapM fun c => if first then pure c else G.convolve nodes c cap)
  let len := min (cap + 1) (← entry all (all.length - 1)).len
  pure (.whole (← G.concat (Counts.entries all len zeros)) (nodes.outer * l.length) len)
/-- Step 3 under child root of the root: the offset of the next child, and then the offsets level by level, down to the blocks. -/
def downward (s : Shape) (root : ℕ) (start stop : Counts W) (l : List (List (Counts W))) (zeros : W) : Does σ (List (Counts W)) :=
  Prod.snd <$> (List.range s.levels).foldlM (init := (start, [stop])) fun x i => do
    let c ← G.spread x.1 l[s.levels - 1 - i]! (min (s.slots - 1) s.prefixes[root]!) (root + i = 0) zeros
    pure (c, x.2 ++ [c])
/-- The total, the offsets G_b, and the sums G_b + G_(b + 1). -/
def offsets (s : Shape) (counts : Counts W) : Does σ (Counts W × W × W) := do
  let zeros ← G.zeros counts.outer
  let up ← (List.range s.wide).mapM fun root => G.upward s (counts.child s.wide root)
  let first ← G.prefixes (up.map (·.2)) s.prefixes
  let n := (← entry up 0).2.outer
  let unit := Counts.whole (← G.wire n .One) n 1
  let ends ← (List.range s.wide).mapM fun root => do
    G.downward s root (← entry (unit :: first) root) (← entry first root) (← entry up root).1 zeros
  let before ← G.concat (Counts.entries (ends.filterMap (·[s.levels]?)) s.slots zeros)
  let after ← G.concat (Counts.next s ends zeros)
  pure (← entry first (s.wide - 1), before, ← G.xor before after)

/-! ## Steps 4 to 9: a slot -/
/-- For lanes (o, k, i) with o under outer and k under m: the sum over the k that hold the bits of mask. -/
def fold (w : W) (outer m mask : ℕ) : Does σ W := do
  let len := (← G.lanesOf w) / (outer * m)
  let l ← ((List.range m).filter fun k => k &&& mask = mask).mapM fun k =>
    .Is <$> G.concat ((List.range outer).map fun o => (w, (o * m + k) * len, len))
  G.wire (outer * len) (← G.sum l)
/-- The bits of the digit of level i: one fold under each bit, and then the sum over the later digits. -/
def levelBits (s : Shape) (rest : W) (i : ℕ) : Does σ (List W) := (List.range s.fans[i]!.log2).mapM fun b => do
  (List.range' (i + 1) (s.levels - (i + 1))).foldlM (fun w k => G.fold w s.slots s.fans[k]! 0) (← G.fold rest s.slots s.fans[i]! (2 ^ b))
/-- The bits of the number of the block of each slot, lowest first. -/
def blockBits (s : Shape) (chosen : W) : Does σ (List W) := do
  let (out, _, roots) ← (List.range s.levels).foldlM (init := ([], ← G.fold chosen s.slots s.wide 0, chosen)) fun x i => do
    let bits ← G.levelBits s x.2.1 i
    let rest ← if i + 1 < s.levels then G.fold x.2.1 s.slots s.fans[i]! 0 else pure x.2.1
    pure (x.1 ++ bits, rest, ← G.fold x.2.2 (s.slots * s.wide) s.fans[i]! 0)
  pure (out ++ (← (List.range (Nat.clog 2 s.wide)).mapM fun b => G.fold roots s.slots s.wide (2 ^ b)))
/-- The rank inside the group of four, and the first three flags of this group. -/
def group (f ρ first : List (Member W)) (low high : Member W) : Does σ (List (Member W) × List (Member W)) :=
  (List.range' 1 3).foldlM (init := ([.Zero], [])) fun x r => do
    let gap ← G.sum [ρ[r]!, ← G.inner first (ρ.drop r)]
    let rank ← G.place [(high, gap)] [ρ[r]!]
    pure (x.1 ++ [rank], x.2 ++ [← G.place [(low, f[r - 1]!), (high, f[r + 3]!)] []])
/-- The one-hot vector of the place inside the group. -/
def inGroup (rank g : List (Member W)) (ν : Member W) : Does σ (List (Member W)) := do
  let (_, _, last) ← (List.range 3).foldlM (init := ([.One], [], [])) fun x t => do
    let e ← G.both x.1 [.One, g[t]!]
    let now ← G.more (← G.hot e)
    pure (e, now, x.2.2 ++ [← G.inner rank (← G.gaps now x.2.1)])
  pure (last ++ [← G.sum (ν :: last)])
/-- The vector on eight places, where high marks the second group. -/
def halves (last : List (Member W)) (high : Member W) : Does σ (List (Member W)) := do
  let upper ← G.fill high (.Zero :: (← (List.range' 1 3).mapM fun t => G.mul high last[t]!))
  pure ((← G.gaps last upper) ++ upper)
/-- Step 7: the one-hot vector of the flag with the rank ρ among eight flags. -/
def within (f ρ : List (Member W)) (ν : Member W) : Does σ (List (Member W)) := do
  let a ← G.both [.One, f[0]!] [.One, f[1]!]
  let first ← G.hot (← G.both a (← G.both [.One, f[2]!] [.One, f[3]!]))
  let low ← G.inner ρ (← G.more first)
  let high ← G.sum [ν, low]
  let (rank, g) ← G.group f ρ first low high
  G.halves (← G.inGroup (← G.fill ν rank) g ν) high
/-- Step 9: ν' and the mark of the lone point. The side is the last bit of the payload. -/
def trim (kind : Kind) (x : List (Member W)) (ν ok : Member W) : Does σ (Member W × Member W) := do
  let zero ← G.every (ok :: (← (List.range' 2 7).mapM fun i => G.no x[i]!))
  let pair ← G.mul x[0]! x[1]!
  let under ← G.no pair
  let neither ← G.sum [.One, x[0]!, x[1]!, pair]
  let cut ← G.mul zero (← G.mul x[x.length - 1]! under)
  let lone ← if kind = .Low then do G.mul zero (← G.mul x[9]! neither) else pure .Zero
  pure (← G.sum [ν, cut, lone], lone)
/-- Step 5: the ranks inside the blocks, and zeros on the lanes of all slots. -/
def ranks (s : Shape) (n : ℕ) (counts : List (Member W)) (before : W) (ν : Member W) : Does σ (List (Member W) × W) := do
  let left ← G.join (← G.more counts).tail (s.blocks * n)
  let all ← G.dot ⟨left, 0, s.blocks, 1⟩ ⟨before, 0, s.blocks, 1⟩ ⟨n, s.caps[0]! - 1, s.slots - 1, s.blocks⟩
  let zeros ← G.zeros (s.slots * n)
  let ρ ← (List.range' 1 (s.caps[0]! - 1)).mapM fun r =>
    .Is <$> G.concat [(zeros, 0, r * n), (all, (r - 1) * (s.slots - 1) * n, (s.slots - r) * n)]
  pure (← G.fill ν (.Zero :: ρ), zeros)
/-- Step 6: the flags and payloads of the block of each slot. -/
def gather (s : Shape) (n : ℕ) (flags chosen : W) (payload : List W) : Does σ W := do
  let all ← G.concat ((flags :: payload).map (·, 0, 8 * (s.blocks * n)))
  G.dot ⟨all, 0, s.blocks, 1⟩ ⟨chosen, 0, s.blocks, 1⟩ ⟨n, 8 * (payload.length + 1), s.slots, s.blocks⟩
/-- Step 8: the bits of the place, and the size bits of the payload. -/
def placeBits (s : Shape) (each : ℕ) (one : List (Member W)) (chosen : W) : Does σ (List W) := do
  let low ← (List.range 3).mapM fun b => do
    G.wire each (← G.sum ((List.range 8).map fun t => if t.testBit b then one[t]! else .Zero))
  pure (low ++ (← G.blockBits s chosen))
def payloads (each : ℕ) (one : List (Member W)) (got : W) (size : ℕ) : Does σ (List (Member W)) := do
  G.cuts (← G.dot ⟨← G.join one each, 0, 0, 1⟩ ⟨got, 8, 8, 1⟩ ⟨each, 1, size, 8⟩) size each
/-- λ, from the mark of the lone point and 1 + ok. -/
def marked (lone full : Member W) (zeros : W) (n each : ℕ) : Does σ (Member W) := do
  G.sum [lone, .Is (← G.concat [(← G.wire n full, 0, n), (zeros, 0, each - n)])]

/-- **Algorithm 4.** -/
def sort (kind : Kind) (n : ℕ) (flags : W) (payload : List W) : Does σ (Sorted W) := do
  let s := shape kind
  let counts ← G.blocks flags (s.blocks * n) s.caps[0]!
  let (total, before, steps) ← G.offsets s (.whole (← G.join counts (s.blocks * n)) (s.blocks * n) (s.caps[0]! + 1))
  let totals ← G.cuts total.wire (s.slots + 1) n
  let steps ← G.cuts steps s.slots (s.blocks * n)
  let filled ← G.more totals
  let chosen ← G.sums steps
  let ok ← G.sum [totals[0]!, filled[0]!]
  let ν := gates.Bit.Is (← G.join filled n)
  let chosen ← G.join chosen (s.blocks * n)
  let (ρ, zeros) ← G.ranks s n counts before ν
  let got ← G.gather s n flags chosen payload
  let one ← G.within (← G.cuts got 8 (s.slots * n)) ρ ν
  let place ← G.placeBits s (s.slots * n) one chosen
  let picked ← G.payloads (s.slots * n) one got payload.length
  let everywhere ← G.join (.replicate s.slots ok) n
  let full ← G.no ok
  let (live, lone) ← G.trim kind picked ν (.Is everywhere)
  let lambda ← G.marked lone full zeros n (s.slots * n)
  let payload ← G.wires picked (s.slots * n)
  let live ← G.wire (s.slots * n) live
  pure ⟨place, payload, live, ← G.wire (s.slots * n) lambda⟩
/-- The 34 entries of A and the 32 entries of B, from the 11 digits of a number and ν'. -/
def tables (digits : List W) (live : W) : Does σ (List W × List W) := do
  let n ← G.lanesOf live
  let d := digits.map gates.Bit.Is
  let low ← G.onehot (d.take 5) .One
  let high ← G.onehot ((d.take 10).drop 5) (.Is live)
  let top ← G.mul (.Is live) d[10]!
  let odd ← G.mul top d[5]!
  let even ← G.sum [top, odd]
  let a ← G.sum [high[0]!, even]
  let b ← G.sum [high[1]!, odd]
  let high ← G.wires (a :: b :: high.drop 2 ++ [even, odd]) n
  pure (high, ← G.wires low n)
end Gates

/-! ## Claims -/
/-- The bits of a payload: eleven in the low part, and ten in a nonce, which has no borrow. -/
def payloadSize (kind : Kind) : ℕ := if kind = .Low then 11 else 10

/-- The shapes, and the lanes of places. -/
def Shapes : Prop := ∀ kind, profile.Kind.shape kind ⦃ s => Shape.of s = shape kind ∧ ∀ n p a : Usize, n.val < 2 ^ 16 →
  p.val < (shape kind).places → a.val < n.val → sort.lane s n p a ⦃ r => r.val = (shape kind).lane n.val p.val a.val ⦄ ⦄

/-- **The code follows these steps**, for 1 to 64 parts. -/
def SortFollows : Prop := ∀ (C σ W S : Type) (I : gates.Gates C W S) (G : Gates σ W S) R, Tracks I G R → ∀ c s, R c s →
  (∀ kind (n : Usize) flags (payload : Slice W), 1 ≤ n.val → n.val ≤ 64 → payload.val.length = payloadSize kind →
    Follows (sort.sort I c kind n flags payload) (G.sort kind n.val flags payload.val s)
      (fun x y => y = ⟨x.place.val, x.payload.val, x.live, x.lambda⟩) R) ∧
  ∀ (digits : Slice W) live, digits.val.length = 11 →
    Follows (sort.tables I c digits live) (G.tables digits.val live s) (fun x y => x.1.val = y.1 ∧ x.2.val = y.2) R

/-- The layout of the model for each kind. -/
def layoutOf : Kind → Layout
  | .Low => lowLayout
  | .Kept => keptLayout
  | .Fresh => freshLayout
namespace Reading
variable {σ W S : Type} (V : Reading σ W S)
/-- Bit i of a list of vectors in lane l, and zero past its end. -/
def digit (x : List W) (l i : ℕ) : Bit := x[i]?.elim 0 (V.val · l)
/-- A payload in lane l, as eleven bits. Ten bits read with the borrow 0. -/
def payload (kind : Kind) (x : List W) (l i : ℕ) : Bit :=
  if kind = .Low ∨ i < 9 then V.digit x l i else if i = 10 then V.digit x l 9 else 0
end Reading

/-- **The slots are those of the model.** For each part a, with its flags φ and payloads read through the lanes of its places, ν' and λ
are the model's, and so are place and payload if no cap is passed. Past a cap λ marks the part, and the claim leaves place and payload
free: there the code may differ from the model, whose batch reads them too. -/
def SortHolds : Prop := ∀ (σ W S : Type) (G : Gates σ W S) (V : Reading σ W S), Clear G V →
  (∀ u kind n flags payload, 1 ≤ n → n ≤ 64 → payload.length = payloadSize kind → let s := shape kind
    (∀ w ∈ flags :: payload, V.Has u w (s.places * n)) →
    V.Gives (1000 * (s.places * n) + 2 ^ 21) u (G.sort kind n flags payload) fun r u' =>
      r.place.length = s.inner + s.outer ∧ r.payload.length = payload.length ∧
      (∀ w ∈ r.live :: r.lambda :: r.place ++ r.payload, V.Has u' w (s.slots * n)) ∧
      (V.Agrees u' → ∀ a < n, ∀ j < s.slots,
        let T := layoutOf kind
        let φ (p : ℕ) := V.val flags (s.lane n p a)
        let pay (p : ℕ) := V.payload kind payload (s.lane n p a)
        V.val r.live (j * n + a) = T.live φ pay j ∧ V.val r.lambda (j * n + a) = T.mark φ pay j ∧
        (T.ok φ = 1 → V.digit r.place (j * n + a) = T.place φ j ∧ V.payload kind r.payload (j * n + a) = T.got φ pay j))) ∧
  ∀ u digits live n, digits.length = 11 → (∀ w ∈ live :: digits, V.Has u w n) →
    V.Gives (700 * (n + 1024)) u (G.tables digits live) fun r u' => r.1.length = 34 ∧ r.2.length = 32 ∧ (∀ w ∈ r.1 ++ r.2, V.Has u' w n) ∧
      V.Each u' n fun l => (∀ h < 34, V.digit r.1 l h = ExactSeeds.Lines.tableA (V.val live l) (V.digit digits l) h) ∧
        ∀ k < 32, V.digit r.2 l k = ExactSeeds.Lines.tableB (V.digit digits l) k

end Refine.Yedoma
