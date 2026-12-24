import Ml87.Glaze.Joined.Statement.Engine
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares: the program and the layouts

Sections 2 and 3 of proofs/glaze-small-pool.md, with the numbering of specs/glaze-squares.md: bits, sources and masks count from 0. `Request` is that of the joined form: the chain has `n` bits, a pool has
`A = 4 G` coins, and `w` names the comb of 128 points. The program is written once for each module over the field, so it runs on formulas and on values alike. -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares
open Function
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Layout Setup)

/-- The flags `x_c, x_l, x_h, x_t` and the numbers of groups. -/
structure Shape where (c l h t : Bool) (g₄ g₃ g₂ : ℕ)
/-- A random value of a coin: a source, a square mask, or the plain value, which holds `-μ`. -/
inductive Value | source (i : ℕ) | mask (m : ℕ) | plain
  deriving DecidableEq
/-- What the program forms: entry `i` of the chain, `M_S`, `M'_S`, the join of the halves and the terms of the comb. A set of bits is a number. -/
inductive Wire | entry (i : ℕ) | low (S : ℕ) | high (S : ℕ) | join | term (I : ℕ)
  deriving DecidableEq
/-- A use of Times: And of two wires into a third, the join, or a term. -/
inductive Gate | and (a b out : Wire) | join | term (I : ℕ)
def Gate.out : Gate → Wire | and _ _ c => c | join => .join | term I => .term I
export Value (source mask plain)
export Wire (entry low high)
/-- The pairs of four bits. A group of `z` ciphertexts has the first 5, 3 or 1 as crosses. -/
def twos : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]
def crosses (z : ℕ) : List (ℕ × ℕ) := twos.take (2 * z - 3)

/-! ## The gates of a coin -/
section
variable (n : ℕ) (w : Bool) (x : Shape)
/-- `n'`, the sources, `R_c` and `R`. -/
def half : ℕ := (n + 1) / 2
def sources : ℕ := n + 6 + w.toNat
def joinRound : ℕ := if x.t then Nat.clog 2 (half n) + 1 else half n - x.c.toNat
def depth : ℕ := max (joinRound n x) (3 - (x.l && x.h).toNat)
/-- The wires at the start, each with the sources whose bits it multiplies. Two sources stand for Cross. -/
def born : List (Wire × List ℕ) :=
  let crossed (f : ℕ → Wire) (a z : ℕ) := (crosses z).map fun p => (f (2 ^ p.1 + 2 ^ p.2), [a + p.1, a + p.2])
  (List.range n).map (fun i => (entry i, if x.c ∧ (i = 1 ∨ i = half n + 1) then [i - 1, i] else [i])) ++ [(low 0, []), (high 0, [])] ++
  (List.range 3).map (fun e => (low (2 ^ e), [n + e])) ++ (List.range (3 + w.toNat)).map (fun e => (high (2 ^ e), [n + 3 + e])) ++
  (if x.l then crossed low n 3 else []) ++ if x.h then crossed high (n + 3) (3 + w.toNat) else []
/-- The Ands of round `s` in the half of `len` entries from `a` on. -/
def chained (s a len : ℕ) : List Gate := (List.range' 1 (len - 1)).flatMap fun i =>
  if x.t then (if i.testBit (s - 1) then [.and (entry (a + (i >>> (s - 1) <<< (s - 1)) - 1)) (entry (a + i)) (entry (a + i))] else [])
  else if i = s + x.c.toNat then [.and (entry (a + i - 1)) (entry (a + i)) (entry (a + i))] else []
/-- Round `s`, from 1: the lines of Table 1 in their order. -/
def gates (s : ℕ) : List Gate :=
  let ands (f : ℕ → Wire) (l : List (ℕ × ℕ)) : List Gate := l.map fun p => .and (f p.1) (f p.2) (f (p.1 + p.2))
  let both (l : List (ℕ × ℕ)) := l.map fun p => (2 ^ p.1, 2 ^ p.2)
  chained x s 0 (half n) ++ chained x s (half n) (n - half n) ++ (if s = joinRound n x then [.join] else []) ++
  (if s = 1 ∧ ¬ x.l then ands low (both (crosses 3)) else []) ++ (if s = 2 - x.l.toNat then ands low [(3, 4)] else []) ++
  (if s = 1 then ands high (both ((twos.take (3 + 3 * w.toNat)).drop (if x.h then 3 + 2 * w.toNat else 0))) else []) ++
  (if s = 2 - x.h.toNat then ands high ([(4, 3), (8, 3), (8, 5), (8, 6), (5, 10)].take (1 + 4 * w.toNat)) else []) ++
  if s = 3 - (x.l && x.h).toNat then (List.range' 1 7).map .term else []
/-- The masks that serve in the first `s` rounds, all masks of a coin, and its slots. -/
def served (s : ℕ) : ℕ := ∑ i ∈ range s, (gates n w x (i + 1)).length
def masks : ℕ := served n w x (depth n x)
def slots : ℕ := sources n w + masks n w x + 1
/-- The values that a coin has, and the products that the program may read: the square of a mask, and two sources under Cross. -/
def Has : Value → Prop | source i => i < sources n w | mask m => m < masks n w x | plain => True
def Reads (a b : Value) : Prop := (∃ m < masks n w x, a = mask m ∧ b = a) ∨ ∃ u i j, (u, [i, j]) ∈ born n w x ∧ a = source i ∧ b = source j
end

/-! ## The program of a coin -/
def ln2 : Fp := 3 * 2 ^ 37
def comb (w : Bool) (J : ℕ) : ℕ := (if w then combIntegers else shortComb).getD J 0
/-- The signed sum of `f` over the subsets of `S`, for sets of `e` bits. -/
def hat (e : ℕ) (f : ℕ → Fp) (S : ℕ) : Fp := ∑ T ∈ range (2 ^ e) with T &&& S = T, (-1) ^ #{i ∈ range e | S.testBit i ∧ ¬ T.testBit i} * f T
def gamma (r : Request) (i : ℕ) : Fp := if half r.n + i = r.n then r.far - half r.n * ln2 else i * ln2
/-- What the program holds of one coin: its values, their products, the inverse root of each opened square, and the value `t s j` that opened at place `j` of round `s + 1`. -/
structure Atoms (M : Type) where (x : Value → M) (xx : Value → Value → M) (inv : ℕ → Fp) (t : ℕ → ℕ → Fp)
section
variable {M : Type} [AddCommGroup M] [Module Fp M] [One M] (r : Request) (x : Shape) (c : Wire → M)
/-- `G` and `F_I` at the power 1, `G^[2]` and `F_I^[2]` at the power 2. -/
def upper (e : ℕ) : M := ∑ i ∈ range (r.n - half r.n), (gamma r (i + 1) ^ e - gamma r i ^ e) • c (entry (half r.n + i))
def form (I e : ℕ) : M := ∑ S ∈ range (2 ^ (3 + r.w.toNat)), hat (3 + r.w.toNat) (fun h => hat 3 (fun l => comb r.w (l + 8 * h)) I ^ e) S • c (high S)
/-- The sum `x + y` of a gate at the power 1, and `x^[2] + y^[2]` at the power 2. -/
def Gate.sum : Gate → ℕ → M
  | and a b _, _ => c a + c b | join, e => c (entry (half r.n - 1)) + upper r c e | term I, e => c (low I) + form r c I e
namespace Atoms
variable (v : Atoms M)
def sign (i : ℕ) : M := v.inv i • v.x (source i)
/-- The wires after `s` rounds. Each gate reads the wires from before its round. -/
def wires : ℕ → Wire → M
  | 0, u => match (born r.n r.w x).lookup u with
    | some [] => 1
    | some [i] => (2⁻¹ : Fp) • (1 + v.sign i)
    | some [i, j] => (4⁻¹ : Fp) • (1 + v.sign i + v.sign j + (v.inv i * v.inv j) • v.xx (source i) (source j))
    | _ => 0
  | s + 1, u => match (gates r.n r.w x (s + 1)).zipIdx.find? (·.1.out = u) with
    | some (g, j) => let m := mask (served r.n r.w x s + j); let t := v.t s j
      (2⁻¹ : Fp) • (t ^ 2 • 1 + (2 * t) • v.x m + v.xx m m - g.sum r (wires s) 2)
    | none => wires s u
/-- What round `s + 1` opens, each value less the next mask. -/
def opens (s : ℕ) : List M := (gates r.n r.w x (s + 1)).zipIdx.map fun y => y.1.sum r (v.wires r x s) 1 - v.x (mask (served r.n r.w x s + y.2))
def E : M := let c := v.wires r x (depth r.n x)
  ln2 • ∑ i ∈ range (half r.n), c (entry i) + c .join + form r c 0 1 + ∑ I ∈ Icc 1 7, c (.term I)
end Atoms
end

/-! ## The layouts -/
namespace Shape
variable (x : Shape) (r : Request)
def cts : ℕ := max ((r.A * slots r.n r.w x + 16383) / 16384) (4 * x.g₄ + 3 * x.g₃ + 2 * x.g₂)
/-- The first ciphertext of the groups of size `z`, and their number. -/
def first (z : ℕ) : ℕ := if z = 4 then 0 else if z = 3 then 4 * x.g₄ else 4 * x.g₄ + 3 * x.g₃
def count (z : ℕ) : ℕ := if z = 4 then x.g₄ else if z = 3 then x.g₃ else x.g₂
def pairs : List (ℕ × ℕ) := (List.range (x.cts r)).map (fun i => (i, i)) ++ [4, 3, 2].flatMap fun z => (List.range (x.count z)).flatMap fun g =>
  (crosses z).map fun p => (x.first z + z * g + p.1, x.first z + z * g + p.2)
/-- The units of four, three and two sources. -/
def u₄ : ℕ := if x.h ∧ r.w then r.A else 0
def u₃ : ℕ := (if x.h ∧ ¬ r.w then r.A else 0) + if x.l then r.A else 0
def u₂ : ℕ := if x.c then 2 * r.A else 0
/-- A place is 16,384 times the ciphertext plus the slot. This one has slot number `q` of the groups of size `z`, on their ciphertext `e`. -/
def seat (z q e : ℕ) : ℕ := 16384 * (x.first z + z * (q / 16384) + e) + q % 16384
/-- Steps 2 and 3: source `e` of unit `i` of three, and of two. -/
def three (i e : ℕ) : ℕ := if i < 16384 * x.g₃ then x.seat 3 i e else x.seat 4 (x.u₄ r + (i - 16384 * x.g₃)) e
def two (i e : ℕ) : ℕ := let j := i - 16384 * x.g₂; let left := 16384 * x.g₃ - x.u₃ r
  if i < 16384 * x.g₂ then x.seat 2 i e else if j < left then x.seat 3 (x.u₃ r + j) e
  else x.seat 4 (x.u₄ r + (x.u₃ r - 16384 * x.g₃) + (j - left) / 2) ((j - left) % 2 + 2 * e)
/-- The place of source `i` of coin `k`, if it lies in a unit. -/
def unit (k i : ℕ) : Option ℕ :=
  if r.n + 3 ≤ i then (if x.h then some (if r.w then x.seat 4 k (i - r.n - 3) else x.three r k (i - r.n - 3)) else none)
  else if r.n ≤ i then (if x.l then some (x.three r ((if x.h ∧ ¬ r.w then r.A else 0) + k) (i - r.n)) else none)
  else if x.c ∧ i < 2 then some (x.two r k i) else if x.c ∧ half r.n ≤ i ∧ i < half r.n + 2 then some (x.two r (r.A + k) (i - half r.n)) else none
/-- Step 4: the places that no unit took, and the values of a coin that fill them. These are public tables, which one pass forms for each shape. -/
def free : List ℕ := (List.range (16384 * x.cts r)).filter fun p => ¬ ∃ k < r.A, ∃ i < sources r.n r.w, x.unit r k i = some p
def others : List Value := ((List.range (sources r.n r.w)).filter (x.unit r 0 · = none)).map source ++ (List.range (masks r.n r.w x)).map mask ++ [plain]
def place (k : ℕ) (a : Value) : ℕ := (match a with | source i => x.unit r k i | _ => none).getD ((x.free r).getD (k * (x.others r).length + (x.others r).idxOf a) 0)
def spot (k : ℕ) (a : Value) : Spot := (.ofNat _ (x.place r k a / 16384), .ofNat _ (x.place r k a))
/-- The cell of the product of two values. -/
def product (k : ℕ) (a b : Value) : Fin 192 × Cell := (.ofNat _ ((x.pairs r).idxOf (x.place r k a / 16384, x.place r k b / 16384)), (x.spot r k a).2)
/-- The tests of Table A on chain and shape. The last one says that all units find a place. -/
def Accepted : Prop := 0 < r.G ∧ 4 ≤ r.n ∧ r.n ≤ 23 ∧ ¬ (x.c ∧ x.t) ∧ x.cts r ≤ 176 ∧ (x.pairs r).length ≤ 192 ∧
  x.u₄ r + (x.u₃ r - 16384 * x.g₃) + (x.u₂ r - 16384 * x.g₂ - (16384 * x.g₃ - x.u₃ r) + 1) / 2 ≤ 16384 * x.g₄
/-- Coin `k`, on the opened squares and the replies `h` so far. A round opens its values coin by coin. -/
def atoms (cells : Fin 192 → Cell → Fp) (h : List (List Fp)) (k : ℕ) : Atoms Form where
  x a := Moulin.Engine.one (.inl (x.spot r k a))
  xx a b := Moulin.Engine.one (.inr (x.product r k a b))
  inv i := (root (uncurry cells (x.product r k (source i) (source i))))⁻¹
  t s j := (h.getD s []).getD (k * (gates r.n r.w x (s + 1)).length + j) 0
end Shape

/-! ## A pool of either family -/
/-- What a family fixes for `G` quartets: ciphertexts, pairs, the cells that open at once, the rounds with what they open after the replies so far, the coins and the plain values. -/
structure Pool (G : ℕ) where
  (cts : ℕ) (pairs : List (ℕ × ℕ)) (shown : Fin 192 × Cell → Prop) (R : ℕ)
  (opens : (Fin 192 → Cell → Fp) → List (List Fp) → List Form) (E : (Fin 192 → Cell → Fp) → List (List Fp) → ℕ → Form) (plain : ℕ → Form)
namespace Pool
variable {G : ℕ} (P : Pool G) {S : Setup} (cells : Fin 192 → Cell → Fp)
/-- Outputs, links, List, Toss and Link are those of the joined form. -/
def held (h : List (List Fp)) : List Form := (List.range (2 * (4 * G))).map fun i => if i % 2 = 0 then P.E cells h (i / 2) else -P.plain (i / 2)
def links (h : List (List Fp)) (lam : List Fp) : List Form := (List.range (4 * G)).map fun k =>
  ∑ p ∈ range 4, lam.getD (4 * p + k % 4) 0 • P.E cells h (k / 4 * 4 + p) - P.plain k
def rounds : ℕ → List (List Fp) → Moulin.Engine.Rounds S (Option Results)
  | 0, h => .step false false [] fun _ => .step false false [] fun y => .step false false (P.links cells h y.v) fun y' => .done (some ⟨y'.v.drop (4 * G), P.held cells h⟩)
  | s + 1, h => .step false false (P.opens cells h) fun y => rounds s (h ++ [y.v])
open Classical in
/-- The layout of a pool that is served, or one whose program ends at once. A square that is 0 or no square ends the session. -/
def layout (ok : Prop) (S : Setup) : Layout S where
  cts := if ok then P.cts else 1
  pairs := if ok then P.pairs.map fun p => (.ofNat _ p.1, .ofNat _ p.2) else []
  base p := (0, .ofNat _ (p.elim (·.val) (5895 + ·.val)))
  shown p c := ok ∧ P.shown (p, c)
  run cells _ := if ok ∧ ∀ y, P.shown y → root (uncurry cells y) ≠ 0 then P.rounds cells P.R [] else .done none
end Pool
/-- **On squares.** Only the squares of sources open. -/
def onSquares (r : Request) (x : Shape) : Pool r.G where
  cts := x.cts r
  pairs := x.pairs r
  shown y := ∃ k < r.A, ∃ i < sources r.n r.w, y = x.product r k (source i) (source i)
  R := depth r.n x
  opens cells h := (List.range r.A).flatMap fun k => (x.atoms r cells h k).opens r x h.length
  E cells h k := (x.atoms r cells h k).E r x
  plain k := Moulin.Engine.one (.inl (x.spot r k plain))
/-- **By kinds.** The layout and program of the joined form, as the claim `Kinds` shows. -/
def byKinds (r : Request) : Pool r.G :=
  let coin cells (h : List (List Fp)) := r.wires cells ((r.plan.zip h).foldl (fun t y => Request.note y.1 y.2 t) 0)
  { cts := r.span Kind.all, pairs := r.pairs, shown y := ∃ k < r.A, ∃ s ∈ signs r.n r.w, y = r.square k s, R := r.R
    opens cells h := (r.plan.getD h.length []).map fun y => (coin cells h y.2).carried r.n r.far r.w y.1 - (coin cells h y.2).x y.1
    E cells h k := (coin cells h k).E r.n r.far r.w
    plain k := Moulin.Engine.one (.inl (r.spot k .mask)) }

end Glaze.Game.Joined.OnEngine.Squares
