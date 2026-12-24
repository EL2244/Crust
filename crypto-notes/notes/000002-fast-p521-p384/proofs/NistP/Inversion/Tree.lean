import NistP.Inversion.TreeGuess

/-!
# A backward search for large trees, for compiled evaluation

First the states with `g ≠ 0` that a run can reach are bounded step by step: for each counter a box, and for small
counters inequalities `|a f + b g| ≤ rho`; the pair `(a, b)` is called a normal.  Each normal is proposed by
`TreeGuess.lean` and kept only if, for each predecessor, two normals or the box of the step before imply it.  Then the
tree of predecessors of the unfinished small states is searched.  This goes in blocks of steps on the top bits of `f`
and `g` in machine words, with room for the dropped bits; at the end of a block the matrix of the path gives the exact
numbers again.

This file imports no library.  `TreeSound.lean` proves these definitions sound; apart from the premise `check .. = true`
and the test at step 0, its statements use only `Start` and `Start.has`.  A result obtained by running them also
trusts Lean's compiler and run time and the C compiler.
-/
namespace NistP.Inversion.Tree

/-- The inputs: counter `y`, `0 ≤ f ≤ M` and `lo f ≤ d g ≤ hi f`. -/
structure Start where
  y : Int
  M : Nat
  lo : Int
  hi : Int
  d : Nat

/-- The settings: normals for counters up to `D` in absolute value (polygons up to `P`, boxes beyond) of about `beta`
bits, `k + 1` steps a block (at most 28) on about `p` top bits, chunks of `chunk` states, `cells` directions, and the
tolerance `10^-tol` of the hulls.  Only the time and the success of the search depend on them. -/
structure Tune where
  D : Nat := 24
  P : Nat := 10
  beta : Nat := 22
  k : Nat := 12
  p : Nat := 28
  chunk : Nat := 2000
  cells : Nat := 512
  tol : Nat := 7

/-- Entry `i` of a list of normals; zero beyond its end. -/
@[inline] def entry (ab : Array Nat) (i : Nat) : Int := (ab.getD i 1073741824 : Nat) - 1073741824

/-- The element for counter `y` of an array that starts at counter `-D`. -/
@[inline] def atY {α : Type} (a : Array α) (D : Nat) (y : Int) (d : α) : α :=
  if 0 ≤ y + D then a.getD (y + D).toNat d else d

/-- What is known of the states with `g ≠ 0` after some step: boxes for the counters from `-R` on, normals (`slabs`) for
those from `-D` on. -/
structure Known where
  rho : Nat
  box : Array (Nat × Nat)
  slabs : Array (Array Nat)

@[inline] def short (a : Int) : Bool := -2147483647 ≤ a && a ≤ 2147483647

/-- `|a d - b c|`, on words where the numbers are short. -/
def cross (a b c d : Int) : Nat :=
  if short a && short b && short c && short d then
    let v := Int64.ofInt a * .ofInt d - .ofInt b * .ofInt c
    (if 0 ≤ v then v else -v).toUInt64.toNat
  else (a * d - b * c).natAbs

/-- `t (|l| + |m|) ≤ 2` for `(a, b) = l n_i + m n_j`. -/
def pair (ab : Array Nat) (i j : Nat) (a b : Int) (t : Nat) : Bool :=
  let p := entry ab (2 * i)
  let q := entry ab (2 * i + 1)
  let r := entry ab (2 * j)
  let s := entry ab (2 * j + 1)
  let c := cross p q r s
  0 < c && (cross a b r s + cross p q a b) * t ≤ 2 * c

/-- `|a f + b g| ≤ 2 rho'` on the set with the box `B` and the normals `ab`, if `rho ≤ t rho'`. -/
def implied (B : Nat × Nat) (ab : Array Nat) (a b : Int) (h t rho' : Nat) : Bool :=
  let m := ab.size / 2
  B.1 == 0 || pair ab (h % m) ((h + 1) % m) a b t || pair ab ((h + 1) % m) ((h + 2) % m) a b t ||
    pair ab ((h + m - 1) % m) (h % m) a b t || a.natAbs * B.1 + b.natAbs * B.2 ≤ 2 * rho'

/-- The normal `(a, b)` holds for counter `y` after a step of kind `k`. -/
def valid (R D : Nat) (k : Kind) (K : Known) (y : Int) (a b : Int) (c : Cand) (t rho' : Nat) : Bool :=
  let y₁ := y - bit k.inc
  let y₂ := -y - bit k.off
  implied (atY K.box R y₁ (0, 0)) (atY K.slabs D y₁ #[]) (2 * a) b c.h₁ t rho' &&
  (0 ≤ y₁ || implied (atY K.box R y₁ (0, 0)) (atY K.slabs D y₁ #[]) (2 * a + sign k.keepAdd * b) b c.h₂ t rho') &&
  (y₂ < 0 || implied (atY K.box R y₂ (0, 0)) (atY K.slabs D y₂ #[]) (sign k.swapAdd * b) (2 * a + b) c.h₃ t rho')

/-- The candidates that pass the test `ok`. -/
@[inline] def accept (ok : Int → Int → Cand → Bool) (cs : Array Cand) : Array Nat :=
  cs.foldl (fun o c =>
    if ok ((c.a : Int) - 1073741824) ((c.b : Int) - 1073741824) c then (o.push c.a).push c.b
    else if ok ((c.a' : Int) - 1073741824) ((c.b' : Int) - 1073741824) c then (o.push c.a').push c.b' else o) #[]

/-- The normals with the given indices. -/
def select (ab : Array Nat) (is : Array Nat) : Array Nat :=
  is.foldl (fun o i => (o.push (ab.getD (2 * i) 1073741824)).push (ab.getD (2 * i + 1) 1073741824)) #[]

/-- A box without room for `f ≠ 0` and `g ≠ 0` is empty. -/
@[inline] def live (F G : Nat) : Nat × Nat := if F == 0 || G == 0 then (0, 0) else (F, G)

/-- The box for counter `y` after a step of kind `k`, from the boxes before. -/
def nextBox (R : Nat) (k : Kind) (K : Known) (y : Int) : Nat × Nat :=
  let y₁ := y - bit k.inc
  let y₂ := -y - bit k.off
  let B := atY K.box R y₁ (0, 0)
  let B₁ := if y₁ < 0 then live B.1 ((B.1 + B.2) / 2) else live B.1 (B.2 / 2)
  let B' := atY K.box R y₂ (0, 0)
  let B₂ := if y₂ < 0 then (0, 0) else live B'.2 ((B'.1 + B'.2) / 2)
  (max B₁.1 B₂.1, max B₁.2 B₂.2)

/-- A bound on `|a f + b g|` from two neighbouring normals, or `F` if that is less. -/
def tighter (ab : Array Nat) (rho h : Nat) (a b : Int) (F : Nat) : Nat :=
  let j := (h + 1) % (ab.size / 2)
  let p := entry ab (2 * h)
  let q := entry ab (2 * h + 1)
  let r := entry ab (2 * j)
  let s := entry ab (2 * j + 1)
  if 0 < cross p q r s then min F ((cross a b r s + cross p q a b) * rho / cross p q r s) else F

/-- The box, cut down by the normals. -/
def cutBox (ab : Array Nat) (rho : Nat) (B : Nat × Nat) : Nat × Nat :=
  if ab.size == 0 || B.1 == 0 then B else
  let h := extremes ab
  live (tighter ab rho h.1 1 0 B.1) (tighter ab rho h.2 0 1 B.2)

def Known.points (K : Known) (T : Tune) (R : Nat) (y : Int) : FloatArray :=
  let B := atY K.box R y (0, 0)
  Tree.points B.1 B.2 K.rho (if y.natAbs ≤ T.P then atY K.slabs T.D y #[] else #[])

/-- What is known one step later. -/
def Known.next (T : Tune) (R : Nat) (k : Kind) (K : Known) : Known :=
  let ps := Array.ofFn (n := 2 * T.D + 3) fun i => K.points T R ((i.val : Int) - (T.D + 1))
  let pt := fun y => atY ps (T.D + 1) y .empty
  let t := if halves T.beta [pt (-1), pt 0, pt 1] then 2 else 1
  let rho' := (K.rho + t - 1) / t
  let tol := 1 / fl (10 ^ T.tol)
  let slabs := Array.ofFn (n := 2 * T.D + 1) fun i =>
    let y := (i.val : Int) - T.D
    let y₁ := y - bit k.inc
    let y₂ := -y - bit k.off
    let ab := accept (fun a b c => valid R T.D k K y a b c t rho')
      (propose k (T.P < y.natAbs) (fl t) tol (pt y₁) (if y₁ < 0 then pt y₁ else .empty) (if y₂ < 0 then .empty else pt y₂))
    select ab (needed ab)
  ⟨rho', Array.ofFn (n := 2 * R + 1) fun i =>
    cutBox (atY slabs T.D ((i.val : Int) - R) #[]) rho' (nextBox R k K ((i.val : Int) - R)), slabs⟩

/-- What is known at the start. -/
def Known.first (T : Tune) (R : Nat) (S : Start) : Known :=
  let rho := 2 ^ T.beta * S.M
  let x := 1 / fl (2 ^ T.beta)
  let z := fun (a : Int) => Float.ofInt a / fl S.d * x
  let ab := accept (fun a b _ => (a * S.d + b * S.lo).natAbs * S.M ≤ rho * S.d && (a * S.d + b * S.hi).natAbs * S.M ≤ rho * S.d)
    (propose halfKind false 1 0 ((((FloatArray.empty.push x).push (2 * z S.lo)).push x).push (2 * z S.hi)) .empty .empty)
  ⟨rho, Array.ofFn (n := 2 * R + 1) fun i =>
      if (i.val : Int) - R = S.y then (S.M, max S.lo.natAbs S.hi.natAbs * S.M / S.d) else (0, 0),
    Array.ofFn (n := 2 * T.D + 1) fun i => if (i.val : Int) - T.D = S.y then ab else #[]⟩

/-- What the search needs of one step number. -/
structure Entry where
  kind : Kind
  rho : Nat
  slabs : Array (Array Nat)
  guides : Array Guide

/-- What is known after `n` steps, and the entries for the steps before, latest first. -/
def build (T : Tune) (R : Nat) (r : Rule) (S : Start) : Nat → Known × List Entry
  | 0 => (Known.first T R S, [])
  | n + 1 =>
    let (K, l) := build T R r S n
    let K' := K.next T R (r n)
    (K', ⟨r n, K.rho, K.slabs, Array.ofFn (n := T.D + 2) fun i =>
      let y := -(i.val : Int)
      guide (r n) (if i.val ≤ T.P then T.cells else 16) (K'.points T R y) (atY K.slabs T.D (y - bit (r n).inc) #[])
        (atY K.slabs T.D (-y - bit (r n).off) #[])⟩ :: l)

/-- The bound for numbers divided by `S` that are off by at most `E (S - 1)` together. -/
def cutBound (rho S E : Nat) (ab : Array Nat) : Nat :=
  (rho + ab.foldl (fun z (n : Nat) => max z ((n : Int) - 1073741824).natAbs) 0 * (E * (S - 1))) / S

/-- What the search needs at a counter `y ≤ 0`: the guide, and normals with bounds for the two counters before. -/
structure Node where
  cells : ByteArray
  ab₁ : Array Nat
  ab₂ : Array Nat
  asp : Float
  half : Float
  c₁ : Int64
  c₂ : Int64

/-- Normals whose bound does not fit a word are left out. -/
def mkNode (g : Guide) (ab₁ ab₂ : Array Nat) (c₁ c₂ : Nat) : Node :=
  ⟨g.cells, if c₁ < 2 ^ 62 then ab₁ else #[], if c₂ < 2 ^ 62 then ab₂ else #[], g.asp, g.half, .ofNat c₁, .ofNat c₂⟩

/-- True if `|a x + b z| ≤ c` for normal number `i`, or if there is none.  The sum is taken modulo `2^64`, so a larger one
may pass too. -/
@[inline] def pass (ab : Array Nat) (c : Int64) (i : UInt8) (x z : Int64) : Bool :=
  if h : i.toNat + i.toNat + 1 < ab.size then
    ((ab[i.toNat + i.toNat].toInt64 - 1073741824) * x + (ab[i.toNat + i.toNat + 1].toInt64 - 1073741824) * z + c).toUInt64
      ≤ (c + c).toUInt64
  else true

/-- One step number: increment, offset and signs of the step, and the nodes for the counters `0, -1, ..`. -/
structure Level where
  inc : Nat
  off : Nat
  keep : Int64
  swap : Int64
  nodes : Array Node

/-- Two numbers in limbs of 32 bits, low limbs first; the top limbs carry the signs. -/
inductive Limbs where
  | top (f g : Int64)
  | cons (f g : Int64) (l : Limbs)

def Limbs.f : Limbs → Int
  | top a _ => a.toInt
  | cons a _ l => a.toInt + 4294967296 * l.f

def Limbs.g : Limbs → Int
  | top _ b => b.toInt
  | cons _ b l => b.toInt + 4294967296 * l.g

/-- `(p f + q g + c, r f + s g + d)`, for `|p| + |q|` and `|r| + |s|` up to `2^29`. -/
def Limbs.mul (p q r s : Int64) : @& Limbs → Int64 → Int64 → Limbs
  | cons f g l, c, d =>
    let a := p * f + q * g + c
    let b := r * f + s * g + d
    cons (a - (a >>> 32) * 4294967296) (b - (b >>> 32) * 4294967296) (mul p q r s l (a >>> 32) (b >>> 32))
  | top f g, c, d =>
    let a := p * f + q * g + c
    let b := r * f + s * g + d
    if -2147483648 ≤ a && a ≤ 2147483648 && -2147483648 ≤ b && b ≤ 2147483648 then top a b
    else cons (a - (a >>> 32) * 4294967296) (b - (b >>> 32) * 4294967296) (top (a >>> 32) (b >>> 32))

/-- `f` modulo `2^64`. -/
def Limbs.wordF : @& Limbs → Int64
  | top a _ => a
  | cons a _ l => a + 4294967296 * l.wordF

/-- `g` modulo `2^64`. -/
def Limbs.wordG : @& Limbs → Int64
  | top _ b => b
  | cons _ b l => b + 4294967296 * l.wordG

/-- `f / 2^(32 j + r)` modulo `2^64`, where `r < 32` and `c = 2^(32 - r)`. -/
def Limbs.cutF (r : Nat) (c : Int64) : Nat → @& Limbs → Int64
  | j, top a _ => .ofInt (a.toInt / 2 ^ (32 * j + r))
  | 0, cons a _ l => a >>> r.toInt64 + c * l.wordF
  | j + 1, cons _ _ l => cutF r c j l

/-- The same for `g`. -/
def Limbs.cutG (r : Nat) (c : Int64) : Nat → @& Limbs → Int64
  | j, top _ b => .ofInt (b.toInt / 2 ^ (32 * j + r))
  | 0, cons _ b l => b >>> r.toInt64 + c * l.wordG
  | j + 1, cons _ _ l => cutG r c j l

/-- A state: the counter plus `R`, and the numbers. -/
structure Item where
  Y : Nat
  n : Limbs

def Item.state (R : Nat) (a : Item) : State := ⟨(a.Y : Int) - R, a.n.f, a.n.g⟩

/-- The numbers `(p f + q g, r f + s g)` from the words `p + 2^32 q` and `r + 2^32 s`. -/
@[inline] def Limbs.apply (n : @& Limbs) (P Q : Int64) : Limbs :=
  let q := (P + 2147483648) >>> 32
  let s := (Q + 2147483648) >>> 32
  n.mul (P - q * 4294967296) q (Q - s * 4294967296) s 0 0

/-- The survivors below a state, through the levels of a block.  `Y` is the counter plus `R`, `(x, z)` are the cut numbers,
and `P`, `Q` hold the rows of the matrix that leads from the numbers at the top of the block to the present ones. -/
def expand (R : @& Nat) (t : @& Limbs) : @& List Level → Nat → Int64 → Int64 → Int64 → Int64 → Array Item → Array Item
  | [], Y, _, _, P, Q, acc => acc.push ⟨Y, t.apply P Q⟩
  | lv :: l, Y, x, z, P, Q, acc =>
    if h : Y ≤ R ∧ R - Y < lv.nodes.size then
      let n := lv.nodes[R - Y]
      let c := place n.asp n.half x z
      let acc := if pass n.ab₁ n.c₁ (n.cells.get! c) x (z + z) then
        expand R t l (Y - lv.inc) x (z + z) P (Q + Q) acc else acc
      let acc := if Y < R + lv.inc && pass n.ab₁ n.c₁ (n.cells.get! (c + 1)) x (z + z - lv.keep * x) then
        expand R t l (Y - lv.inc) x (z + z - lv.keep * x) P (Q + Q - lv.keep * P) acc else acc
      if Y + lv.off ≤ R && pass n.ab₂ n.c₂ (n.cells.get! (c + 2)) (lv.swap * (z + z - x)) x then
        expand R t l (R + R - lv.off - Y) (lv.swap * (z + z - x)) x (lv.swap * (Q + Q - P)) P acc else acc
    else
      let acc := expand R t l (Y - lv.inc) x (z + z) P (Q + Q) acc
      if Y ≤ R then
        expand R t l (R + R - lv.off - Y) (lv.swap * (z + z - x)) x (lv.swap * (Q + Q - P)) P
          (expand R t l (Y - lv.inc) x (z + z - lv.keep * x) P (Q + Q - lv.keep * P) acc)
      else acc

structure Block where
  shift : Nat
  levels : List Level

/-- An entry as a level, for numbers divided by `S` and off by at most `E (S - 1)`. -/
def Entry.level (D S E : Nat) (e : Entry) : Level :=
  let cs := e.slabs.map (cutBound e.rho S E)
  ⟨e.kind.inc.toNat, e.kind.off.toNat, .ofInt (sign e.kind.keepAdd), .ofInt (sign e.kind.swapAdd),
    Array.ofFn (n := D + 2) fun u =>
      let y₁ := -(u.val : Int) - bit e.kind.inc
      let y₂ := (u.val : Int) - bit e.kind.off
      mkNode (e.guides.getD u default) (atY e.slabs D y₁ #[]) (atY e.slabs D y₂ #[]) (atY cs D y₁ 0) (atY cs D y₂ 0)⟩

/-- Up to `k` entries as levels of a block, and the rest. -/
def levels (D S : Nat) : Nat → Nat → List Entry → List Level × List Entry
  | k + 1, E, e :: l =>
    let (a, b) := levels D S k (2 * E) l
    (e.level D S (2 * E) :: a, b)
  | _, _, l => ([], l)

/-- The entries in blocks; `n` is at least their number. -/
def blocks (T : Tune) : Nat → List Entry → List Block
  | n + 1, e :: l =>
    let s := e.rho.log2 - T.beta - T.p
    let (a, b) := levels T.D (2 ^ s) (min T.k 27 + 1) 2 (e :: l)
    ⟨s, a⟩ :: blocks T n b
  | _, _ => []

def expandAll (R : Nat) (b : Block) (a : Array Item) : Array Item :=
  let j := b.shift / 32
  let r := b.shift % 32
  let c := Int64.ofNat (2 ^ (32 - r))
  a.foldl (fun acc s => expand R s.n b.levels s.Y (s.n.cutF r c j) (s.n.cutG r c j) 1 4294967296 acc) #[]

/-- The search through the blocks, a chunk of states at a time; `last` decides about the survivors. -/
def search (R C : Nat) (last : Array Item → Bool) : List Block → Array Item → Bool
  | [], a => last a
  | b :: l, a =>
    let o := expandAll R b a
    let n := o.size / C + 1
    let w := o.size / n + 1
    o.isEmpty || (List.range n).all fun i => search R C last l (o.extract (i * w) ((i + 1) * w))

def Start.has (S : Start) (f g : Int) : Bool := 0 ≤ f && f ≤ S.M && S.lo * f ≤ S.d * g && S.d * g ≤ S.hi * f

/-- The state is no input, up to sign. -/
def Start.misses (S : Start) (s : State) : Bool := !(s.y == S.y && (S.has s.f s.g || S.has (-s.f) (-s.g)))

/-- The states in the boxes with odd `f ≥ q` and `g ≠ 0`. -/
def ends (q : Nat) (K : Known) : Array Item :=
  ((List.range K.box.size).flatMap fun (i : Nat) =>
    let B := K.box.getD i (0, 0)
    ((List.range (B.1 + 1)).filter fun f => f % 2 = 1 && q ≤ f).flatMap fun (f : Nat) =>
      (List.range B.2).flatMap fun (g : Nat) =>
        [(⟨i, .top (.ofInt f) (.ofInt (g + 1))⟩ : Item), ⟨i, .top (.ofInt f) (.ofInt (-(g + 1)))⟩]).toArray

/-- Part `i` of `N` of the search for runs of `n` steps that end with `|f| ≥ q` and `g ≠ 0`: after `e` blocks only the states
with `|g| mod N = i` are followed, and those that reach step 0 have to pass the test `last`.
It is false if a box at the end holds more than some `2^20` pairs. -/
def check (T : Tune) (r : Rule) (S : Start) (last : State → Bool) (n q e N i : Nat) : Bool :=
  let R := S.y.natAbs + n
  let (K, l) := build T R r S n
  let bs := blocks T n l
  K.box.all (fun B => B.1 * B.2 ≤ 2 ^ 20) &&
  search R T.chunk (fun a => search R T.chunk (fun a => a.all fun s => last (s.state R)) (bs.drop e)
    (a.filter fun s => s.n.g.natAbs % N = i)) (bs.take e) (ends q K)

/-- The standard inputs of `b` bits: `0 ≤ f ≤ 2^b`, `0 ≤ g ≤ f (1 + 2^-16)`, counter 0. -/
def Start.bits (b : Nat) : Start := ⟨0, 2 ^ b, 0, 65537, 65536⟩

/-- `check` for the standard inputs. -/
def checkBits (T : Tune) (r : Rule) (b n q e N i : Nat) : Bool := check T r (.bits b) (Start.bits b).misses n q e N i

end NistP.Inversion.Tree
