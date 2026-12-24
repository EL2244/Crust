import NistP.Inversion.Divstep

/-!
# Guesses for the compiled backward search

Convex hulls in floating point propose the inequalities that `Tree.lean` checks in integers, and tell which of them
to try on a state.  Nothing here is trusted, and nothing is proved about it: a bad guess is refused or weakens a test.

A list of normals `(a, b)` is stored as the numbers `a + 2^30, b + 2^30`, in the order of the edges of a half turn.
Points are pairs of entries of a `FloatArray`, scaled so that the inequalities read `|a x + b z| ≤ 1`.
-/
namespace NistP.Inversion.Tree

/-- A proposed normal, a weaker one to fall back on, and for each kind of predecessor the place where to look for
two normals that imply it. -/
structure Cand where
  a : Nat
  b : Nat
  a' : Nat
  b' : Nat
  h₁ : Nat
  h₂ : Nat
  h₃ : Nat

/-- For the directions of a state, in cells of four bytes: which normal to try on each of the three predecessors.
`asp` is the ratio of height to width of the set, `half` is half the number of cells. -/
structure Guide where
  cells : ByteArray
  asp : Float
  half : Float

instance : Inhabited Guide := ⟨⟨.empty, 1, 0⟩⟩

@[inline] def fl (n : Nat) : Float := n.toUInt64.toFloat

def two30 : Float := 1073741824

@[inline] def unpack (ab : Array Nat) : FloatArray := ab.foldl (fun o n => o.push (fl n - two30)) .empty

@[inline] def sg (b : Bool) : Float := if b then 1 else -1

@[inline] def value (p : @& FloatArray) (i : Nat) (x z : Float) : Float :=
  (p.get! (2 * i) * x + p.get! (2 * i + 1) * z).abs

def climbFrom (p : @& FloatArray) (m : Nat) (x z : Float) : Nat → Nat → Float → Nat
  | 0, i, _ => i
  | n + 1, i, v =>
    let j := if i + 1 < m then i + 1 else 0
    let w := value p j x z
    if w > v then climbFrom p m x z n j w else
    let k := if i == 0 then m - 1 else i - 1
    let w := value p k x z
    if w > v then climbFrom p m x z n k w else
    let j := if j + 1 < m then j + 1 else 0
    let w := value p j x z
    if w > v then climbFrom p m x z n j w else
    let k := if k == 0 then m - 1 else k - 1
    let w := value p k x z
    if w > v then climbFrom p m x z n k w else i

/-- The index near `i` with the largest `|p_i . (x, z)|`. -/
@[inline] def climb (p : @& FloatArray) (x z : Float) (i : Nat) : Nat :=
  climbFrom p (p.size / 2) x z (p.size / 2) i (value p i x z)

def bestFrom (p : @& FloatArray) (x z : Float) : Nat → Nat → Float → Nat
  | 0, i, _ => i
  | k + 1, i, v => let w := value p k x z; if w > v then bestFrom p x z k k w else bestFrom p x z k i v

/-- The index with the largest `|p_i . (x, z)|`. -/
@[inline] def best (p : @& FloatArray) (x z : Float) : Nat := bestFrom p x z (p.size / 2) 0 (-1)

/-- Vertex `i` lies on the edges `i` and `i + 1`. -/
def vertices (ab : Array Nat) : FloatArray := Id.run do
  let n := unpack ab
  let m := n.size / 2
  let mut o := FloatArray.empty
  for i in [0:m] do
    let a := n.get! (2 * i)
    let b := n.get! (2 * i + 1)
    let c := if i + 1 < m then n.get! (2 * i + 2) else -n.get! 0
    let d := if i + 1 < m then n.get! (2 * i + 3) else -n.get! 1
    let e := a * d - b * c
    o := (o.push ((d - b) / e)).push ((a - c) / e)
  return o

/-- `u / v` in floating point. -/
def ratio (u v : Nat) : Float :=
  let e := v.log2 + 60 - u.log2
  Float.scaleB (fl ((u <<< e) / v)) (-(e : Int))

/-- Points whose hull, with their negatives, holds a set given by a box and normals. -/
def points (F G rho : Nat) (ab : Array Nat) : FloatArray :=
  if F == 0 || G == 0 then .empty
  else if 4 ≤ ab.size then vertices ab
  else (((FloatArray.empty.push (ratio F rho)).push (-ratio G rho)).push (ratio F rho)).push (ratio G rho)

/-- The images of `p` under a matrix, appended to `o`. -/
def images (o p : FloatArray) (a b c d : Float) : FloatArray := Id.run do
  let mut o := o
  for i in [0:p.size / 2] do
    let x := p.get! (2 * i)
    let z := p.get! (2 * i + 1)
    o := (o.push (a * x + b * z)).push (c * x + d * z)
  return o

/-- Pops the last index while its point is not a corner, within `tol`, between the one before and `(x, z)`. -/
def popFlat (q : @& FloatArray) (tol x z : Float) : Nat → Array Nat → Array Nat
  | 0, xs => xs
  | n + 1, xs =>
    if xs.size < 2 then xs else
    let a := xs[xs.size - 2]!
    let b := xs[xs.size - 1]!
    let e := q.get! (2 * a) * z - q.get! (2 * a + 1) * x
    if e > 0 && q.get! (2 * a) * q.get! (2 * b + 1) - q.get! (2 * a + 1) * q.get! (2 * b) +
      (q.get! (2 * b) * z - q.get! (2 * b + 1) * x) ≤ e * (1 + tol) then popFlat q tol x z n xs.pop else xs

/-- Half a turn of the hull of the points and their negatives, from a vertex to its negative.  Vertices that stand
out by less than `tol` are left out.  For at most 4096 points. -/
def hull (p : FloatArray) (tol : Float) : FloatArray :=
  let m := p.size / 2
  let keys := (Array.ofFn (n := m) fun i =>
    let x := p.get! (2 * i.val)
    let z := p.get! (2 * i.val + 1)
    (((if x < 0 then -z else z) / (x.abs + z.abs) + 1) * 562949953421312.0).toUInt64.toNat * 4096 + i.val).qsort (· < ·)
  let q := keys.foldl (fun (q : FloatArray) k =>
    let x := p.get! (2 * (k % 4096))
    let z := p.get! (2 * (k % 4096) + 1)
    if x < 0 then (q.push (-x)).push (-z) else (q.push x).push z) .empty
  let s := best q 1 0
  let q := images q q (-1) 0 0 (-1)
  let xs := (m + 1).fold (fun j _ xs => (popFlat q tol (q.get! (2 * (s + j))) (q.get! (2 * (s + j) + 1)) m xs).push (s + j)) #[]
  xs.foldl (fun o i => (o.push (q.get! (2 * i))).push (q.get! (2 * i + 1))) .empty

/-- The indices of the normals that the others do not imply, in their order. -/
def needed (ab : Array Nat) : Array Nat :=
  let q := unpack ab
  let m := q.size / 2
  let s := best q 1 0
  let q := images q q (-1) 0 0 (-1)
  let xs := (m + 1).fold (fun j _ xs => (popFlat q 1e-13 (q.get! (2 * (s + j))) (q.get! (2 * (s + j) + 1)) m xs).push (s + j)) #[]
  if m < 3 then Array.range m else xs.pop.filterMap (fun i => if m ≤ i then some (i - m) else none) ++ xs.pop.filter (· < m)

/-- The hull, with the tolerance doubled up to 20 times until half a turn has at most 256 edges. -/
def hullShort (p : FloatArray) (tol : Float) : FloatArray := Id.run do
  let mut t := tol
  let mut h := hull p t
  for _ in [0:20] do
    if h.size ≤ 514 then break
    t := 2 * t
    h := hull p t
  return h

@[inline] def store (a : Float) : Nat := (a.round + two30).toUInt64.toNat

/-- Candidates from the edges of the hull of the images of three sets of points, or of the box around them. -/
def propose (k : Kind) (axes : Bool) (t tol : Float) (p₁ p₂ p₃ : FloatArray) : Array Cand := Id.run do
  let u := t / 2
  let sk := sg k.keepAdd
  let ss := sg k.swapAdd
  let all := images (images (images .empty p₁ t 0 0 u) p₂ t 0 (sk * u) u) p₃ 0 t (ss * u) u
  if all.size == 0 then return #[⟨2147483647, 1073741824, 0, 0, 0, 0, 0⟩, ⟨1073741824, 2147483647, 0, 0, 0, 0, 0⟩]
  let X := value all (best all 1 0) 1 0
  let Z := value all (best all 0 1) 0 1
  let h := if axes then (((((FloatArray.empty.push X).push (-Z)).push X).push Z).push (-X)).push Z else hullShort all tol
  let mu := (X + Z) / 2
  let mut o : Array Cand := #[]
  let mut i₁ := 0
  let mut i₂ := 0
  let mut i₃ := 0
  for e in [0:h.size / 2 - 1] do
    let x := h.get! (2 * e)
    let z := h.get! (2 * e + 1)
    let x' := h.get! (2 * e + 2)
    let z' := h.get! (2 * e + 3)
    let a := z' - z
    let b := x - x'
    i₁ := if e == 0 then best p₁ (t * a) (u * b) else climb p₁ (t * a) (u * b) i₁
    i₂ := if e == 0 then best p₂ (t * a + sk * u * b) (u * b) else climb p₂ (t * a + sk * u * b) (u * b) i₂
    i₃ := if e == 0 then best p₃ (ss * u * b) (t * a + u * b) else climb p₃ (ss * u * b) (t * a + u * b) i₃
    let v₁ := if p₁.size == 0 then 0 else value p₁ i₁ (t * a) (u * b)
    let v₂ := if p₂.size == 0 then 0 else value p₂ i₂ (t * a + sk * u * b) (u * b)
    let v₃ := if p₃.size == 0 then 0 else value p₃ i₃ (ss * u * b) (t * a + u * b)
    let v := max v₁ (max v₂ v₃)
    let c := min ((1 - mu) / v) ((two30 - 1) / max a.abs b.abs)
    let c' := c * (1 - 16 * mu)
    o := o.push ⟨store (a * c), store (b * c), store (a * c'), store (b * c'), i₁, i₂, i₃⟩
  return o

/-- Whether `rho` is halved at the next step. -/
def halves (beta : Nat) (ps : List FloatArray) : Bool :=
  ps.all fun p => p.size == 0 || max (value p (best p 1 0) 1 0) (value p (best p 0 1) 0 1) * fl (2 ^ beta) < 1.5

/-- The places of the vertices with the largest `|x|` and the largest `|z|`. -/
def extremes (ab : Array Nat) : Nat × Nat := let v := vertices ab; (best v 1 0, best v 0 1)

def guideFrom (n₁ n₂ : @& FloatArray) (sk ss asp cells : Float) : Nat → Float → Nat → Nat → Nat → ByteArray → ByteArray
  | 0, _, _, _, _, o => o
  | n + 1, c, i₁, i₂, i₃, o =>
    let t := (2 * c + 1) / cells - 1
    let x := 1 - t.abs
    let z := 2 * t * asp
    let i₁ := climb n₁ x z i₁
    let i₂ := climb n₁ x (z - sk * x) i₂
    let i₃ := climb n₂ (ss * (z - x)) x i₃
    guideFrom n₁ n₂ sk ss asp cells n (c + 1) i₁ i₂ i₃
      ((((o.push i₁.toUInt8).push i₂.toUInt8).push i₃.toUInt8).push 0)

/-- The guide for a set with the points `p`, whose predecessors have the normals `ab₁` and `ab₂`. -/
def guide (k : Kind) (cells : Nat) (p : FloatArray) (ab₁ ab₂ : Array Nat) : Guide :=
  if p.size == 0 then default else
  let asp := value p (best p 0 1) 0 1 / value p (best p 1 0) 1 0
  let n₁ := unpack ab₁
  let n₂ := unpack ab₂
  ⟨guideFrom n₁ n₂ (sg k.keepAdd) (sg k.swapAdd) asp (fl cells) (cells + 1) 0 (best n₁ 0 1) (best n₁ 0 1) (best n₂ 1 0)
    (.emptyWithCapacity (4 * cells + 4)), asp, fl cells / 2⟩

/-- The place in the guide for the direction of `(x, z)`. -/
@[inline] def place (asp half : Float) (x z : Int64) : Nat :=
  let m := x >>> 63
  let v := ((z ^^^ m) - m).toFloat
  let c := (v / (((x ^^^ m) - m).toFloat * asp + v.abs) * half + half).toUInt64
  (c <<< 2).toNat

end NistP.Inversion.Tree
