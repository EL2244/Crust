import NistP.Inversion.Divstep

/-!
# A checker for step-count certificates

A step is one of three linear maps of `(f, g)`, chosen by the sign of the counter and the parity of `g`.
Forget the parity: a family of sets `K(c, y) ⊆ ℝ²`, one for each phase `c` of a periodic rule and each
counter value `y`, is *invariant at rate `L`* if `L` times each map allowed at `(c, y)` takes `K(c, y)`
into the set of the next phase and counter.  Then `L^n (f, g) / M ∈ K` after `n` steps from a start in
`M K(0, 0)`, and as soon as `L^n / M` is large enough no integer point with `f ≠ 0`, `g ≠ 0` is left.
(Convex hulls over all branches are the method of Wuille, Maxwell and O'Connor, "Bounds on divsteps
iterations in safegcd", 2021, as described in ePrint 2021/549; that work computes the hulls for one
input size at a time.  Invariant families are the "stable hulls" of Bernstein, Chen, Harrison, Huang,
Maxwell, Wang, Wuille and Yang, "Accelerating and verifying constant-time modular inversion",
EUROCRYPT 2026, section 4, checked in HOL Light for the half-delta rule.)

Here each set is an intersection of symmetric slabs `|a x + b z| ≤ c`.  That a slab follows from a list
of slabs is shown by two neighbours of the list (`pairImplies`), so the checker never needs convexity,
vertices or the order of the list: a badly ordered list only makes it refuse.  For `|y| > D` the sets are
boxes that grow and shrink geometrically.

This file is executable and imports no library; `HullSound.lean` proves the checker sound.
-/
namespace NistP.Inversion

/-- The set `|a x + b z| ≤ c`. -/
structure Slab where
  a : Int
  b : Int
  c : Nat

/-- An intersection of slabs. -/
abbrev Poly := List Slab

def Slab.cross (s t : Slab) : Nat := (Int.sub (Int.mul s.a t.b) (Int.mul s.b t.a)).natAbs

/-- The slab `w` contains the intersection of `s` and `t`: write the normal of `w` in those of `s`, `t`. -/
def pairImplies (s t w : Slab) : Bool :=
  Nat.ble (Nat.add (Nat.mul (w.cross t) s.c) (Nat.mul (s.cross w) t.c)) (Nat.mul (s.cross t) w.c)
    && Nat.blt 0 (s.cross t)

/-- Try the consecutive pairs of `s :: ts` and at last the pair (last, `first`). -/
def anyPair (w first : Slab) : Slab → List Slab → Bool
  | s, [] => pairImplies s first w
  | s, t :: ts => pairImplies s t w || anyPair w first t ts

/-- `P ⊆ w`, shown by two neighbours in `P`. -/
def Poly.implies : Poly → Slab → Bool
  | [], _ => false
  | s :: ts, w => anyPair w s s ts

/-- The map `(x, z) ↦ (A / B) · (p x + q z, r x + s z)` takes `P` into `Q`. -/
def Poly.maps (P : Poly) (A B : Nat) (p q r s : Int) (Q : Poly) : Bool :=
  Q.all fun w => P.implies ⟨A * (w.a * p + w.b * r), A * (w.a * q + w.b * s), B * w.c⟩

/-- No point of `P` has `d |x| ≥ u` and `d |z| ≥ v`. -/
def Poly.excludes (P : Poly) (u v d : Nat) : Bool :=
  (P.any (fun s => decide (0 ≤ s.a * s.b) && Nat.blt (s.c * d) (s.a.natAbs * u + s.b.natAbs * v)) &&
   P.any (fun s => decide (s.a * s.b ≤ 0) && Nat.blt (s.c * d) (s.a.natAbs * u + s.b.natAbs * v)))
  || (Nat.blt 0 u && P.implies ⟨d, 0, u - 1⟩) || (Nat.blt 0 v && P.implies ⟨0, d, v - 1⟩)

/-- The sets of one phase: `polys` for `y = -D, .., D`; `fp`, `gp` bound `T |x|`, `T |z|` at `y = D + 1`, and
`fm`, `gm` at `y = -D - 1`. -/
structure Phase where
  kind : Kind
  polys : List Poly
  fp : Nat
  gp : Nat
  fm : Nat
  gm : Nat

instance : Inhabited Phase := ⟨⟨halfKind, [], 0, 0, 0, 0⟩⟩

/-- A certificate: the rate `L = A / B`, the range `D`, the ratios `α = up / E ≥ 1 ≥ β = down / E` and the
unit `1 / T` of the boxes, and the phases. -/
structure Cert where
  A : Nat
  B : Nat
  D : Nat
  T : Nat
  E : Nat
  up : Nat
  down : Nat
  phases : List Phase

namespace Cert
variable (C : Cert)

/-- The phase of step number `k`. -/
def phase (k : Nat) : Phase := C.phases.getD (k % C.phases.length) default

/-- The box `T |x| ≤ F (i / E)^m`, `T |z| ≤ G (j / E)^m`. -/
def box (F i G j m : Nat) : Poly :=
  [⟨(C.T * C.E ^ m : Nat), 0, F * i ^ m⟩, ⟨0, (C.T * C.E ^ m : Nat), G * j ^ m⟩]

/-- The set `K(p, y)`. -/
def polyAt (p : Phase) (y : Int) : Poly :=
  if (C.D : Int) < y then C.box p.fp C.up p.gp C.down (y - C.D - 1).toNat
  else if y < -(C.D : Int) then C.box p.fm C.down p.gm C.up (-y - C.D - 1).toNat
  else p.polys.getD (y + C.D).toNat []

/-- All maps allowed at counter `y` in phase `p` lead into the sets of the next phase `p'`. -/
def checkState (p p' : Phase) (y : Int) : Bool :=
  (C.polyAt p y).maps C.A (2 * C.B) 2 0 0 1 (C.polyAt p' (y + bit p.kind.inc)) &&
  if 0 ≤ y then
    (C.polyAt p y).maps C.A (2 * C.B) 0 2 (sign p.kind.swapAdd) 1 (C.polyAt p' (-y - bit p.kind.off))
  else
    (C.polyAt p y).maps C.A (2 * C.B) 2 0 (sign p.kind.keepAdd) 1 (C.polyAt p' (y + bit p.kind.inc))

/-- `x` if the flag is set, else `E`: the numerator of `(x / E)^flag`. -/
def pick (b : Bool) (x : Nat) : Nat := if b then x else C.E

/-- The maps between boxes, for all boxes at once. -/
def checkTails (p p' : Phase) : Bool :=
  decide (C.A * p.fp * C.E ≤ C.B * p'.fp * C.pick p.kind.inc C.up) &&
  decide (C.A * p.gp * C.E ≤ 2 * C.B * p'.gp * C.pick p.kind.inc C.down) &&
  decide (C.A * p.gp * C.E ≤ C.B * p'.fm * C.pick p.kind.off C.down) &&
  decide (C.A * (p.fp + p.gp) * C.E ≤ 2 * C.B * p'.gm * C.pick p.kind.off C.up) &&
  decide (C.A * p.fm * C.pick p.kind.inc C.down ≤ C.B * p'.fm * C.E) &&
  decide (C.A * (p.fm + p.gm) * C.pick p.kind.inc C.up ≤ 2 * C.B * p'.gm * C.E)

def checkPhase (k : Nat) : Bool :=
  C.checkTails (C.phase k) (C.phase (k + 1)) &&
  (List.range (2 * C.D + 2)).all fun i => C.checkState (C.phase k) (C.phase (k + 1)) (i - C.D - 1)

def checkNumbers : Bool :=
  decide (0 < C.B) && decide (0 < C.T) && decide (0 < C.down) && decide (C.down ≤ C.E) &&
  decide (C.E ≤ C.up) && decide (0 < C.phases.length)

/-- The family of sets is invariant at rate `A / B`. -/
def check : Bool := C.checkNumbers && (List.range C.phases.length).all C.checkPhase

/-- The points `(d, lo) / e` and `(d, hi) / e` lie in `K(0, 0)`. -/
def checkStart (lo hi : Int) (d e : Nat) : Bool :=
  (C.polyAt (C.phase 0) 0).all fun s =>
    decide ((s.a * d + s.b * lo).natAbs ≤ s.c * e) && decide ((s.a * d + s.b * hi).natAbs ≤ s.c * e)

/-- A binary search (not trusted) for the first `m < 2^k` with `x (down / E)^m < y`. -/
def firstBelow (x y : Nat) : Nat → Nat → Nat
  | 0, m => m
  | k + 1, m =>
    bif Nat.blt (x * C.down ^ (m + 2 ^ k - 1)) (y * C.E ^ (m + 2 ^ k - 1)) then firstBelow x y k m
    else firstBelow x y k (m + 2 ^ k)

/-- No box `T |shrinking| ≤ S β^m`, `T |growing| ≤ G α^m` has a point with `d |shrinking| ≥ s` and
`d |growing| ≥ g`: from `m₀` on the first fails, before `m₀` the second. -/
def tailExcludes (S G s g d m₀ : Nat) : Bool :=
  decide (S * C.down ^ m₀ * d < s * C.T * C.E ^ m₀) &&
  (m₀ == 0 || decide (G * C.up ^ (m₀ - 1) * d < g * C.T * C.E ^ (m₀ - 1)))

/-- No set of the phase `p` has a point with `d |x| ≥ u` and `d |z| ≥ v`. -/
def excludes (p : Phase) (u v d : Nat) : Bool :=
  C.tailExcludes p.gp p.fp v u d (C.firstBelow (p.gp * d) (v * C.T) 11 0) &&
  C.tailExcludes p.fm p.gm u v d (C.firstBelow (p.fm * d) (u * C.T) 11 0) &&
  (List.range (2 * C.D + 1)).all fun i => (p.polys.getD i []).excludes u v d

/-- After `n` steps from a start of size `M`, no state has `|f| ≥ q` and `|g| ≥ q'`. -/
def final (n M q q' : Nat) : Bool :=
  C.excludes (C.phase n) (q * C.A ^ n) (q' * C.A ^ n) (C.B ^ n * M)

end Cert

end NistP.Inversion
