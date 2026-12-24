import Refine.LargeEngine.Statement.Base
import Rust.LargeEngineRing.Funs
/-! # The check rings

The paragraph on rings in section 5 of specs/large-engine.md, and the files poly.rs and check/ring.rs. An element of the tensor product of
the check ring with the ring of points has one lane for each coordinate of a point. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Polynomial Classical Refine.SeedEngine
open large_engine.base (Ring Planes)

/-! ## The rings -/
/-- The check ring and its element x. The ring modulo 2^104 has none. -/
def Chk : Ring → Type | .Bit => K | .Small => Lam 32 | .Wide => Lam 64 | _ => F
instance : (ρ : Ring) → CommRing (Chk ρ)
  | .Bit => inferInstanceAs (CommRing K) | .Small => inferInstanceAs (CommRing (Lam 32)) | .Wide => inferInstanceAs (CommRing (Lam 64))
  | .Q => inferInstanceAs (CommRing F) | .Huge => inferInstanceAs (CommRing F)
def ex : (ρ : Ring) → Chk ρ | .Bit => gen | .Small => genL 32 | .Wide => genL 64 | .Q => genF | .Huge => genF
/-- The element with these coefficients, and the coefficients of an element, each under the size. -/
def ofCoefs (ρ : Ring) (f : ℕ → ℤ) : Chk ρ := ∑ i ∈ range (degreeOf ρ), (f i : Chk ρ) * ex ρ ^ i
def coef (ρ : Ring) (y : Chk ρ) : ℕ → ℤ :=
  epsilon fun f => (∀ i, 0 ≤ f i ∧ f i < size ρ) ∧ (∀ i, degreeOf ρ ≤ i → f i = 0) ∧ ofCoefs ρ f = y
/-- The image of z. -/
def rootOf : (ρ : Ring) → Chk ρ | .Bit => zeta 8 | .Small => zetaL 8 32 | .Wide => zetaL 8 64 | .Q => 0 | .Huge => 0
/-- Node m, and whether an element meets one of the first 16 nodes in the residue field. -/
def knot (ρ : Ring) (m : ℕ) : Chk ρ := match ρ with | .Q => m | ρ => digits (ex ρ) m
def MeetsNode (ρ : Ring) (y : Chk ρ) : Prop := ∃ m < 16, ¬ IsUnit (y - knot ρ m)
/-- The weights of the nodes 0 to n - 1 at y. -/
def basisAt (ρ : Ring) (n : ℕ) (y : Chk ρ) : List (Chk ρ) := (List.range n).map (weightAt ((List.range n).map (knot ρ)) y)
/-- The next element of a stream. -/
def drawChk (ρ : Ring) (s : Source) : Option (Chk ρ × Source) :=
  (drawPlane ρ (bitsOf ρ) (degreeOf ρ) s).map fun x => (ofCoefs ρ fun i => (x.1.getD i 0 : ℕ), x.2)
/-- All coefficients vanish modulo 2^n or q. -/
def Vanishes (ρ : Ring) (y : Chk ρ) : Prop := ∀ i < degreeOf ρ, low ρ (bitsOf ρ) (coef ρ y i) = 0

/-- An element of the tensor product, lane by lane. Only the lanes under w are read. -/
abbrev Ten (ρ : Ring) := ℕ → Chk ρ
/-- The element whose coefficient t is the point in lane t. -/
def tensor (ρ : Ring) (g : Grid) : Ten ρ := fun c => ofCoefs ρ fun t => if t < g.count then g.val c t else 0
/-- The sum of the products lane by lane. -/
def pairing (ρ : Ring) (a b : Ten ρ) : Chk ρ := ∑ c ∈ range (coords ρ), a c * b c
/-- The value of a on the point with the coordinates f. -/
def applied (ρ : Ring) (a : Ten ρ) (f : ℕ → ℤ) : Chk ρ := pairing ρ a fun c => (f c : Chk ρ)
/-- a times 1 tensor y. -/
def scaled (ρ : Ring) (a : Ten ρ) (y : Pt ρ) : Ten ρ := fun d => ∑ c ∈ range (coords ρ), a c * (coord ρ (y * zed ρ ^ c) d : Chk ρ)
/-- The element of the check ring whose coordinates over the points are the coefficients of a. -/
def joinOf (ρ : Ring) (a : Ten ρ) : Chk ρ := pairing ρ (fun c => rootOf ρ ^ c) a
/-- The polynomial of x over the points, from the table in poly.rs. On residues nothing is taken down. -/
def minimal (ρ : Ring) : (Pt ρ)[X] := match ρ with
  | .Q => X ^ 11
  | ρ => X ^ 32 - ∑ i ∈ range 32, C (elem ρ fun c => ((nats (poly.MINIMAL.val[i]!).val).getD c 0 : ℕ)) * X ^ i
/-- The coordinates of y over the points. -/
def splitOf (ρ : Ring) (y : Chk ρ) : Grid := .ofPoints ρ (degreeOf ρ / coords ρ) fun i =>
  ((∑ k ∈ range (degreeOf ρ), C (coef ρ y k : Pt ρ) * X ^ k) %ₘ minimal ρ).coeff i
/-- Lane a + i of x at place first + step i, for i under count, among width places. -/
def spaced (x : Grid) (a count first step width : ℕ) : Grid :=
  ⟨x.planes, width, fun c t => if first ≤ t ∧ step ∣ t - first ∧ (t - first) / step < count then x.val c (a + (t - first) / step) else 0⟩
/-- A run of p lanes, and then minus this run. -/
def twice (x : Grid) (a p : ℕ) : Grid := ⟨x.planes, 2 * p, fun c t => if t < p then x.val c (a + t) else -x.val c (a + (t - p))⟩
/-- The products of points, lane by lane, and the points times y. -/
def Grid.mul (ρ : Ring) (g h : Grid) : Grid := .ofPoints ρ g.count fun t => g.point ρ 0 t * h.point ρ 0 t
def Grid.times (ρ : Ring) (g : Grid) (y : Pt ρ) : Grid := .ofPoints ρ g.count fun t => g.point ρ 0 t * y

/-- **The check rings.** No clause here says that they cover those of specs/large-engine.md, which reads modulo 2^17 what the code computes modulo
2^32. The size is zero, coefficients exist and are unique, the first 16 nodes have unit differences, and the image of z
is a root of the modulus of the points. -/
def CheckRings : Prop := ∀ ρ : Ring, ρ ≠ .Huge → (size ρ : Chk ρ) = 0 ∧ (∀ y, ofCoefs ρ (coef ρ y) = y) ∧
  (∀ f i, i < degreeOf ρ → coef ρ (ofCoefs ρ f) i = f i % size ρ) ∧ (∀ y i, degreeOf ρ ≤ i → coef ρ y i = 0) ∧
  (∀ i < 16, ∀ j < 16, i ≠ j → IsUnit (knot ρ i - knot ρ j)) ∧ modulus ρ (rootOf ρ) = 0

/-! ## Readings -/
/-- How the types of an instance of the trait Check read. -/
structure Sight (ρ : Ring) (L T S G U R : Type) where
  one : L → Chk ρ → Prop
  ten : T → Ten ρ → Prop
  sum : S → Ten ρ → Prop
  group : G → Grid → Prop
  turns : U → Grid → Prop
  room : R → Prop
/-- A word that stands for the value x, and the coordinates of a point. -/
def IsValue (ρ : Ring) (a : U64) (x : ℤ) : Prop := (ρ = .Q → a.val < q) ∧ (a.val : ZMod (size ρ)) = x
def AreValues (ρ : Ring) (a : Element) (f : ℕ → ℤ) : Prop := ∀ c < coords ρ, IsValue ρ a.val[c]! (f c)
/-- Two grids show the same points. -/
def Grid.Same (ρ : Ring) (g h : Grid) : Prop :=
  g.count = h.count ∧ ∀ c < coords ρ, ∀ t < g.count, (g.val c t : ZMod (size ρ)) = h.val c t

section
variable (ρ : Ring) {ty : UScalarTy}
/-- The lanes of the words are the coefficients of y. -/
def IsChk (d : ℕ) (l : List (UScalar ty)) (y : Chk ρ) : Prop := Reduced ρ l ∧ along (ex ρ) d (lane ρ l) = y
/-- The first lanes of the words are the values f, and the others are zero. -/
def Shows (count : ℕ) (l : List (UScalar ty)) (f : ℕ → ℤ) : Prop :=
  Reduced ρ l ∧ ∀ t < per ρ * l.length, see ρ l t = if t < count then (f t : ZMod (size ρ)) else 0
/-- Lane c of each entry. -/
def across (l : List (Array (UScalar ty) 8#usize)) (c : ℕ) : List (UScalar ty) := l.map (·.val[c]!)
end
/-- The points of g times z^c. -/
def turned (ρ : Ring) (g : Grid) (c d t : ℕ) : ℤ := coord ρ (zed ρ ^ c * g.point ρ 0 t) d

def readBit : Sight .Bit seed_engine.k.K (Array seed_engine.k.K 8#usize) (Array seed_engine.k.Wide 8#usize)
    (Array seed_engine.k.K 8#usize) (Array (Array (Array U64 9#usize) 8#usize) 8#usize) Unit where
  one a y := IsChk .Bit 256 a.val y
  ten a f := ∀ c < 8, IsChk .Bit 256 (a.val[c]!).val (f c)
  sum a f := ∀ c < 8, IsChk .Bit 512 (a.val[c]!).val (f c)
  group a g := g.count ≤ 256 ∧ ∀ c < 8, Shows .Bit g.count (a.val[c]!).val (g.val c)
  turns a g := g.count ≤ 512 ∧ ∀ c < 8, ∀ d < 8, Shows .Bit g.count ((a.val[c]!).val[d]!).val (turned .Bit g c d)
  room _ := True
def readPower (ρ : Ring) (ty : UScalarTy) : Sight ρ (Array (UScalar ty) 256#usize) (Array (poly.eight.Lanes (UScalar ty)) 256#usize)
    (alloc.vec.Vec (Array (poly.eight.Lanes (UScalar ty)) 512#usize)) (alloc.vec.Vec (poly.eight.Lanes (UScalar ty)))
    (alloc.vec.Vec (poly.eight.Lanes (UScalar ty))) (check.ring.Scratch (UScalar ty)) where
  one a y := IsChk ρ 256 a.val y
  ten a f := ∀ c < 8, IsChk ρ 256 (across a.val c) (f c)
  sum a f := ∃ s, a.val = [s] ∧ ∀ c < 8, IsChk ρ 512 (across s.val c) (f c)
  group a g := g.count ≤ 256 ∧ a.val.length = g.count ∧ ∀ c < 8, Shows ρ g.count (across a.val c) (g.val c)
  turns a g := g.count ≤ 512 ∧ a.val.length = 8 * g.count ∧
    ∀ c < 8, ∀ d < 8, Shows ρ g.count (across ((a.val.drop (c * g.count)).take g.count) d) (turned ρ g c d)
  room r := r.room.out.val.length = 512 ∧ r.room.room.val.length = 1024
def readQ : Sight .Q seed_engine.fq.F seed_engine.fq.F seed_engine.fq.F seed_engine.fq.F seed_engine.fq.F Unit where
  one a y := IsChk .Q 11 a.val y
  ten a f := IsChk .Q 11 a.val (f 0)
  sum a f := IsChk .Q 11 a.val (f 0)
  group a g := g.count ≤ 11 ∧ Shows .Q g.count a.val (g.val 0)
  turns a g := g.count ≤ 11 ∧ Shows .Q g.count a.val (g.val 0)
  room _ := True

/-! ## The trait Check -/
/-- **What the calls of Check compute.** Runs do not arise on residues, and only residues are inverted there. -/
class CheckLaws {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) (ρ : outParam Ring)
    (I : outParam (Sight ρ L T S G U R)) : Prop extends HeldLaws C.baseHeldInst ρ where
  computes : ρ ≠ .Huge
  ten_congr : ∀ a f g, (∀ c < coords ρ, f c = g c) → I.ten a f → I.ten a g
  sum_congr : ∀ a f g, (∀ c < coords ρ, f c = g c) → I.sum a f → I.sum a g
  group_congr : ∀ a g h, Grid.Same ρ g h → I.group a g → I.group a h
  turns_congr : ∀ a g h, Grid.Same ρ g h → I.turns a g → I.turns a h
  group_count : ∀ a g, I.group a g → g.count ≤ degreeOf ρ
  copies : (∀ a, C.SingleInst.coremarkerCopyInst.cloneInst.clone a = .ok a) ∧ ∀ a, C.TensorInst.coremarkerCopyInst.cloneInst.clone a = .ok a
  wipes : (∀ a, ∃ b, C.SingleInst.zeroizeZeroizeInst.zeroize a = .ok b) ∧ (∀ a, ∃ b, C.TensorInst.zeroizeZeroizeInst.zeroize a = .ok b) ∧
    (∀ a, ∃ b, C.SummedInst.zeroizeZeroizeInst.zeroize a = .ok b) ∧ (∀ a, ∃ b, C.GroupedInst.zeroizeZeroizeInst.zeroize a = .ok b) ∧
    ∀ a, ∃ b, C.TurnedInst.zeroizeZeroizeInst.zeroize a = .ok b
  zero_one : C.ZERO ⦃ r => I.one r 0 ⦄
  none : C.NONE ⦃ r => I.ten r 0 ⦄
  room : C.room ⦃ I.room ⦄
  plus : ∀ a b x y, I.one a x → I.one b y → C.plus a b ⦃ r => I.one r (x + y) ⦄
  times : ∀ a b x y, I.one a x → I.one b y → C.times a b ⦃ r => I.one r (x * y) ⦄
  add_value : ∀ a b x y s v, I.one a x → I.one b y → IsValue ρ s v → C.add_value a b s ⦃ r => I.one r (x + y * v) ⦄
  invert : ∀ a x, I.one a x → IsUnit x → (ρ = .Q → ∃ v : ℤ, x = v) → C.invert a ⦃ r => I.one r (Ring.inverse x) ⦄
  draw_one : ∀ st s y s', From st s → drawChk ρ s = some (y, s') → C.draw_one st ⦃ r st' => I.one r y ∧ From st' s' ⦄
  node : ∀ m : Usize, m.val < 16 → C.node m ⦃ r => I.one r (knot ρ m.val) ⦄
  is_node : ∀ a x, I.one a x → C.is_node a ⦃ r => (r = true ↔ MeetsNode ρ x) ⦄
  read : ∀ (p : Slice (UScalar ty)) (a : Usize), a.val + degreeOf ρ ≤ per ρ * p.val.length → a.val < 2 ^ 62 → Reduced ρ p.val →
    C.read p a ⦃ r => I.one r (ofCoefs ρ fun i => (lane ρ p.val (a.val + i) : ℕ)) ⦄
  write : ∀ (p : Slice (UScalar ty)) (a : Usize) b y, a.val + degreeOf ρ ≤ per ρ * p.val.length → a.val < 2 ^ 62 → Reduced ρ p.val → I.one b y →
    C.write p a b ⦃ r => Became ρ p.val r.val fun i =>
      see ρ p.val i + if a.val ≤ i ∧ i < a.val + degreeOf ρ then (coef ρ y (i - a.val) : ZMod (size ρ)) else 0 ⦄
  powers : C.powers ⦃ r => I.ten r fun c => rootOf ρ ^ c ⦄
  lane : ∀ a f (c : Usize), I.ten a f → c.val < coords ρ → C.lane a c ⦃ r => I.one r (f c.val) ⦄
  set_lane : ∀ a f (c : Usize) b y, I.ten a f → c.val < coords ρ → I.one b y → C.set_lane a c b ⦃ r => I.ten r (Function.update f c.val y) ⦄
  add_to : ∀ a b f g, I.ten a f → I.ten b g → C.add_to a b ⦃ r => I.ten r (f + g) ⦄
  shift : ∀ a f (t : Usize), I.ten a f → t.val < degreeOf ρ → C.shift a t ⦃ r => I.ten r fun c => f c * ex ρ ^ t.val ⦄
  sum : C.sum ⦃ r => I.sum r 0 ⦄
  add_lanewise : ∀ s a b m e f g, I.sum s e → I.ten a f → I.ten b g → I.room m →
    C.add_lanewise s a b m ⦃ r m' => I.sum r (e + f * g) ∧ I.room m' ⦄
  add_scaled_by : ∀ s a b m e x g, I.sum s e → I.one a x → I.ten b g → I.room m →
    C.add_scaled_by s a b m ⦃ r m' => I.sum r (e + x • g) ∧ I.room m' ⦄
  take : ∀ s e, I.sum s e → C.take s ⦃ r s' => I.ten r e ∧ I.sum s' 0 ⦄
  total : ∀ s e, I.sum s e → C.total s ⦃ r s' => I.one r (∑ c ∈ range (coords ρ), e c) ∧ I.sum s' 0 ⦄
  add_outer : ∀ a b p f y v, I.ten a f → I.one b y → AreValues ρ p v → C.add_outer a b p ⦃ r => I.ten r fun c => f c + y * v c ⦄
  group : ∀ x g (a count first step width : Usize), Holds ρ x g → g.planes = coords ρ → a.val + count.val ≤ g.count → 1 ≤ step.val →
    width.val ≤ degreeOf ρ → first.val + step.val * count.val < width.val + step.val →
    C.group x a count first step width ⦃ r => I.group r (spaced g a.val count.val first.val step.val width.val) ⦄
  whole : ∀ a g, I.group a g → C.whole a ⦃ r => I.ten r (tensor ρ g) ⦄
  point : ∀ a g (t : Usize), I.group a g → t.val < g.count → C.point a t ⦃ r => AreValues ρ r (g.val · t.val) ⦄
  turns : ∀ a g, I.group a g → C.turns a ⦃ r => I.turns r g ⦄
  product : ∀ a b o g h k, I.group a g → I.turns b h → I.group o k → h.count = g.count → k.count = g.count →
    C.product a b o ⦃ r => I.group r (g.mul ρ h) ⦄
  add_group : ∀ s a b m e x g, I.sum s e → I.one a x → I.group b g → I.room m →
    C.add_group s a b m ⦃ r m' => I.sum r (e + x • tensor ρ g) ∧ I.room m' ⦄
  run : ρ ≠ .Q → ∀ x g (a p : Usize), Holds ρ x g → g.planes = 8 → p.val = 128 ∨ p.val = 256 → a.val + p.val ≤ g.count →
    C.run x a p ⦃ r => I.turns r (twice g a.val p.val) ⦄
  add_run : ρ ≠ .Q → ∀ a f u h (i p : Usize) b v, I.ten a f → I.turns u h → p.val = 128 ∨ p.val = 256 → h.count = 2 * p.val → i.val ≤ p.val →
    AreValues ρ b v → C.add_run a u i p b ⦃ r => I.ten r (f + tensor ρ ((h.part i.val p.val).times ρ (elem ρ v))) ⦄
  run_at : ρ ≠ .Q → ∀ u h (i p : Usize), I.turns u h → p.val = 128 ∨ p.val = 256 → h.count = 2 * p.val → i.val ≤ p.val →
    C.run_at u i p ⦃ r => I.ten r (tensor ρ (h.part i.val p.val)) ⦄

/-- The four instances. -/
abbrev checkBit := base.Bit.Insts.Large_engineCheckRingCheckKArrayK8ArrayWide8ArrayK8ArrayArrayArrayU64988TupleU64
abbrev checkSmall :=
  base.Small.Insts.Large_engineCheckRingCheckArrayU32256ArrayLanesU32256VecArrayLanesU32512VecLanesU32VecLanesU32ScratchU32U32
abbrev checkWide :=
  base.Wide.Insts.Large_engineCheckRingCheckArrayU64256ArrayLanesU64256VecArrayLanesU64512VecLanesU64VecLanesU64ScratchU64U64
abbrev checkQ := base.Q.Insts.Large_engineCheckRingCheckFFFFFTupleU32
/-- **All four rings meet the laws.** -/
def CheckLawful : Prop := Words64 → CheckLaws checkBit .Bit readBit ∧ CheckLaws checkSmall .Small (readPower .Small .U32) ∧
  CheckLaws checkWide .Wide (readPower .Wide .U64) ∧ CheckLaws checkQ .Q readQ

/-- A claim for each instance that meets the laws. -/
def EachCheck (P : {Self L T S G U R : Type} → {ty : UScalarTy} → check.ring.Check Self L T S G U R (UScalar ty) → (ρ : Ring) →
    Sight ρ L T S G U R → Prop) : Prop :=
  ∀ {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) ρ I [CheckLaws C ρ I], P C ρ I

/-- **The calls on top of the trait.** denominators gives what basis needs for up to 15 nodes. -/
def OnRings : Prop := EachCheck fun C ρ I =>
  (∀ a b x y, I.one a x → I.one b y → check.ring.minus C a b ⦃ r => I.one r (x - y) ⦄) ∧
  (∀ a x, I.one a x → check.ring.split C a ⦃ r => Holds ρ r (splitOf ρ x) ⦄ ∧ check.ring.vanishes C a ⦃ r => (r = true ↔ Vanishes ρ x) ⦄) ∧
  (∀ a f, I.ten a f → (∀ p v, AreValues ρ p v → check.ring.embed C a p ⦃ r => I.one r (applied ρ f v) ⦄) ∧
    (∀ p y, IsElem ρ p y → check.ring.scale C a p ⦃ r => I.ten r (scaled ρ f y) ⦄) ∧
    ∀ b g m, I.ten b g → I.room m → check.ring.join C a b m ⦃ r m' => I.one r (pairing ρ f g) ∧ I.room m' ⦄) ∧
  ∀ n : Usize, n.val ≤ 15 → check.ring.denominators C n ⦃ d => d.val.length = n.val ∧
    ∀ a x, I.one a x → check.ring.basis C d.deref a ⦃ r => List.Forall₂ I.one r.val (basisAt ρ n.val x) ⦄ ⦄

end Refine.LargeEngine
