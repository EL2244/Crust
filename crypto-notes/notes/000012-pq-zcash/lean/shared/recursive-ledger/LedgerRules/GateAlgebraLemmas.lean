import LedgerRules.GameSyntax
/-! Gates. Facts are written once over a gate algebra: val gives the Bool function, any term algebra
    gives the circuit, Hom links them. A hash input is a list of words; a number word is four 64-bit limbs. -/
namespace LedgerRules.ChainCircuits

/-- W word wires, N 64-bit wires, B bit wires. -/
structure Alg (W N B : Type) where
  H : Nat → List W → W
  Hb : B → Nat → Nat → List W → W   -- tag chosen by a bit
  nd : Nat → B → W → W → W          -- path step: bit, current, sibling
  pk : N → N → N → N → W
  cN : UInt64 → N
  cB : Bool → B
  sel : B → W → W → W
  selN : B → N → N → N
  ltW : W → W → B
  lt : N → N → B
  (add sub : N → N → N)
  bits : List B → N                 -- lowest first
  odd : N → B
  (and or : B → B → B)
  not : B → B

def limbs (a b c d : UInt64) : Nat := a.toNat + 2^64 * b.toNat + 2^128 * c.toNat + 2^192 * d.toNat
def limbsF (a b c d : UInt64) : Nat :=
  if b = 0 ∧ c = 0 ∧ d = 0 then a.toNat else a.toNat + 2^64 * b.toNat + 2^128 * c.toNat + 2^192 * d.toNat
@[csimp] theorem limbs_fast : @limbs = @limbsF := by funext a b c d; unfold limbs limbsF; split <;> simp_all
def ofBits (bs : List Bool) : Nat := bs.foldr (fun b n => 2 * n + b.toNat) 0

def val (o : Ops W) : Alg W UInt64 Bool where
  H := o.H
  Hb b s t xs := o.H (if b then s else t) xs
  nd t b c s := o.H t (if b then [s, c] else [c, s])
  pk a b c d := o.num (limbs a b c d)
  cN x := x
  cB b := b
  sel b x y := if b then x else y
  selN b x y := if b then x else y
  ltW := o.lt
  lt x y := x < y
  add x y := x + y
  sub x y := x - y
  bits bs := .ofNat (ofBits bs)
  odd n := n % 2 == 1
  and := (· && ·)
  or := (· || ·)
  not := (!·)

/-- A check under a gate g: g implies the equation. -/
inductive Chk (W N B : Type) | eqW (g : B) (x y : W) | eqN (g : B) (x y : N) | isT (g b : B)
def Chk.ok [DecidableEq W] : Chk W UInt64 Bool → Bool
  | eqW g x y => !g || x == y | eqN g x y => !g || x == y | isT g b => !g || b

structure Fn (W N B W' N' B' : Type) where (w : W → W') (n : N → N') (b : B → B')
def Chk.map (f : Fn W N B W' N' B') : Chk W N B → Chk W' N' B'
  | eqW g x y => eqW (f.b g) (f.w x) (f.w y) | eqN g x y => eqN (f.b g) (f.n x) (f.n y) | isT g b => isT (f.b g) (f.b b)

structure Hom (f : Fn W N B W' N' B') (A : Alg W N B) (A' : Alg W' N' B') : Prop where
  H : ∀ t xs, f.w (A.H t xs) = A'.H t (xs.map f.w)
  Hb : ∀ b s t xs, f.w (A.Hb b s t xs) = A'.Hb (f.b b) s t (xs.map f.w)
  nd : ∀ t b c s, f.w (A.nd t b c s) = A'.nd t (f.b b) (f.w c) (f.w s)
  pk : ∀ a b c d, f.w (A.pk a b c d) = A'.pk (f.n a) (f.n b) (f.n c) (f.n d)
  cN : ∀ x, f.n (A.cN x) = A'.cN x
  cB : ∀ x, f.b (A.cB x) = A'.cB x
  sel : ∀ b x y, f.w (A.sel b x y) = A'.sel (f.b b) (f.w x) (f.w y)
  selN : ∀ b x y, f.n (A.selN b x y) = A'.selN (f.b b) (f.n x) (f.n y)
  ltW : ∀ x y, f.b (A.ltW x y) = A'.ltW (f.w x) (f.w y)
  lt : ∀ x y, f.b (A.lt x y) = A'.lt (f.n x) (f.n y)
  add : ∀ x y, f.n (A.add x y) = A'.add (f.n x) (f.n y)
  sub : ∀ x y, f.n (A.sub x y) = A'.sub (f.n x) (f.n y)
  bits : ∀ bs, f.n (A.bits bs) = A'.bits (bs.map f.b)
  odd : ∀ x, f.b (A.odd x) = A'.odd (f.n x)
  and : ∀ x y, f.b (A.and x y) = A'.and (f.b x) (f.b y)
  or : ∀ x y, f.b (A.or x y) = A'.or (f.b x) (f.b y)
  not : ∀ x, f.b (A.not x) = A'.not (f.b x)

abbrev Path (W B : Type) := List (B × W)
section
variable {W N B : Type} (A : Alg W N B)
def Alg.n2 (x y : N) : W := A.pk x y (A.cN 0) (A.cN 0)
def Alg.n (x : N) : W := A.n2 x (A.cN 0)
def Alg.z : W := A.n (A.cN 0)
def Alg.tt : B := A.cB true
def Alg.le (a b : N) : B := A.not (A.lt b a)
def Alg.inc (a : N) : N := A.add a (A.cN 1)
def Alg.climb (t : Nat) (x : W) (p : Path W B) : W := p.foldl (fun c s => A.nd t s.1 c s.2) x
end
end LedgerRules.ChainCircuits
