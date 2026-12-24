import NistP.Cert.Shell.Run
import NistP.Cert.Shell.Ideal
import NistP.Spec.P384
import NistP.Formulas.Repr
/-!
# P-384: formats of numbers and points in words, and specifications of functions on them

A specification speaks of a function from lists of words to lists of words; `sub x o k` are the `k` words
of `x` from `o` on.  Bytes are held one to a word.
-/
namespace NistP.Shell.P384
open Isa

abbrev C : Curve := P384

/-- The number that six words stand for. -/
abbrev lv : List W → Nat := val 64

/-- Class 1 ("tight") is canonical; the others ("loose") are any six words. -/
def Cls (m : Nat) (a : List W) : Prop := m ≤ 1 → lv a < C.p

/-- The canonical representation. -/
def Can (a : List W) : Prop := lv a < C.p

theorem Cls.mono {i j : Nat} {a : List W} (h : Cls i a) (hij : i ≤ j) : Cls j a := fun w => h (by omega)
theorem Can.cls {a : List W} (h : Can a) : Cls 1 a := fun _ => h
theorem Can.lt {a : List W} (h : Can a) : lv a < C.p := h

/-- The field element that limbs stand for. -/
def fe (a : List W) : C.F := (lv a : Nat)
/-- The field element that words stand for. -/
def fw (a : List W) : C.F := (wv a : Nat)
/-- The scalar that words stand for. -/
def sc (a : List W) : C.S := (wv a : Nat)

def Aff (x y : List W) (P : C.Point) : Prop := Can x ∧ Can y ∧ IsAff P (fe x) (fe y)
def Jac (x y z : List W) (P : C.Point) : Prop := Cls 8 x ∧ Cls 8 y ∧ Cls 8 z ∧ Rep.jac P (fe x) (fe y) (fe z)
def Hom (x y z : List W) (P : C.Point) : Prop := Cls 8 x ∧ Cls 8 y ∧ Cls 8 z ∧
  ∃ a b, IsAff P a b ∧ fe z ≠ 0 ∧ fe x = a * fe z ∧ fe y = b * fe z
def Xyzz (x y z t : List W) (P : C.Point) : Prop :=
  Cls 8 x ∧ Cls 8 y ∧ Cls 8 z ∧ Cls 8 t ∧ Rep.xyzz P (fe x) (fe y) (fe z) (fe t)

macro_rules | `(tactic| shell_disch) => `(tactic| first
  | asm
  | (with_reducible refine Cls.mono (by asm) ?_; decide)
  | with_reducible exact Can.cls (by asm)
  | (with_reducible refine Cls.mono (Can.cls (by asm)) ?_; decide))

@[shell_sel] theorem Cls.sel {p : Prop} {r a b : List W} (h : Sel p r a b) (i j : Nat) (ha : Cls i a) (hb : Cls j b) :
    Cls (max i j) r := h.both (ha.mono (Nat.le_max_left _ _)) (hb.mono (Nat.le_max_right _ _))

@[shell_const] def zero : List W := [BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
@[shell_const] def one : List W := [BitVec.ofNat 64 1, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
@[shell_const] def three : List W := [BitVec.ofNat 64 3, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
@[shell_const] def bb : List W := [BitVec.ofNat 64 3064076045283764975, BitVec.ofNat 64 14291673747578343837, BitVec.ofNat 64 221811693264799578, BitVec.ofNat 64 1737717031765098770, BitVec.ofNat 64 10992729701402291481, BitVec.ofNat 64 12912154004749740004]
@[shell_const] def gx : List W := [BitVec.ofNat 64 4203087948775033527, BitVec.ofNat 64 6125724927633205612, BitVec.ofNat 64 6482722621138151992, BitVec.ofNat 64 7934563412932533144, BitVec.ofNat 64 10282218360005504372, BitVec.ofNat 64 12288012358878168375]
@[shell_const] def gy : List W := [BitVec.ofNat 64 8809917716911230559, BitVec.ofNat 64 747793036959711645, BitVec.ofNat 64 16850834916486723776, BitVec.ofNat 64 17938995913990739068, BitVec.ofNat 64 6745997240412855337, BitVec.ofNat 64 3897828414440483951]
abbrev standIn : List W := gx

/-- The ideal routines, with the abscissa of `G` as the stand-in for a scalar. -/
noncomputable def sh : Shell C := ideal C (C.gx : C.S) ((Curve.natCast_S_ne_zero_iff (by decide +kernel)).2 (by decide +kernel))

abbrev Fun := List W → List W

/-! ## The field -/

def FeMul (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) → Cls 8 (sub x 6 6) →
  Cls 1 (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fe (sub x 0 6) * fe (sub x 6 6)
def FeSqr (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) →
  Cls 1 (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fe (sub x 0 6) ^ 2
def FeAdd (f : Fun) : Prop := ∀ x, Cls 1 (sub x 0 6) → Cls 1 (sub x 6 6) →
  Cls 1 (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fe (sub x 0 6) + fe (sub x 6 6)
def FeSub (f : Fun) : Prop := ∀ x, Cls 1 (sub x 0 6) → Cls 1 (sub x 6 6) →
  Cls 1 (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fe (sub x 0 6) - fe (sub x 6 6)
def FeTighten (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) →
  Cls 1 (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fe (sub x 0 6)
def FeToWords (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) →
  wv (sub (f x) 0 6) < C.p ∧ fw (sub (f x) 0 6) = fe (sub x 0 6)
/-- One function serves both purposes. -/
def FeTightenWords (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) →
  Cls 1 (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fe (sub x 0 6) ∧
  wv (sub (f x) 0 6) < C.p ∧ fw (sub (f x) 0 6) = fe (sub x 0 6)
def FeFromWords (f : Fun) : Prop := ∀ x, Cls 8 (sub (f x) 0 6) ∧
  (wv (sub x 0 6) < C.p → Can (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fw (sub x 0 6))
def FeIsZero (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) → Mask (word (f x) 0) (fe (sub x 0 6) = 0)
def FeSqrt (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) →
  Cls 8 (sub (f x) 0 6) ∧ fe (sub (f x) 0 6) = fe (sub x 0 6) ^ ((C.p + 1) / 4)
def FeInv (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.p → fw (sub x 0 6) ≠ 0 →
  wv (sub (f x) 0 6) < C.p ∧ fw (sub (f x) 0 6) = (fw (sub x 0 6))⁻¹

/-! ## Scalars -/

def ScReduceOnce (f : Fun) : Prop := ∀ x, wv (sub x 0 7) < 2 * C.n →
  wv (sub (f x) 0 6) = wv (sub x 0 7) % C.n
def ScFromBytes (len : Nat) (f : Fun) : Prop := ∀ x, IsBytes (sub x 0 len) →
  wv (sub (f x) 0 6) < C.n ∧ sc (sub (f x) 0 6) = C.scalar (bytes (sub x 0 len))
def ScMulAdd (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → wv (sub x 6 6) < C.n → wv (sub x 12 6) < C.n →
  wv (sub (f x) 0 6) < C.n ∧ sc (sub (f x) 0 6) = sc (sub x 0 6) * sc (sub x 6 6) + sc (sub x 12 6)
def ScAdd (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → wv (sub x 6 6) < C.n →
  wv (sub (f x) 0 6) < C.n ∧ sc (sub (f x) 0 6) = sc (sub x 0 6) + sc (sub x 6 6)
def ScFromWords (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.p →
  wv (sub (f x) 0 6) < C.n ∧ sc (sub (f x) 0 6) = sc (sub x 0 6)
def ScInv (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 →
  wv (sub (f x) 0 6) < C.n ∧ sc (sub (f x) 0 6) = (sc (sub x 0 6))⁻¹

/-- Both inversions side by side. -/
def Inv2 (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.p → fw (sub x 0 6) ≠ 0 →
  wv (sub x 6 6) < C.n → sc (sub x 6 6) ≠ 0 →
  wv (sub (f x) 0 6) < C.p ∧ fw (sub (f x) 0 6) = (fw (sub x 0 6))⁻¹ ∧
  wv (sub (f x) 6 6) < C.n ∧ sc (sub (f x) 6 6) = (sc (sub x 6 6))⁻¹

/-! ## Words and bytes -/

def WordsFromBytes (f : Fun) : Prop := ∀ x, IsBytes (sub x 0 48) →
  wv (sub (f x) 0 6) = beNat (bytes (sub x 0 48))
def WordsToBytes (f : Fun) : Prop := ∀ x p, Mask (word x 6) p →
  IsBytes (sub (f x) 0 48) ∧ Sel p (bytes (sub (f x) 0 48)) (beBytes 48 (wv (sub x 0 6))) (zeros 48)
def WordsIsZero (f : Fun) : Prop := ∀ x, Mask (word (f x) 0) (wv (sub x 0 6) = 0)
def WordsBelow (m : Nat) (f : Fun) : Prop := ∀ x, Mask (word (f x) 0) (wv (sub x 0 6) < m)
def WordsAddN (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n →
  Mask (word (f x) 6) (wv (sub x 0 6) + C.n < C.p) ∧
  (wv (sub x 0 6) + C.n < C.p → wv (sub (f x) 0 6) = wv (sub x 0 6) + C.n)

/-! ## The scalar-multiplication routines -/

def CoreBaseJac (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 →
  Jac (sub (f x) 0 6) (sub (f x) 6 6) (sub (f x) 12 6) (sc (sub x 0 6) • C.G)
def CoreBaseXyzz (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 →
  Xyzz (sub (f x) 0 6) (sub (f x) 6 6) (sub (f x) 12 6) (sub (f x) 18 6) (sc (sub x 0 6) • C.G)
def CoreBaseHom (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 →
  Hom (sub (f x) 0 6) (sub (f x) 6 6) (sub (f x) 12 6) (sc (sub x 0 6) • C.G)
def CoreMulJac (f : Fun) : Prop := ∀ x P, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 →
  Aff (sub x 6 6) (sub x 12 6) P →
  Jac (sub (f x) 0 6) (sub (f x) 6 6) (sub (f x) 12 6) (sc (sub x 0 6) • P)

end NistP.Shell.P384
