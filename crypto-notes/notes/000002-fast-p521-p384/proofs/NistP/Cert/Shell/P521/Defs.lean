import NistP.Cert.Shell.Run
import NistP.Cert.Shell.Ideal
import NistP.Spec.P521
import NistP.Formulas.Repr
/-!
# P-521: formats of numbers and points in words, and specifications of functions on them

A specification speaks of a function from lists of words to lists of words; `sub x o k` are the `k` words
of `x` from `o` on.  Bytes are held one to a word.
-/
namespace NistP.Shell.P521
open Isa

abbrev C : Curve := P521

/-- The number that nine limbs of 58 bits stand for. -/
abbrev lv : List W → Nat := val 58

def Below : List Nat → List W → Prop
  | b :: bs, a :: r => a.toNat ≤ b ∧ Below bs r
  | _, _ => True

def bound (a b : Nat) : List Nat := [a, a, a, a, a, a, a, a, b]

/-- Magnitude `m`: 1 is "tight", 8 is "loose". -/
def Cls (m : Nat) (a : List W) : Prop := Below (bound (m * (2 ^ 58 + 2 ^ 16)) (m * (2 ^ 57 + 2 ^ 16))) a

/-- The canonical representation. -/
def Can (a : List W) : Prop := Below (bound (2 ^ 58 - 1) (2 ^ 57 - 1)) a ∧ lv a < C.p

theorem Below.mono {a b a' b' : Nat} {x : List W} (h : Below (bound a b) x) (ha : a ≤ a') (hb : b ≤ b') :
    Below (bound a' b') x := by
  rcases x with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [Below, bound, and_true] at * <;> omega

theorem Cls.mono {i j : Nat} {a : List W} (h : Cls i a) (hij : i ≤ j) : Cls j a :=
  Below.mono h (Nat.mul_le_mul_right _ hij) (Nat.mul_le_mul_right _ hij)

theorem Can.cls {a : List W} (h : Can a) : Cls 1 a := Below.mono h.1 (by decide) (by decide)
theorem Can.lt {a : List W} (h : Can a) : lv a < C.p := h.2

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

@[shell_const] def zero : List W := [BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
@[shell_const] def one : List W := [BitVec.ofNat 64 1, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
@[shell_const] def three : List W := [BitVec.ofNat 64 3, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0, BitVec.ofNat 64 0]
@[shell_const] def bb : List W := [BitVec.ofNat 64 235629552700768000, BitVec.ofNat 64 69772874559077499, BitVec.ofNat 64 3329025324905303, BitVec.ofNat 64 92238005991659851, BitVec.ofNat 64 112292065468356921, BitVec.ofNat 64 174731625923158628, BitVec.ofNat 64 23660296994760121, BitVec.ofNat 64 173527443700089562, BitVec.ofNat 64 22963569744252444]
@[shell_const] def gx : List W := [BitVec.ofNat 64 107662193291804006, BitVec.ofNat 64 156764387973048062, BitVec.ofNat 64 5200896066446132, BitVec.ofNat 64 135037196563642487, BitVec.ofNat 64 30202750027516766, BitVec.ofNat 64 94555012806093784, BitVec.ofNat 64 97746763129557904, BitVec.ofNat 64 263238996462508174, BitVec.ofNat 64 55878890433217540]
@[shell_const] def gy : List W := [BitVec.ofNat 64 53643482783376976, BitVec.ofNat 64 224091089528721442, BitVec.ofNat 64 256727146720269139, BitVec.ofNat 64 172680296574162242, BitVec.ofNat 64 227218914761240178, BitVec.ofNat 64 137026748380081989, BitVec.ofNat 64 275209519478621333, BitVec.ofNat 64 216191964133904561, BitVec.ofNat 64 78875843521714747]
@[shell_const] def standIn : List W := [BitVec.ofNat 64 17977945514697932134, BitVec.ofNat 64 3695401138005885595, BitVec.ofNat 64 18311004035940853982, BitVec.ofNat 64 11622487132578732328, BitVec.ofNat 64 17881735149126499770, BitVec.ofNat 64 11269274249489003809, BitVec.ofNat 64 11402774946092790850, BitVec.ofNat 64 9623636836853541325, BitVec.ofNat 64 198]

/-- The ideal routines, with the abscissa of `G` as the stand-in for a scalar. -/
noncomputable def sh : Shell C := ideal C (C.gx : C.S) ((Curve.natCast_S_ne_zero_iff (by decide +kernel)).2 (by decide +kernel))

abbrev Fun := List W → List W

/-! ## The field -/

def FeMul (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 9) → Cls 8 (sub x 9 9) →
  Cls 1 (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fe (sub x 0 9) * fe (sub x 9 9)
def FeSqr (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 9) →
  Cls 1 (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fe (sub x 0 9) ^ 2
def FeAdd (f : Fun) : Prop := ∀ x i j, Cls i (sub x 0 9) → Cls j (sub x 9 9) → i + j ≤ 8 →
  Cls (i + j) (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fe (sub x 0 9) + fe (sub x 9 9)
def FeSub (f : Fun) : Prop := ∀ x i, Cls i (sub x 0 9) → Cls 1 (sub x 9 9) → i + 2 ≤ 8 →
  Cls (i + 2) (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fe (sub x 0 9) - fe (sub x 9 9)
def FeSqr518 (f : Fun) : Prop := ∀ x, Cls 1 (sub x 0 9) →
  Cls 2 (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fe (sub x 0 9) ^ 2 ^ 518
def FeTighten (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 9) →
  Cls 1 (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fe (sub x 0 9)
def FeToWords (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 9) →
  wv (sub (f x) 0 9) < C.p ∧ fw (sub (f x) 0 9) = fe (sub x 0 9)
def FeFromWords (f : Fun) : Prop := ∀ x, Cls 8 (sub (f x) 0 9) ∧
  (wv (sub x 0 9) < C.p → Can (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fw (sub x 0 9))
def FeIsZero (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 9) → Mask (word (f x) 0) (fe (sub x 0 9) = 0)
def FeSqrt (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 9) →
  Cls 8 (sub (f x) 0 9) ∧ fe (sub (f x) 0 9) = fe (sub x 0 9) ^ ((C.p + 1) / 4)
def FeInv (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.p → fw (sub x 0 9) ≠ 0 →
  wv (sub (f x) 0 9) < C.p ∧ fw (sub (f x) 0 9) = (fw (sub x 0 9))⁻¹

/-! ## Scalars -/

def ScReduceOnce (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < 2 * C.n →
  wv (sub (f x) 0 9) = wv (sub x 0 9) % C.n
def ScFromBytes (len : Nat) (f : Fun) : Prop := ∀ x, IsBytes (sub x 0 len) →
  wv (sub (f x) 0 9) < C.n ∧ sc (sub (f x) 0 9) = C.scalar (bytes (sub x 0 len))
def ScMulAdd (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.n → wv (sub x 9 9) < C.n → wv (sub x 18 9) < C.n →
  wv (sub (f x) 0 9) < C.n ∧ sc (sub (f x) 0 9) = sc (sub x 0 9) * sc (sub x 9 9) + sc (sub x 18 9)
def ScAdd (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.n → wv (sub x 9 9) < C.n →
  wv (sub (f x) 0 9) < C.n ∧ sc (sub (f x) 0 9) = sc (sub x 0 9) + sc (sub x 9 9)
def ScFromWords (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.p →
  wv (sub (f x) 0 9) < C.n ∧ sc (sub (f x) 0 9) = sc (sub x 0 9)
def ScInv (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.n → sc (sub x 0 9) ≠ 0 →
  wv (sub (f x) 0 9) < C.n ∧ sc (sub (f x) 0 9) = (sc (sub x 0 9))⁻¹

/-- Both inversions side by side. -/
def Inv2 (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.p → fw (sub x 0 9) ≠ 0 →
  wv (sub x 9 9) < C.n → sc (sub x 9 9) ≠ 0 →
  wv (sub (f x) 0 9) < C.p ∧ fw (sub (f x) 0 9) = (fw (sub x 0 9))⁻¹ ∧
  wv (sub (f x) 9 9) < C.n ∧ sc (sub (f x) 9 9) = (sc (sub x 9 9))⁻¹

/-! ## Words and bytes -/

def WordsFromBytes (f : Fun) : Prop := ∀ x, IsBytes (sub x 0 66) →
  wv (sub (f x) 0 9) = beNat (bytes (sub x 0 66))
def WordsToBytes (f : Fun) : Prop := ∀ x p, Mask (word x 9) p →
  IsBytes (sub (f x) 0 66) ∧ Sel p (bytes (sub (f x) 0 66)) (beBytes 66 (wv (sub x 0 9))) (zeros 66)
def WordsIsZero (f : Fun) : Prop := ∀ x, Mask (word (f x) 0) (wv (sub x 0 9) = 0)
def WordsBelow (m : Nat) (f : Fun) : Prop := ∀ x, Mask (word (f x) 0) (wv (sub x 0 9) < m)
def WordsAddN (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.n →
  Mask (word (f x) 9) (wv (sub x 0 9) + C.n < C.p) ∧
  (wv (sub x 0 9) + C.n < C.p → wv (sub (f x) 0 9) = wv (sub x 0 9) + C.n)

/-! ## The scalar-multiplication routines -/

def CoreBaseJac (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.n → sc (sub x 0 9) ≠ 0 →
  Jac (sub (f x) 0 9) (sub (f x) 9 9) (sub (f x) 18 9) (sc (sub x 0 9) • C.G)
def CoreBaseXyzz (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.n → sc (sub x 0 9) ≠ 0 →
  Xyzz (sub (f x) 0 9) (sub (f x) 9 9) (sub (f x) 18 9) (sub (f x) 27 9) (sc (sub x 0 9) • C.G)
def CoreBaseHom (f : Fun) : Prop := ∀ x, wv (sub x 0 9) < C.n → sc (sub x 0 9) ≠ 0 →
  Hom (sub (f x) 0 9) (sub (f x) 9 9) (sub (f x) 18 9) (sc (sub x 0 9) • C.G)
def CoreMulJac (f : Fun) : Prop := ∀ x P, wv (sub x 0 9) < C.n → sc (sub x 0 9) ≠ 0 →
  Aff (sub x 9 9) (sub x 18 9) P →
  Jac (sub (f x) 0 9) (sub (f x) 9 9) (sub (f x) 18 9) (sc (sub x 0 9) • P)

end NistP.Shell.P521
