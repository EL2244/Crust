import NistP.Cert.Shell.P384.Defs
/-!
# P-384: divisions, and the routines around them at the end of a multiplication

The inputs of a routine are the words of its arguments in their order; the results are the words that it writes, as they lie in memory.
-/
namespace NistP.Shell.P384
open Isa

/-- The first `n` bytes of words, as they lie in memory. -/
def octetsOf (n : Nat) (y : List W) : List W := (List.range n).map fun j => (word y (j / 8) >>> (8 * (j % 8))) &&& 255

/-! ## Divisions -/

/-- (out, a, keep, w, v): the bytes of w/a and v/a, or zeros. -/
def DivPoint (f : Fun) : Prop := ∀ x p, Cls 8 (sub x 0 6) → fe (sub x 0 6) ≠ 0 → Mask (word x 6) p →
  Cls 8 (sub x 7 6) → Cls 8 (sub x 13 6) →
  Sel p (bytes (octetsOf 96 (f x))) (beBytes 48 (fe (sub x 7 6) / fe (sub x 0 6)).val ++
    beBytes 48 (fe (sub x 13 6) / fe (sub x 0 6)).val) (zeros 96)
/-- (out, a, w, keep): the bytes of w/a, or zeros. -/
def DivX (f : Fun) : Prop := ∀ x p, Cls 8 (sub x 0 6) → fe (sub x 0 6) ≠ 0 → Cls 8 (sub x 6 6) → Mask (word x 12) p →
  Sel p (bytes (octetsOf 48 (f x))) (beBytes 48 (fe (sub x 6 6) / fe (sub x 0 6)).val) (zeros 48)
/-- (r, a): r = 1/a. -/
def DivOne (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) → fe (sub x 0 6) ≠ 0 →
  wv (sub (f x) 0 6) < C.p ∧ fw (sub (f x) 0 6) = (fe (sub x 0 6))⁻¹
/-- (r, a, s, b, w): r = w/a modulo p, s = 1/b modulo n. -/
def DivSign (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) → fe (sub x 0 6) ≠ 0 → wv (sub x 6 6) < C.n → sc (sub x 6 6) ≠ 0 →
  Cls 8 (sub x 12 6) →
  wv (sub (f x) 0 6) < C.p ∧ fw (sub (f x) 0 6) = fe (sub x 12 6) / fe (sub x 0 6) ∧
  wv (sub (f x) 6 6) < C.n ∧ sc (sub (f x) 6 6) = (sc (sub x 6 6))⁻¹

/-- X and Z, with x([k]G) = X/Z. -/
def CoreX (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 →
  Cls 8 (sub (f x) 0 6) ∧ Cls 8 (sub (f x) 6 6) ∧
  ∃ a b, IsAff (sc (sub x 0 6) • C.G) a b ∧ fe (sub (f x) 6 6) ≠ 0 ∧ fe (sub (f x) 0 6) = a * fe (sub (f x) 6 6)

/-! ## Numerators as rows of eight limbs of 48 bits -/

def Row (w : List W) : Prop := ∀ a ∈ w, a.toNat < 2 ^ 49
/-- The field element that a row stands for. -/
def fr (w : List W) : C.F := (val 48 w : Nat)

def DivPointRows (f : Fun) : Prop := ∀ x p, Cls 8 (sub x 0 6) → fe (sub x 0 6) ≠ 0 → Mask (word x 6) p → Row (sub x 7 8) → Row (sub x 15 8) →
  Sel p (bytes (octetsOf 96 (f x))) (beBytes 48 (fr (sub x 7 8) / fe (sub x 0 6)).val ++ beBytes 48 (fr (sub x 15 8) / fe (sub x 0 6)).val) (zeros 96)
def DivSignRows (f : Fun) : Prop := ∀ x, Cls 8 (sub x 0 6) → fe (sub x 0 6) ≠ 0 → wv (sub x 6 6) < C.n → sc (sub x 6 6) ≠ 0 → Row (sub x 12 8) →
  wv (sub (f x) 0 6) < C.p ∧ fw (sub (f x) 0 6) = fr (sub x 12 8) / fe (sub x 0 6) ∧
  wv (sub (f x) 6 6) < C.n ∧ sc (sub (f x) 6 6) = (sc (sub x 6 6))⁻¹

/-- Six words a and the rows w, v, with [k]G = (w/a, v/a). -/
def CoreHomRows (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 → Row (sub (f x) 6 8) ∧ Row (sub (f x) 14 8) ∧
  ∃ a b, IsAff (sc (sub x 0 6) • C.G) a b ∧ fe (sub (f x) 0 6) ≠ 0 ∧ fr (sub (f x) 6 8) = a * fe (sub (f x) 0 6) ∧
    fr (sub (f x) 14 8) = b * fe (sub (f x) 0 6)
/-- Six words a and the row w, with x([k]G) = w/a. -/
def CoreXRows (f : Fun) : Prop := ∀ x, wv (sub x 0 6) < C.n → sc (sub x 0 6) ≠ 0 → Row (sub (f x) 6 8) ∧
  ∃ a b, IsAff (sc (sub x 0 6) • C.G) a b ∧ fe (sub (f x) 0 6) ≠ 0 ∧ fr (sub (f x) 6 8) = a * fe (sub (f x) 0 6)

/-! ## Products on words -/

/-- What the products modulo n take and give before the last reduction. -/
def Wide (a : List W) : Prop := wv a < 2 ^ 384

def ScMulAddLoose (f : Fun) : Prop := ∀ x, Wide (sub x 0 6) → Wide (sub x 6 6) → Wide (sub x 12 6) →
  Wide (sub (f x) 0 6) ∧ sc (sub (f x) 0 6) = sc (sub x 0 6) * sc (sub x 6 6) + sc (sub x 12 6)
def ScMulWide (f : Fun) : Prop := ∀ x, Wide (sub x 0 6) → Wide (sub x 6 6) →
  wv (sub (f x) 0 6) < C.n ∧ sc (sub (f x) 0 6) = sc (sub x 0 6) * sc (sub x 6 6)

end NistP.Shell.P384
