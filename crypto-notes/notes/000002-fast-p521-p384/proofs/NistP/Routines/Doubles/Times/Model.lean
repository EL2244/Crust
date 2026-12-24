import NistP.Routines.Doubles.Chain
import NistP.Models.P384Avx2.Model
/-!
# P-384 in doubles: [k]P on field elements

The slope plane, the tables, `digit` and `pick` are those of `Models/P384Avx2`.
-/
namespace NistP.Routines.Doubles.Times
open NistP.Formulas NistP.Models.P384Avx2

/-- The signs of k or k − n, whichever is odd. -/
def bits (k : ℕ) : ℕ := (k + 2 ^ 384 - 1 - if k % 2 = 1 then 0 else params384.n) / 2

variable {F : Type*} [CommRing F]

/-- From four points `[x, y]` to a column. -/
def columnSum (l : List F) : List F :=
  let r := lanes_column_sum.prog.eval l; let d := r.getD 3 0 * r.getD 2 0
  [r.getD 0 0, r.getD 1 0, d, d ^ 2, d ^ 2 * d]

def picked (T : List F) (s c : ℕ) : List F := pick T 0 (digit s 0 c) ++ pick T 1 (digit s 1 c) ++ pick T 2 (digit s 2 c) ++ pick T 3 (digit s 3 c)

/-- The state of the chain after i steps from column 23. -/
def chain (C : ℕ → List F) (c : F) : ℕ → List F
  | 0 => chainStart (C 23) c
  | i + 1 => chainStep (chain C c i) (C (22 - i))

def times (k : ℕ) (x y : F) : List F :=
  let T := tables (plane x y); let c := 2 * T.getD 64 0
  chainEnd (chain (fun i => columnSum (picked T (bits k) i)) c 23) c

end NistP.Routines.Doubles.Times
