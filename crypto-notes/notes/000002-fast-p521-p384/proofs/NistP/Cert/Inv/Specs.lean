import NistP.Arith.Spec
/-!
# Arithmetic specifications of the parts of the portable inversion

The state of a pass is a list of words: the waiting matrix (0..3), the counter (4), the low bits of `f` and
`g` (5, 6), and `f, g, d, e` in `n` limbs of 60 bits each, the top one signed.
-/
namespace NistP.Cert.Inv
open NistP.Arith

structure Shape where
  m : Nat        -- the modulus
  n : Nat        -- limbs of 60 bits
  w : Nat        -- words of 64 bits
  k : Nat        -- passes + 2
  deriving Repr

/-- `n` limbs of `b` bits from index `s` on, times `c`. -/
def limbs (b s n : Nat) (c : Int) : Fe := (List.range n).map fun i => (s + i, c * 2 ^ (b * i))

def limbRanges (s n : Nat) (top : Int) : Ranges :=
  (List.range (n - 1)).map (fun i => (s + i, ⟨0, 2 ^ 60 - 1⟩)) ++ [(s + (n - 1), ⟨-top, top⟩)]

def Shape.at (p : Shape) (j : Nat) : Nat := 7 + j * p.n

/-- Bound on the top limb of a number of size at most `k m`. -/
def Shape.top (p : Shape) : Int := p.k * p.m / 2 ^ (60 * (p.n - 1)) + 1

def coef (i : Nat) : Nat × Rng := (i, ⟨-2 ^ 60, 2 ^ 60⟩)
def small (i : Nat) : Nat × Rng := (i, ⟨0, 2 ^ 60 - 1⟩)
def wide : Int := 2 ^ 62

def side (words : Ranges) (sums : List (Fe × Rng)) (elems : List Fe) : Side := { words, sums, elems }

def comb (a x b y : Nat) : Expr := .add (.mul (.var a) (.var x)) (.mul (.var b) (.var y))

def Shape.rowsIn (p : Shape) : Side where
  words := [coef 0, coef 1, coef 2, coef 3] ++ limbRanges (p.at 0) p.n p.top ++ limbRanges (p.at 1) p.n p.top ++
    limbRanges (p.at 2) p.n p.top ++ limbRanges (p.at 3) p.n p.top
  sums := []
  elems := [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], limbs 60 (p.at 0) p.n 1, limbs 60 (p.at 1) p.n 1,
    limbs 60 (p.at 2) p.n 1, limbs 60 (p.at 3) p.n 1]

def Shape.rowsOutWords (p : Shape) : Ranges :=
  limbRanges (p.at 0) p.n wide ++ limbRanges (p.at 1) p.n wide ++ limbRanges (p.at 2) p.n wide ++
    limbRanges (p.at 3) p.n wide ++
    [small (p.at 4), small (p.at 4 + 1), small (p.at 4 + 6), small (p.at 4 + 7), small (p.at 4 + 8), small (p.at 4 + 9)]

/-- The four long updates, exactly: results times 2^60 plus the dropped low limb, less the multiple of the modulus. -/
def Shape.rows (p : Shape) : Spec where
  m := 0
  inp := p.rowsIn
  out := side (p.rowsOutWords) []
    [(p.at 4 + 6, 1) :: limbs 60 (p.at 0) p.n (2 ^ 60), (p.at 4 + 7, 1) :: limbs 60 (p.at 1) p.n (2 ^ 60),
     (p.at 4 + 8, 1) :: (p.at 4, -p.m) :: limbs 60 (p.at 2) p.n (2 ^ 60),
     (p.at 4 + 9, 1) :: (p.at 4 + 1, -p.m) :: limbs 60 (p.at 3) p.n (2 ^ 60)]
  prog := ⟨8, [comb 0 4 1 5, comb 2 4 3 5, comb 0 6 1 7, comb 2 6 3 7], [8, 9, 10, 11]⟩

/-- The dropped limbs of `d` and `e` are zero. -/
def Shape.rowsZero (p : Shape) : Spec where
  m := 2 ^ 60
  inp := { p.rowsIn with elems := [] }
  out := side ([small (p.at 4 + 8), small (p.at 4 + 9)]) [] [[(p.at 4 + 8, 1)], [(p.at 4 + 9, 1)]]
  prog := ⟨0, [.const 0], [0, 0]⟩

def Shape.lastIn (p : Shape) : Side where
  words := [coef (p.at 4), coef (p.at 4 + 1)] ++ limbRanges (p.at 2) p.n p.top ++ limbRanges (p.at 3) p.n p.top
  sums := []
  elems := [[(p.at 4, 1)], [(p.at 4 + 1, 1)], limbs 60 (p.at 2) p.n 1, limbs 60 (p.at 3) p.n 1]

/-- The last update, of `d` alone. -/
def Shape.last (p : Shape) : Spec where
  m := 0
  inp := p.lastIn
  out := side (limbRanges 0 p.n wide ++ [small p.n, small (p.n + 2)]) []
    [(p.n + 2, 1) :: (p.n, -p.m) :: limbs 60 0 p.n (2 ^ 60)]
  prog := ⟨4, [comb 0 2 1 3], [4]⟩

def Shape.lastZero (p : Shape) : Spec where
  m := 2 ^ 60
  inp := { p.lastIn with elems := [] }
  out := side ([small (p.n + 2)]) [] [[(p.n + 2, 1)]]
  prog := ⟨0, [.const 0], [0]⟩

/-- If the words have more bits than the limbs, the top word is small. -/
def Shape.enterWords (p : Shape) : Ranges :=
  if 64 * p.w ≤ 60 * p.n then [] else [(p.w - 1, ⟨0, p.m / 2 ^ (64 * (p.w - 1))⟩)]

/-- From words to limbs. -/
def Shape.enter (p : Shape) : Spec where
  m := 0
  inp := side (p.enterWords) [] [limbs 64 0 p.w 1]
  out := side (limbRanges 1 p.n wide) [] [limbs 60 1 p.n 1]
  prog := ⟨1, [], [0]⟩

def bitRange (i : Nat) : Nat × Rng := (i, ⟨0, 1⟩)

/-- The words with their carry are congruent to the number and below twice the modulus. -/
def Shape.fold (p : Shape) : Spec where
  m := p.m
  inp := side (limbRanges 0 p.n p.top) [] [limbs 60 0 p.n 1]
  out := side ([bitRange p.w]) [((p.w, 2 ^ (64 * p.w)) :: limbs 64 0 p.w 1, ⟨0, 2 * p.m - 1⟩)]
    [(p.w, 2 ^ (64 * p.w)) :: limbs 64 0 p.w 1]
  prog := ⟨1, [], [0]⟩

/-- The trial subtraction of the modulus. -/
def Shape.less (p : Shape) : Spec where
  m := 0
  inp := side (limbRanges 0 p.n p.top) [] []
  out := side ([bitRange (2 * p.w + 1)]) []
    [(2 * p.w + 1, -2 ^ (64 * p.w)) :: (limbs 64 (p.w + 1) p.w 1 ++ limbs 64 0 p.w (-1))]
  prog := ⟨0, [.const (-p.m)], [0]⟩

end NistP.Cert.Inv
