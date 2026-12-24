import NistP.Cert.Inv.Specs
import NistP.Spec.Params
/-! # What is checked of the parts of modulus.go by certificates -/
namespace NistP.GoSmall.Words.Modulus
open NistP.Arith NistP.Cert.Inv

def lows (s n : Nat) : Ranges := (List.range (n - 1)).map fun i => small (s + i)

/-- The operands of `update`: two numbers of `n` limbs in nine words each, the top limbs read without sign; the matrix; the signs as masks. -/
def updIn (p : Shape) : Side where
  words := [coef 18, coef 19, coef 20, coef 21, (22, ⟨-1, 0⟩), (23, ⟨-1, 0⟩)] ++ lows 0 p.n ++ lows 9 p.n
  sums := []
  elems := [[(18, 1)], [(19, 1)], [(20, 1)], [(21, 1)], (22, 2 ^ (60 * p.n + 4)) :: limbs 60 0 p.n 1, (23, 2 ^ (60 * p.n + 4)) :: limbs 60 9 p.n 1]

def upd (p : Shape) : Spec where
  m := 2 ^ (60 * p.n + 64)
  inp := updIn p
  out := side (lows 0 p.n ++ lows 9 p.n ++ [small 18, small 19, small 20, small 21]) []
    [(20, 1) :: (18, -p.m) :: limbs 60 0 p.n (2 ^ 60), (21, 1) :: (19, -p.m) :: limbs 60 9 p.n (2 ^ 60)]
  prog := ⟨6, [comb 0 4 1 5, comb 2 4 3 5], [6, 7]⟩

def updZero (p : Shape) : Spec where
  m := 2 ^ 60
  inp := { updIn p with elems := [] }
  out := side [small 20, small 21] [] [[(20, 1)], [(21, 1)]]
  prog := ⟨0, [.const 0], [0, 0]⟩

/-- Montgomery's product of numbers of `w` words, before the last subtraction. -/
def mont (p : Shape) : Spec where
  m := p.m
  inp := side (if p.w < 9 then [] else [(8, ⟨0, 511⟩), (17, ⟨0, 511⟩)])
    [(limbs 64 0 p.w 1, ⟨0, p.m - 1⟩), (limbs 64 9 p.w 1, ⟨0, p.m - 1⟩)] [limbs 64 0 p.w 1, limbs 64 9 p.w 1]
  out := side [] [(limbs 64 0 9 (2 ^ (64 * p.w)), ⟨0, 2 ^ (64 * p.w) * (2 * p.m - 1)⟩)] [limbs 64 0 9 (2 ^ (64 * p.w))]
  prog := ⟨2, [.mul (.var 0) (.var 1)], [2]⟩

/-- From nine words, below 2^540, to nine limbs. -/
def enter : Spec where
  m := 0
  inp := side [(8, ⟨0, 2 ^ 28 - 1⟩)] [] [limbs 64 0 9 1]
  out := side ((List.range 9).map small) [] [limbs 60 0 9 1]
  prog := ⟨1, [], [0]⟩

/-- From nine limbs back to nine words. -/
def leave : Spec where
  m := 0
  inp := side ((List.range 9).map small) [] [limbs 60 0 9 1]
  out := side [] [] [limbs 64 0 9 1]
  prog := ⟨1, [], [0]⟩

def sum : Spec where
  m := 2 ^ 576
  inp := side [] [] [limbs 64 0 9 1, limbs 64 9 9 1]
  out := side [] [] [limbs 64 0 9 1]
  prog := ⟨2, [.add (.var 0) (.var 1)], [2]⟩

def diff : Spec where
  m := 0
  inp := side [] [] [limbs 64 0 9 1, limbs 64 9 9 1]
  out := side [bitRange 9] [] [(9, -2 ^ 576) :: limbs 64 0 9 1]
  prog := ⟨2, [.sub (.var 0) (.var 1)], [2]⟩

def p384 : Shape := ⟨params384.p, 7, 6, 32⟩
def n384 : Shape := ⟨params384.n, 7, 6, 32⟩
def p521 : Shape := ⟨params521.p, 9, 9, 32⟩
def n521 : Shape := ⟨params521.n, 9, 9, 32⟩

end NistP.GoSmall.Words.Modulus
