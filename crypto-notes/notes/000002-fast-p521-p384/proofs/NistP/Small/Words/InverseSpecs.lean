import NistP.Cert.Inv.Specs
/-! # What certificates show of the parts of INVERT -/
namespace NistP.Small.Inv
open Isa NistP.Arith NistP.Cert.Inv

def pairIn (p : Shape) : Side :=
  side ([coef 0, coef 1, coef 2, coef 3] ++ limbRanges 4 p.n p.top ++ limbRanges (4 + p.n) p.n p.top) []
    [[(0, 1)], [(1, 1)], [(2, 1)], [(3, 1)], limbs 60 4 p.n 1, limbs 60 (4 + p.n) p.n 1]
def both (p : Shape) : Ranges := limbRanges 0 p.n wide ++ limbRanges p.n p.n wide

/-- After the two numbers: the limbs that are dropped. -/
def exactSpec (p : Shape) : Spec :=
  ⟨0, pairIn p, side (both p ++ [small (2 * p.n), small (2 * p.n + 1)]) []
    [(2 * p.n, 1) :: limbs 60 0 p.n (2 ^ 60), (2 * p.n + 1, 1) :: limbs 60 p.n p.n (2 ^ 60)], ⟨6, [comb 0 4 1 5, comb 2 4 3 5], [6, 7]⟩⟩
/-- After these: the multiples of m. -/
def modSpec (p : Shape) : Spec :=
  ⟨0, pairIn p, side (both p ++ [small (2 * p.n), small (2 * p.n + 1), small (2 * p.n + 2), small (2 * p.n + 3)]) []
    [(2 * p.n, 1) :: (2 * p.n + 2, -p.m) :: limbs 60 0 p.n (2 ^ 60), (2 * p.n + 1, 1) :: (2 * p.n + 3, -p.m) :: limbs 60 p.n p.n (2 ^ 60)],
    ⟨6, [comb 0 4 1 5, comb 2 4 3 5], [6, 7]⟩⟩
def zeroSpec (p : Shape) : Spec :=
  ⟨2 ^ 60, { pairIn p with elems := [] }, side [small (2 * p.n), small (2 * p.n + 1)] [] [[(2 * p.n, 1)], [(2 * p.n + 1, 1)]], ⟨0, [.const 0], [0, 0]⟩⟩
/-- Nine words, of which those from w on are zero, to n limbs. -/
def enterSpec (p : Shape) : Spec :=
  ⟨0, side ((List.range 9).map fun i => (i, ⟨0, min (2 ^ 64 - 1) ((p.m - 1) / 2 ^ (64 * i))⟩)) [] [limbs 64 0 9 1],
    side ((List.range p.n).map small) [] [limbs 60 0 p.n 1], ⟨1, [], [0]⟩⟩
def leaveSpec (p : Shape) : Spec :=
  ⟨0, side ((List.range p.n).map small) [] [limbs 60 0 p.n 1], side [] [] [limbs 64 0 9 1], ⟨1, [], [0]⟩⟩

/-- The trial subtraction of m: nine words and the borrow. -/
def lessSpec (m : Nat) : Spec :=
  ⟨0, side [] [] [limbs 64 0 9 1], side [bitRange 9] [] [(9, -2 ^ 576) :: limbs 64 0 9 1], ⟨1, [.sub (.var 0) (.const m)], [1]⟩⟩
def exposed (f : Fn) : Fn := { f with outs := (List.range 9).map (fun i => .n (9 + 2 * i)) ++ [.n 26] }

end NistP.Small.Inv
