import NistP.Small.Check.Invert52
import NistP.Cert.Inv.Specs
import NistP.Cert.Inv.ArithCert
/-! # What certificates show of the long parts of INVERT with IFMA (invert.sh) -/
namespace NistP.Small.X86.Inv52
open NistP.Arith NistP.Cert.Inv

def below (s n : Nat) (top : Int := 2 ^ 52) : Ranges := (List.range n).map fun i => (s + i, ⟨0, top - 1⟩)
def sized (i k : Nat) : Nat × Rng := (i, ⟨-2 ^ k, 2 ^ k⟩)
def one (i : Nat) : Fe := [(i, 1)]

def shortSpec : Spec :=
  ⟨0, side (below 0 1 ++ below 1 1 2 ++ below 2 1 ++ below 3 1 2 ++ [sized 4 53] ++ below 5 9 ++ below 17 8 ++ below 28 8) [] [[(0, 1), (1, -2 ^ 52)], [(2, 1), (3, -2 ^ 52)], one 4, one 5, limbs 52 6 8 1, limbs 52 17 8 1, limbs 52 28 8 1],
    side (below 0 7 ++ [sized 7 60, sized 11 60, sized 12 60] ++ below 13 2) [] [(13, 1) :: (14, 1) :: limbs 52 0 8 (2 ^ 52)],
    ⟨7, [.add (.add (comb 0 4 1 5) (.mul (.var 3) (.var 6))) (.sub (.const (2 ^ 52 - 1)) (.smul (2 ^ 416) (.var 2)))], [7]⟩⟩
def updateIn : Ranges := below 0 1 ++ below 1 1 2 ++ below 2 1 ++ below 3 1 2 ++ [sized 4 53] ++ below 5 34
def updateOut : Ranges := below 0 10 ++ [sized 10 60, sized 11 60, sized 12 60] ++ below 13 2
def updateSpec : Spec :=
  ⟨0, side updateIn [] [[(0, 1), (1, -2 ^ 52)], [(2, 1), (3, -2 ^ 52)], one 4, one 5, limbs 52 6 11 1, limbs 52 17 11 1, limbs 52 28 11 1],
    side updateOut [] [(13, 1) :: (14, 1) :: limbs 52 0 11 (2 ^ 52)],
    ⟨7, [.add (.add (comb 0 4 1 5) (.mul (.var 3) (.var 6))) (.sub (.const (2 ^ 52 - 1)) (.smul (2 ^ 572) (.var 2)))], [7]⟩⟩
def enterSpec : Spec := ⟨0, side (below 8 1 (2 ^ 16)) [] [limbs 64 0 9 1], side (below 0 11) [] [limbs 52 0 11 1], ⟨1, [.add (.smul 2 (.var 0)) (.const (2 ^ 571))], [1]⟩⟩
def signedSpec (s : Int) : Spec :=
  ⟨2 ^ 576, side ((0, ⟨s, s⟩) :: below 1 11) [] [limbs 52 1 11 1], side [] [] [limbs 64 0 9 1], ⟨1, [.smul (1 + 2 * s) (.sub (.var 0) (.const (2 ^ 571)))], [1]⟩⟩
def sixthSpec : Spec :=
  ⟨2 ^ 576, side (below 0 1 128) [] [one 0, limbs 64 1 9 1, limbs 64 10 9 1], side (below 8 1 (2 ^ 58) ++ below 9 1 64) [] [(9, 1) :: limbs 64 0 9 64],
    ⟨3, [.add (.var 1) (.mul (.var 0) (.var 2))], [3]⟩⟩

def raiseSpec (size : Nat) : Spec :=
  let (n, top) := ((size + 63) / 64, if size = 521 then 2 ^ 9 else 1)
  ⟨0, side (if size = 521 then below 8 1 (2 ^ 9) else []) [] [limbs 64 0 n 1], side (below 0 11 ++ below 11 1 64 ++ below (12 + n.min 8) (9 - n.min 8) top) []
    [limbs 52 0 11 1 ++ (11, if size = 521 then -2 else -2 * (2 ^ 128 + 2 ^ 96 - 2 ^ 32 + 1)) :: limbs 64 12 9 (-2), (11, 2 ^ size) :: limbs 64 12 9 1], ⟨1, [.const (2 ^ 571), .smul 64 (.var 0)], [1, 2]⟩⟩

arith_cert raise384_ok : raiseSpec 384 on (raise 384)
arith_cert raise521_ok : raiseSpec 521 on (raise 521)
arith_cert update_ok : updateSpec on (update 11)
arith_cert short_ok : shortSpec on (update 8)
arith_cert enter_ok : enterSpec on enter
arith_cert plus_ok : signedSpec 0 on signed
arith_cert minus_ok : signedSpec (-1) on signed
arith_cert sixth_ok : sixthSpec on sixth

end NistP.Small.X86.Inv52
