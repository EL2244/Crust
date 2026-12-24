import Isa.Word.Text
import NistP.Cert.Inv.Specs
import NistP.Spec.Params
/-! # The parts of INVERT in machine_x86_64.S (invert.sh), and what certificates show of them -/
namespace NistP.Small.X86.Invert
open NistP.Arith NistP.Cert.Inv

fn_table inv384 from "inv384.fn"
fn_table inv521 from "inv521.fn"

/-- n: the top limb, which has a sign; zeros above it -/
def ranges (n s : Nat) (most top : Int) : Ranges := (List.range n).map (fun i => (s + i, ⟨0, most⟩)) ++ [(s + n, ⟨-top, top⟩)] ++ (List.range (17 - n)).map fun i => (s + (n + 1 + i), ⟨0, 0⟩)
def tight : Int := 2 ^ 30 - 1
def loose : Int := 2 ^ 31 - 1
def rowIn (n : Nat) (a b : Int) : Side :=
  side ([(0, ⟨-2 ^ 30, 2 ^ 30⟩), (1, ⟨-2 ^ 30, 2 ^ 30⟩)] ++ ranges n 2 a (2 ^ 20) ++ ranges n 20 b (2 ^ 20)) [] [[(0, 1)], [(1, 1)], limbs 30 2 (n + 1) 1, limbs 30 20 (n + 1) 1]
/-- After the number: the limb that is dropped. -/
def exactSpec (n : Nat) : Spec :=
  ⟨0, rowIn n tight tight, side (ranges n 0 tight (2 ^ 40) ++ [(18, ⟨0, 2 ^ 30 - 1⟩)]) [] [(18, 1) :: limbs 30 0 (n + 1) (2 ^ 30)], ⟨4, [comb 0 2 1 3], [4]⟩⟩
/-- After this: the multiple of m, from j on. -/
def modSpec (n m : Nat) (j a b : Int) : Spec :=
  ⟨0, rowIn n a b, side (ranges n 0 tight (2 ^ 40) ++ [(18, ⟨0, 2 ^ 30 - 1⟩), (19, ⟨j, j + 2 ^ 30 - 1⟩)]) [] [(18, 1) :: (19, -m) :: limbs 30 0 (n + 1) (2 ^ 30)], ⟨4, [comb 0 2 1 3], [4]⟩⟩
def zeroSpec (n : Nat) : Spec := ⟨2 ^ 30, { rowIn n loose loose with elems := [] }, side [(18, ⟨0, 2 ^ 30 - 1⟩)] [] [[(18, 1)]], ⟨0, [.const 0], [0]⟩⟩
def small (n : Nat) : Ranges := (List.range 18).map fun i => (i, ⟨0, if i ≤ n then 2 ^ 30 - 1 else 0⟩)
def enterSpec (n m : Nat) : Spec :=
  ⟨0, side ((List.range 9).map fun i => (i, ⟨0, min (2 ^ 64 - 1) ((m - 1) / 2 ^ (64 * i))⟩)) [] [limbs 64 0 9 1], side (small n) [] [limbs 30 0 18 1], ⟨1, [], [0]⟩⟩
def leaveSpec : Spec := ⟨0, side (small 17) [] [limbs 30 0 18 1], side [] [] [limbs 64 0 9 1], ⟨1, [], [0]⟩⟩

end NistP.Small.X86.Invert
