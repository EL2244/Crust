import NistP.Word.NormSound
import NistP.Word.CoversSound
import NistP.Word.LanesTopSound
import NistP.Word.AgreeSound
import NistP.Kernel.EitherSound
/-! # Controls: what the comparisons of word functions accept and refuse -/
namespace NistP.Word.Controls
open Isa Isa.Sym

def F0 : Calls := ⟨fun _ _ => [], fun _ _ => True⟩
def f1 : Fn := ⟨2, [.op .add (.n 0) (.n 1) (.c 0), .op .shr (.n 2) (.c 8) (.c 0), .op .and (.n 3) (.c 255) (.c 0)], [.n 4]⟩
def f2 : Fn := ⟨2, [.op .add (.n 1) (.n 0) (.c 0), .cat [⟨.n 2, 8, 8⟩]], [.n 3]⟩
def f3 : Fn := ⟨2, [.op .add (.n 1) (.n 0) (.c 0), .cat [⟨.n 2, 8, 7⟩]], [.n 3]⟩

-- two different texts of one function are accepted, in the kernel
theorem same : ∀ x, f1.eval F0 x = f2.eval F0 x := sameFn_sound (Inlines.nil F0) (t := .nil) (d := 0) (by decide +kernel)

-- a wrong function is refused by each checker, and it is wrong
example : sameFn .nil 0 f1 f3 = false := by decide +kernel
example : covers .nil 0 f1 f3 = false := by decide +kernel
example : sameByCases f1 f3 [([], [0])] = false := by decide +kernel
example : Lanes.sameEither f1 f3 [([], [0])] = false := by decide +kernel
example : Lanes.lanesFirst f1 f3 [([], [0])] = false := by decide +kernel
example : f1.eval F0 [0x8000, 0] ≠ f3.eval F0 [0x8000, 0] := by decide +kernel

-- empty lists, ill-formed bodies, fewer results, unknown callees are not acceptance
example : sameByCases f1 f3 [] = false := by decide +kernel
example : sameFn .nil 0 f1 ⟨2, [], []⟩ = false := by decide +kernel
example : sameFn .nil 0 ⟨1, [.op .add (.n 5) (.n 0) (.c 0)], [.n 1]⟩ ⟨1, [.op .add (.n 5) (.n 0) (.c 0)], [.n 1]⟩ = false := by decide +kernel
example : sameFn .nil 0 ⟨1, [.app 0 [.n 0] 1], [.n 1]⟩ ⟨1, [.app 1 [.n 0] 1], [.n 1]⟩ = false := by decide +kernel
example : agree [some f1] [some f3] [(0,0)] = false := by decide +kernel
example : agree [none] [some f3] [(0,0)] = false := by decide +kernel

-- `sameFn` leaves assertions aside, `covers` does not
def fa : Fn := ⟨1, [.assert (.n 0)], [.n 0]⟩
def fb : Fn := ⟨1, [], [.n 0]⟩
example : sameFn .nil 0 fb fa = true := by decide +kernel
example : covers .nil 0 fb fa = false := by decide +kernel

end NistP.Word.Controls
