import NistP.Small.Extra.Extend
/-! # fastp_extend on a curve with any method for ECDH (statement) -/
namespace NistP.Small.Extra
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

/-- As `extendIR`; the places of programs and tables (words 183 to 193), the low byte of the method (251) and all that follows it are inputs. -/
def whichever (heads : List (String × String)) (lowered field : String) (D : Dump) (head : List ℕ) (mask value : ℕ) : Program :=
  let P := Init.program lowered field (heads ++ C.system) fun o => edits (extender D head mask value o)
    [("  was[109] =", s!"  copy(was + 183, in + 183, 11), was[251] = in[251] & 255, copy(was + 252, in + 252, {known D head - 252});\n  was[109] =")]
  { P with funcs := P.funcs ++ [("fastp_to_extend", ⟨4, 4, .ret (flat "@fastp_extend" [.get 2, k 0, .get 3, k 0])⟩)] }

end NistP.Small.Extra
