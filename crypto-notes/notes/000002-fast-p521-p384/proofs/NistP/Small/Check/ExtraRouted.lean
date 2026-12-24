import NistP.Small.Check.ExtraText
/-! # Calls whose last resort is fastp_verify, on curves with routines (part of the statements) -/
namespace NistP.Small.Extra.Form
open Text

/-- As `anyCaller`, with the bits of PACE that runs with routines have to show (see Text.anyCaller) -/
def anyRouted (F : Form) (D : Dump) (head : List Nat) (mask value skew : Nat) : String :=
  edits (F.anyCaller D head mask value skew) [(s!"all[{curveWords + 23}]", s!"all[{curveWords + 24}]"), ("  int status =", "  behind[23] = (cpu >> 6 & 1) | (cpu >> 13 & 1) << 8;\n  int status =")]

end NistP.Small.Extra.Form
