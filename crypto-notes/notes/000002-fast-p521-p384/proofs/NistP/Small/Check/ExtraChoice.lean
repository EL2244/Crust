import NistP.Small.Check.ExtraText
/-! # Calls that choose no routine: TUNED and the word CHOICE come from the input (part of the statements) -/
namespace NistP.Small.Extra.Form
open Text
variable (F : Form) (D : Dump)

/-- Two words of the input that `caller` overwrites: those under the stamp and under the first program of the extra -/
def choiceAt : Nat := F.restAt + 8
def tunedAt : Nat := F.restAt + 8 + (D.more.headD default).1

/-- As `caller`, with any CHOICE, and with TUNED or without -/
def looseCaller (head : List Nat) (stamp := s!"head[{stampAt}]") (shown := false) : String :=
  edits (F.caller D head stamp shown) [("  int status =", s!"  c.opaque[CHOICE] = in[{F.choiceAt}], c.opaque[CPU] |= in[{F.tunedAt D}] & 65536;\n  int status =")]

/-- As `anyCaller`, with any CHOICE -/
def anyLoose (head : List Nat) (mask value skew : Nat) : String :=
  edits (F.anyCaller D head mask value skew) [("  int status =", s!"  all[CHOICE] = in[{F.choiceAt}];\n  int status =")]

end NistP.Small.Extra.Form
