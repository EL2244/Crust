import MoulinProg.HearCode
import MoulinProg.OPhaseCode
import Lang.LinkDef
import MoulinProg.Keep
/-! Prints the programs, in the order of JCode.shipped. It is built as a native program. No theorem uses it. -/
open Threshold.JCode in
def main (args : List String) : IO UInt32 := Threshold.Lang.Keep.main
  ([j_makee, j_keygene, j_batche, j_leavee, j_joine, j_firste, j_stepe, j_begin, j_phase, j_closee, j_handede, j_free, j_assist, j_hear, j_asm].map (·.link)) args
