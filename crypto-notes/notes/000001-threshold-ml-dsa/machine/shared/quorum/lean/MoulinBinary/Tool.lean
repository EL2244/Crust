import MoulinBinary.ToolBuild
import MoulinBinary.BinKit
import MoulinProg.HearCode
import MoulinProg.OPhaseCode
/-! Tool: compiles the programs of the protocol with an honest majority. No theorem uses it. -/
open Threshold Small Threshold.JCode
def main (args : List String) : IO UInt32 :=
  Tool.mainK [j_makee, j_keygene, j_batche, j_leavee, j_joine, j_firste, j_stepe, j_begin, j_phase, j_closee, j_handede, j_free, j_assist, j_hear, j_asm]
    (fun C => (C.wide lanedM).vec) args
