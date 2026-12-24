import MoulinProg.SStartCode
import MoulinProg.OPhaseCode
import Moulin.Game
import Lang.LinkDef
/-! The program of each entry, and the program that is printed. -/
namespace Threshold.JCode
def entry : Moulin.Entry → Lang.Proc
  | .make => j_makee | .keygen => j_keygene | .batch => j_batche | .leave => j_leavee | .join => j_joine | .first => j_firste
  | .step => j_stepe | .begin => j_begin | .phase => j_phase | .close => j_closee | .handed => j_handede
  | .free => j_free
def entries : List Moulin.Entry := [.make, .keygen, .batch, .leave, .join, .first, .step, .begin, .phase, .close, .handed, .free]
def shipped : List Lang.Proc := (entries.map fun e => (entry e).link) ++ [j_asm.link]
end Threshold.JCode
