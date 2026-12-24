import NistP.Small.Cpu.Values
import NistP.Small.Cpu.CFaults
/-! # Injected faults against ranges -/
namespace NistP.Small.Cpu
open Isa NistP.Edge

def within' (t f : String) : Bool := (leaves (asking t f) ask 40 []).any (·.all fun x => ranges.all (among · x.1 x.2))
/-- Another bit for a model, another model, or SPACED on Ice Lake. -/
#control refused_ranges : within' cX86 "@fastp_cpu" && within' smallX86 "@detect" &&
    [(", 8192", ", 16384"), ("49263", "49264"), ("24682", "24683")].all (fun e => (seeded cX86 e.1 e.2).any (!within' · "@fastp_cpu")) && (seeded smallX86 "41069" "41070").any (!within' · "@detect")

end NistP.Small.Cpu
