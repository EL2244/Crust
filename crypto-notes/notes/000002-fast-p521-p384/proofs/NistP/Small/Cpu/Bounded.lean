import NistP.Small.Cpu.Crated
/-! # TUNED without IFMA -/
namespace NistP.Small.Cpu
open Isa NistP.Edge NistP.Edge.Sym NistP.Edge.Isa NistP.SmallBase.Words
set_option maxRecDepth 100000

/-- Where a feature of IFMA's list or a part of its state is missing, TUNED comes only from AMD or on the model of Skylake's and Cascade Lake's servers. -/
def bounded : List Other := (ifma.flatMap fun f => (input f, 1, 0, f.place.2.2.1) :: f.place.2.2.2.map (12, 1, 0, ·)).eraseDups.map fun b =>
  { fixed := [b], apart := [(1, 0xffffffff, 0x68747541, 0), (4, 0xffffffff, 0x5065, 4)], mask := 65536, want := 0, safe := false }

/-- STATUS: fastp_cpu sets TUNED only as `bounded` says. -/
theorem cpu_bounded : Acts asks.cX86 ask fun x y => ∀ k ∈ bounded, k.Holds x y := others_ways (show Walks _ Text.rules [] ask (fans 0 0 (fun _ => true) fun w => bounded.all (·.ok w.π w.fn)) by walks [] Plot.fan)
/-- STATUS: so does Cpu::detect. -/
theorem bounded_x86 : Acts asks.rustX86 ask fun x y => ∀ k ∈ bounded, k.Holds x y := others_ways (show Walks _ Text.rules [] ask (fans 0 0 (fun _ => true) fun w => bounded.all (·.ok w.π w.fn)) by walks [] Plot.fan)

end NistP.Small.Cpu
