import Processor.Stmt
/-! A binary that never returns. -/
namespace MlDsa.Processor

/-- Each entry is a jump to itself. -/
def spin (ε : Type) : Bool → Binary ε
  | false => ⟨Machine.x64, ⟨0xEB :: 0xFE :: .replicate 14 0, 0, []⟩, fun _ => (0, 0)⟩
  | true => ⟨Machine.a64, ⟨[0, 0, 0, 0x14], 0, []⟩, fun _ => (0, 0)⟩
end MlDsa.Processor
