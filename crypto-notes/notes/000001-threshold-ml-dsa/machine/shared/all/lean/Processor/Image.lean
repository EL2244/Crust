import Processor.Stmt
/-! How a binary is written down. -/
namespace Threshold.Processor

/-- hooks: a key, then place, function and number of parts. entries: name, place and workspace. -/
def written {ε : Type} (T : Target) (parts : List (Nat × Nat)) (stack : Nat) (hooks : List (Nat × Nat × Dom × Nat))
    (entries : List (String × Nat × Nat)) (code : ε → Lang.Proc) : Binary ε :=
  ⟨T, ⟨unpack parts, stack, hooks.map (·.2)⟩, fun e => (entries.lookup (code e).head.name).getD (0, 0)⟩

end Threshold.Processor
