/-! The place of keccak_f in the binaries (false: x86-64, true: AArch64). -/
namespace Threshold.Moulin.Perm
def moulinK : Bool → Nat | false => 437200 | true => 312576
end Threshold.Moulin.Perm
