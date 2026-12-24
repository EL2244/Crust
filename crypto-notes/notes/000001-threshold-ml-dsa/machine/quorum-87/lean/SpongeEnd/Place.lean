/-! The place of keccak_f in the binaries (false: x86-64, true: AArch64). -/
namespace Threshold.Moulin.Perm
def moulinK : Bool → Nat | false => 437760 | true => 313344
end Threshold.Moulin.Perm
