/-! The place of keccak_f in the binaries of the signer (false: x86-64, true: AArch64). -/
namespace MlDsa.OnBinary
def place : Bool → Nat | false => 28112 | true => 22384
end MlDsa.OnBinary
