/-! The place of keccak_f in the binaries of the signer (false: x86-64, true: AArch64). -/
namespace MlDsa.OnBinary
def place : Bool → Nat | false => 28560 | true => 22928
end MlDsa.OnBinary
