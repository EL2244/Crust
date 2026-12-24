import Sylvanite.Spec.Suite
import Sylvanite.Spec.Tokens.Wire
/-! The token type of a verifiable suite. -/
namespace Sylvanite

@[reducible] protected def SuiteId.kind : SuiteId → Tok.Kind
  | .V192T => ⟨0x5304, 1, true, num(digestBytes + 1), num(maxKeyV192T), num(minReqV192T), num(maxReqV192T), num(fpBytes + digestBytes)⟩
  | .B192 => ⟨0x5305, 31, false, num(digestBytes + 1), num(maxKeyB192), num(minReqB192), num(maxReqB192), num(31 * fpBytes + digestBytes)⟩
  | _ => ⟨0x5303, 1, false, num(digestBytes + 1), num(maxKeyV192), num(minReqV192), num(maxReqV192), num(fpBytes + digestBytes)⟩

end Sylvanite
