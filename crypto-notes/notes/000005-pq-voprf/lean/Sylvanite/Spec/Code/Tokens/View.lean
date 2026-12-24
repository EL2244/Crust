import Sylvanite.Spec.Code.HashView
import Sylvanite.Spec.Math.Tokens.DirModel
import Sylvanite.Gen.Tokens.T.Directory
import Sylvanite.Gen.Tokens.T.Message
/-! How the values of code/tokens are read as specification values. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

def kindV (k : kind.Kind) : Kind := ⟨k.value.val, k.outputs.val, k.tagged, k.key_len.val, k.max_public_key.val,
  k.min_request.val, k.max_request.val, k.response.val⟩
def challengeV (c : message.Challenge) : Challenge :=
  ⟨c.kind.val, bytesV c.issuer.val, bytesV c.context.val, bytesV c.origin_info.val⟩
def tokenV (t : message.Token) : Token :=
  ⟨t.kind.val, bytesV t.nonce.val, bytesV t.digest.val, bytesV t.key_id.val, bytesV t.auth.val⟩
def entryV (e : directory.Entry) : Entry := ⟨e.kind.val, bytesV e.key.val, e.not_before.val, e.not_after.val⟩
end Sylvanite.Impl.Tok
