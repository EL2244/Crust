import Sylvanite.Spec.Code.Tokens.View
import Sylvanite.Gen.Tokens.Kind
import Sylvanite.Gen.Tokens.T.Message
import Sylvanite.Gen.Tokens.T.Mirror
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Proof.Math.Tokens.DirModel
/-! How the values of code/tokens are read as specification values. -/
open Aeneas Aeneas.Std Result sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

def requestV (r : message.Request) : Request :=
  ⟨kindV r.kind, r.truncated.bv, bytesV r.blinded.val, bytesV r.extensions.val⟩
abbrev entriesV (l : List directory.Entry) : List Entry := l.map entryV
def dirV (d : directory.Directory) : Directory := ⟨bytesV d.uri.val, d.keys.val.map entryV⟩

def consistentV (c : directory.Consistent) : Dir.Consistent :=
  ⟨dirV c.listed, 0⟩
def mirrorV (m : mirror.Mirror) : Dir.Mirror :=
  ⟨dirV m.served, m.at.val, m.seen.val.map entryV, m.dropped.val.map entryV⟩

end Sylvanite.Impl.Tok
