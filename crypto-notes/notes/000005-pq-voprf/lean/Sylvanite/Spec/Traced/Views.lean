import Sylvanite.Gen.Api
import Sylvanite.Spec.Leak.Trace
/-! The public parts of keys and sessions. -/
open sylvanite_core
namespace Sylvanite.Leak

/-! The suite (its parameters or its number), lengths and flags. -/
def shapeKey (k : keygen.Key) := (lenV k.a, lenV k.body.b, lenV k.body.u, lenV k.body.v, lens₃ k.mx)
def shapePublic (k : api.PublicKey) := (k.cx, shapeKey k.key)
def shapeSession (s : api.Session) :=
  (s.id, s.used, lenV s.st.info, lens s.st.inputs, lenV s.st.src, lenV s.st.blind, lenV s.st.ct)
def shapeServer (s : api.Server) :=
  (s.cx, shapeKey s.key.key, lenV s.key.st, lenV s.key.ek.k, lenV s.second, lenV s.sk, s.check)
def shapeEvaluator (s : api.Evaluator) := (s.cx, lenV s.ek.k)

/-- With the statement matrix of the public key, for calls that verify proofs. -/
def loadedServer (s : api.Server) := (shapeServer s, s.key.key.mx)
/-- The key id is the published reference. -/
def viewServer (s : api.Server) := (loadedServer s, s.key.key.kid)
end Sylvanite.Leak
