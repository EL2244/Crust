import Sylvanite.Spec.Traced.Says.Forms
import Sylvanite.Spec.Traced.Schemes
/-! What the methods of `Plain` (scheme.rs) declassify: what the call of api.rs in them does. The methods left out declassify nothing. -/
open Aeneas.Std sylvanite_core sylvanite_core.Shipped
namespace Sylvanite.Leak.Says.Scheme
open Of.sylvanite_core Plain
noncomputable section
variable (c : U8) (k : Key) (a b tag : Slice U8) (xs : alloc.vec.Vec (alloc.vec.Vec U8))

def validate := givenOk (api.parse_ref b) fun r => pubs (api.PublicKey.validate.tr Of.shake.tr c a r)
def shorten := pubs (api.PublicKey.shorten.tr Of.shake.tr c a)
def fromShort := givenOk (api.parse_ref b) fun r => pubs (api.PublicKey.from_short.tr Of.shake.tr c a r)
def blind (coins : Slice U8) := givenSome (scheme.seed_coins coins) fun s => pubs (api.PublicKey.blind.tr Of.shake.tr k xs tag s)
def finalize (s : State) (response : Slice U8) := pubs (api.PublicKey.finalize.tr Of.shake.tr k s response)
def generate (coins : Slice U8) := givenSome (scheme.seed_coins coins) fun s => pubs (api.Server.generate.tr Of.shake.tr c s)
def load := pubs (api.Server.load.tr Of.shake.tr c a)
def blindEvaluate (s : Secret) (request tag : Slice U8) := pubs (api.Server.blind_evaluate.tr Of.shake.tr s request tag)
def evaluator := pubs (api.Evaluator.load.tr c a)
def evaluate (e : Eval) (x tag : Slice U8) := pubs (api.Evaluator.evaluate.tr Of.shake.tr e x tag)
def verify (e : Eval) (x tag y : Slice U8) := pubs (api.Evaluator.verify.tr Of.shake.tr e x tag y)

/-- Whether the generator failed (`Rand.marks`), and `w` of the coins. -/
def drawn (p : Rand) (r : p.Self) (w : Slice U8 → Pubs) :=
  pubs (p.d.1 r params.DIGEST_BYTES) ++ given (p.inst.draw r params.DIGEST_BYTES) fun x => x.1.elim [] (w ·.deref)

end
end Sylvanite.Leak.Says.Scheme
