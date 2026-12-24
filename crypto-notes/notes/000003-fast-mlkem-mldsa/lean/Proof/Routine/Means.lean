import TCB.Means
import Spec.Real
import Proof.Twin.Fips202
import Proof.Routine.Statement
namespace PQ

/-- The routine computes a function that satisfies the contract. -/
def Means (p : Isa.Core.Program) (name : String) (μ : Meaning) : Prop :=
  Routine p name μ.sig (fun x => μ.pre (cut μ.sig.inSizes x))
    fun x y => μ.post (cut μ.sig.inSizes x) (cut μ.sig.outSizes y)

end PQ
