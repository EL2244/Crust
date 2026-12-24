import Sylvanite.Spec.Uc.Functionality
import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
/-! `moveCall`: a call of the environment, moved over another hash function. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Final.Uc
open Model
variable {Q Q' O Leak : Type} {R : Q → Type} {R' : Q' → Type} {M' : Model Q' R'} {W : World Q R O} {τ : Type}
  {h : ∀ x, τ → PMF (SumR W.M.RE (SumR R fun _ => O) x × τ)}
/-- A call, over another hash function. -/
def moveCall {free' : Q' → Prop} : ∀ q : Call fun _ : Q => False, Env M' free' Leak (q.Ans R Leak)
  | .hash _ h => h.elim
  | .key src => call (RG := Call.Ans R' Leak) (.key src)
  | .corrupt i => call (RG := Call.Ans R' Leak) (.corrupt i)
  | .upkeep i => call (RG := Call.Ans R' Leak) (.upkeep i)
  | .eval i t r => call (RG := Call.Ans R' Leak) (.eval i t r)
  | .value i t x => call (RG := Call.Ans R' Leak) (.value i t x)
  | .check i t x y => call (RG := Call.Ans R' Leak) (.check i t x y)
  | .cli q => call (RG := Call.Ans R' Leak) (.cli q)

end Final.Uc
end Sylvanite
