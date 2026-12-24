import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Runs.RunTrue
namespace Gyre.Async.JoinRun
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]

def readsTo (k : ℕ) : ℕ := if k = 4 then 3 else k
def Holds (f : ℕ) (T : ℕ → List A) (k : ℕ) (vals : List (Step × List A)) : Prop :=
  ∀ j < k, valsAt vals (.pre j) = padded f (T j)
end Gyre.Async.JoinRun
