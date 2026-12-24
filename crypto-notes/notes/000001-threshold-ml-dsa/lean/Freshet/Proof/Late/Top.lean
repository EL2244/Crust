import Freshet.Proof.Late.Sets
import Freshet.Proof.Late.Ahead
import Freshet.Proof.Late.Budget
import Freshet.Proof.Late.Laws
import Freshet.Proof.Late.Keeps
import Freshet.Proof.Late.Split
import Freshet.Proof.Late.Ratio
import Freshet.Proof.Late.Unsets
import Freshet.Proof.Late.Ends
/-! # The core's bound with one term of MLWE, from the steps of its plan -/
namespace Freshet.Core.Late

theorem bound_core : Bound :=
  bound_of (realHalf_of sets ahead_step budget laws keeps) (guess_of split ratio Unsetting.unsets ends)
end Freshet.Core.Late
