import Sylvanite.Spec.Code.HashView
import Sylvanite.Spec.SpongeOver
import Sylvanite.Gen.T.Perm
/-! The code of src/sponge.rs takes the permutation from an instance of `Perm`. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite
open Impl

def Impl.stateV (a : Array U64 25#usize) : KState := fun i => (a.val[i.val]!).bv

/-- The `l`-th of four states that are stored word by word, side by side. -/
def Impl.state4V (a : Array (Array U64 4#usize) 25#usize) (l : ℕ) : KState :=
  fun i => ((a.val[i.val]!).val[l]!).bv

/-- An instance of `Perm` that computes `f`, on one state and on four. -/
class Permuting (f : outParam (KState → KState)) extends Perm where
  f1600_spec : ∀ a, f1600 a ⦃ r => stateV r = f (stateV a) ⦄
  f1600x4_spec : ∀ a, f1600x4 a ⦃ r => ∀ l < 4, state4V r l = f (state4V a l) ⦄

end Sylvanite
