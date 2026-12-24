import Sylvanite.Gen.Tokens.Lists
import Sylvanite.Proof.Impl.Tokens.MachineCalls
import Sylvanite.Proof.Math.Tokens.Ends
/-! lists.rs: the date of a list. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem dated_spec (x : U64) (t : Slice U8) (h : t.length ≤ 2 ^ 30) :
    lists.dated x t ⦃ r => bytesV r.val = be 8 x.val ++ bytesV t.val ⦄ := by
  unfold lists.dated
  step with put64_spec as ⟨a, ha, la⟩
  have : a.deref.length = 8 := by simpa [alloc.vec.Vec.deref] using la
  refine WP.spec_mono (Cl.c_join _ _ (by omega)) fun r e => ?_
  simpa [ha, alloc.vec.Vec.deref] using e

end Sylvanite.Impl.Tok
