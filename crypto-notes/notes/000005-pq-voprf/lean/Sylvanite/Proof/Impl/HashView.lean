import Sylvanite.Spec.Code.HashView
import Sylvanite.Gen.T.Xof
import Sylvanite.Spec.Sampler
/-! How the machine values of the hashing code are read as specification values. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl

/-- An implementation of `Xof` hands out the words of `view x` in order. -/
structure XofSpec {X : Type} (inst : xof.Xof X) where
  inv : X → Prop
  view : X → ℕ → Word
  word : ∀ x, inv x →
    inst.word x ⦃ w x' => inv x' ∧ w.bv = view x 0 ∧ view x' = fun n => view x (n + 1) ⦄
  fill : ∀ x (out : Slice U64), inv x →
    inst.fill x out ⦃ x' out' => inv x' ∧ wordsV out'.val = (List.range out.length).map (view x) ∧
      view x' = fun n => view x (n + out.length) ⦄

end Sylvanite.Impl
