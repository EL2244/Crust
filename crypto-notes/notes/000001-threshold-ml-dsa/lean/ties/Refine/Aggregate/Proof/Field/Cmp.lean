import Refine.Aggregate.Proof.Field.Small
import Refine.Aggregate.Proof.Field.Wide
open aggregate_verify.subfield

namespace Refine.Aggregate.Field
open Aeneas Aeneas.Std Result Aeneas.Std.WP aggregate_verify

@[step] theorem S2_ne_default_spec (a b : S2) :
    core.cmp.PartialEq.ne.trait_default (S2.Insts.CoreCmpPartialEqS2) a b ⦃ r => r = true ↔ toE2 a ≠ toE2 b ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  refine spec_bind (S2_eq_spec a b) fun r h => (spec_ok _).2 ?_
  rw [Ne, ← h]; simp

@[step] theorem S2_ne_spec (a b : S2) :
    (S2.Insts.CoreCmpPartialEqS2).ne a b ⦃ r => r = true ↔ toE2 a ≠ toE2 b ⦄ := by
  refine spec_bind (S2_eq_spec a b) fun r h => (spec_ok _).2 ?_
  rw [Ne, ← h]; simp

theorem S2_clone_eq (a : S2) : S2.Insts.CoreCloneClone.clone a = ok a := rfl

@[step] theorem E_ne_default_spec (a b : field.E 4#usize) :
    core.cmp.PartialEq.ne.trait_default (field.E.Insts.CoreCmpPartialEqE 4#usize) a b ⦃ r => r = true ↔ toE4 a ≠ toE4 b ⦄ := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  refine spec_bind (E_eq_spec a b) fun r h => (spec_ok _).2 ?_
  rw [Ne, ← h]; simp

@[step] theorem E_ne_spec (a b : field.E 4#usize) :
    (field.E.Insts.CoreCmpPartialEqE 4#usize).ne a b ⦃ r => r = true ↔ toE4 a ≠ toE4 b ⦄ := by
  refine spec_bind (E_eq_spec a b) fun r h => (spec_ok _).2 ?_
  rw [Ne, ← h]; simp

end Refine.Aggregate.Field

namespace Aggregate.Reader
export Refine.Aggregate.Field (S2_ne_default_spec S2_ne_spec S2_clone_eq E_ne_default_spec E_ne_spec)
end Aggregate.Reader
