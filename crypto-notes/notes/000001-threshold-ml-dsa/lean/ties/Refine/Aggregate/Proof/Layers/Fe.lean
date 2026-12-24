import Refine.Aggregate.Proof.Field.Cmp
import Refine.Aggregate.Proof.Layers.Base

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Refine.Aggregate.Field

theorem feOk_S2 : FeOk aggregate_verify.subfield.S2.Insts.Aggregate_verifySubfieldFe toE2 where
  zero := (spec_ok _).2 toE2_Fe_ZERO
  one := (spec_ok _).2 toE2_Fe_ONE
  add := S2_add_spec
  addAssign := S2_add_assign_spec
  mul := S2_mul_spec
  eq := S2_eq_spec
  ne := S2_ne_spec
  clone := S2_clone_eq

end Refine.Aggregate.Layers
