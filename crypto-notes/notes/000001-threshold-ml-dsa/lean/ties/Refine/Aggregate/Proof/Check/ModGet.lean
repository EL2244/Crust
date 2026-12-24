import Refine.Aggregate.Proof.Check.Get

namespace Refine.Aggregate.Check.Mod
open Aeneas Aeneas.Std Result aggregate_verify

@[simp] theorem get_byte_module : header.Version.byte .Module = ok 125#u8 := rfl

end Refine.Aggregate.Check.Mod
