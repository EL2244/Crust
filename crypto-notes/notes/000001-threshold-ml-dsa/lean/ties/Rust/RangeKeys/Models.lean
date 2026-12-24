import Rust.Std.Funs
/-! A call that only derived Debug output makes. -/
open Aeneas Aeneas.Std Result
/-- Printing a value with two fields changes nothing that a proof reads. -/
def core.fmt.Formatter.debug_tuple_field2_finish (f : core.fmt.Formatter) (_ : Str)
    (_ _ : Dyn (fun _dyn => core.fmt.Debug _dyn)) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) := ok (.Ok (), f)
