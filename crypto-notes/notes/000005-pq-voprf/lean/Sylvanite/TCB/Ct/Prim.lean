import Aeneas
/-! Trusted: the primitives of code/ct (prim.rs, check.rs). tools/ct_models/run.py checks that their assembly does nothing. -/
open Aeneas Aeneas.Std Result

/-- Whether the code is built for wasm32. The theorems hold for both values. -/
class Sylvanite.CtTarget where
  wasm : Bool

def ct_code.prim.wasm [t : Sylvanite.CtTarget] : Result Bool := ok t.wasm
/-- Assembly without effect, or `core::hint::black_box` on other targets. -/
def ct_code.prim.hide64 (x : Std.U64) : Result Std.U64 := ok x
def ct_code.prim.hide32 (x : Std.U32) : Result Std.U32 := ok x
def ct_code.check.public (x : Std.U64) : Result Std.U64 := ok x
def ct_code.check.mark {T : Type} (_how : Std.U64) (_x : T) : Result Unit := ok ()
/-- `core::hint::black_box`. -/
def ct_code.prim.hide_ref {T : Type} (x : T) : Result T := ok x
/-- `core::hint::select_unpredictable`. -/
def ct_code.prim.select64 (b : Bool) (x y : Std.U64) : Result Std.U64 := ok (if b then x else y)
