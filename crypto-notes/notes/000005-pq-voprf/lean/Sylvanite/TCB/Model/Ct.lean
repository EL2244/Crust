import Aeneas
/-! The value barriers of code/ct return their argument. Proved of its code in TCB/Ct/Holds.lean. -/
open Aeneas Aeneas.Std Result

def sylvanite_ct.barrier64 (x : Std.U64) : Result Std.U64 := ok x
@[step] theorem sylvanite_ct.barrier64_spec (x : Std.U64) : sylvanite_ct.barrier64 x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.barrier64]

def sylvanite_ct.wasm_barrier64 (x : Std.U64) : Result Std.U64 := ok x
@[step] theorem sylvanite_ct.wasm_barrier64_spec (x : Std.U64) : sylvanite_ct.wasm_barrier64 x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.wasm_barrier64]

def sylvanite_ct.barrier32 (x : Std.U32) : Result Std.U32 := ok x
@[step] theorem sylvanite_ct.barrier32_spec (x : Std.U32) : sylvanite_ct.barrier32 x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.barrier32]

def sylvanite_ct.wasm_barrier32 (x : Std.U32) : Result Std.U32 := ok x
@[step] theorem sylvanite_ct.wasm_barrier32_spec (x : Std.U32) : sylvanite_ct.wasm_barrier32 x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.wasm_barrier32]

def sylvanite_ct.barrier8 (x : Std.U8) : Result Std.U8 := ok x
@[step] theorem sylvanite_ct.barrier8_spec (x : Std.U8) : sylvanite_ct.barrier8 x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.barrier8]

def sylvanite_ct.wasm_barrier8 (x : Std.U8) : Result Std.U8 := ok x
@[step] theorem sylvanite_ct.wasm_barrier8_spec (x : Std.U8) : sylvanite_ct.wasm_barrier8 x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.wasm_barrier8]
