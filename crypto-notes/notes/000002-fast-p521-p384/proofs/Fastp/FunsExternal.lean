import Fastp.Steps
import Aeneas
import Fastp.Types
/-! # What the translation leaves outside: models written by hand (trusted), and what stays unknown -/
open Aeneas Aeneas.Std Result fastp

/-! ## core -/

/-- The names that the translation of core's div_ceil gives to / and %. -/
def Aeneas.Std.Usize.div (x y : Usize) : Result Usize := x / y
def Aeneas.Std.Usize.rem (x y : Usize) : Result Usize := x % y

/-- The library's toStr, with its side condition checked by the kernel. -/
def fastp.toStr (s : String) (h : s.toByteArray.size ≤ 99 := by decide +kernel) : Str := Aeneas.Std.toStr s (h.trans (by scalar_tac))

@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type} (x : T) : Result T := ok x

@[rust_fun "core::slice::{[@T]}::first_chunk"]
def core.slice.Slice.first_chunk {T : Type} (N : Usize) (s : Slice T) : Result (Option (Array T N)) :=
  ok (if h : N.val ≤ s.val.length then some (.from (s.val.take N.val) (by simpa using h)) else none)

@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened {T : Type} {N : Usize} (s : Slice (Array T N)) : Result (Slice T) :=
  let l := (s.val.map (·.val)).flatten
  if h : l.length ≤ Usize.max then ok (.from l h) else fail .panic

/-- The arrays of s, filled in turn from l; s itself if l has another length, which Rust's types exclude. -/
def unflatten {T : Type} {N : Usize} (s : Slice (Array T N)) (l : Slice T) : Slice (Array T N) :=
  if h : l.val.length = s.val.length * N.val then
    .from (List.ofFn fun i : Fin s.val.length => .from ((l.val.drop (i * N.val)).take N.val) (by
      have : (i.val + 1) * N.val ≤ s.val.length * N.val := Nat.mul_le_mul_right _ i.isLt
      rw [List.length_take, List.length_drop, h]; rw [Nat.add_mul] at this; omega)) (by simp)
  else s

@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened_mut"]
def core.slice.SliceArray.as_flattened_mut {T : Type} {N : Usize} (s : Slice (Array T N)) :
    Result (Slice T × (Slice T → Slice (Array T N))) := do
  let l ← core.slice.SliceArray.as_flattened s
  ok (l, unflatten s)

/-! ## Barriers, hints and modes, which change no value -/

def arch.prefetch_line (_ : U64) : Result Unit := ok ()
def arch.opaque (x : U64) : Result U64 := ok x
def arch.escape {T : Type} (x : Slice T) : Result (Slice T) := ok x
def other.escape {T : Type} (x : Slice T) : Result (Slice T) := ok x
def arch.clear_registers (_ : U64) : Result Unit := ok ()
opaque arch.mode : U64 → U64
def arch.enter (cpu : U64) : Result U64 := ok (arch.mode cpu)
def arch.drain : Result Unit := ok ()
def arch.clear_x18 : Result Unit := ok ()
def arch.leave (_ : U64) : Result Unit := ok ()

/-! ## Carries of 0 or 1: the intrinsics of x86-64.  other.rs, which the rest use, is proved to agree. -/

def arch.adc (x y c : U64) : Result (U64 × U64) :=
  if c.val ≤ 1 then ok (⟨.ofNat 64 (x.val + y.val + c.val)⟩, ⟨.ofNat 64 ((x.val + y.val + c.val) / 2 ^ 64)⟩) else fail .undef
def arch.sbb (x y c : U64) : Result (U64 × U64) :=
  if c.val ≤ 1 then ok (⟨.ofNat 64 (x.val + 2 ^ 64 - y.val - c.val)⟩, ⟨.ofNat 64 (if x.val < y.val + c.val then 1 else 0)⟩) else fail .undef

/-! ## Unknown: the assembly, the bits for which a build has it, what the processor reports, and an address -/

opaque arch.assembly.machine : field.Kind → Slice U64 → machine.Memory → Slice U64 → Slice U8 × Slice U8 → Slice U8 → Result (Bool × machine.Memory × Slice U8)
opaque arch.offered : U32
def arch.assembly.ASSEMBLY : Result U32 := ok arch.offered
opaque arch.reported : U32
def arch.detect : Result U32 := ok arch.reported
opaque system.line : Slice U64 → Fin 8
def system.to_line (words : Slice U64) : Result Usize := ok (.ofNatCore (system.line words).val (by have := (system.line words).isLt; scalar_tac))
opaque arch.code (bits words : Usize) : Std.Array U64 words := Std.Array.repeat words 0#u64
def arch.assembly.text (bits words : Usize) : Result (Slice U64) := ok (arch.code bits words).to_slice
def other.text (_ _ : Usize) : Result (Slice U64) := ok (Slice.new U64)

/-! ## Functions of core on numbers -/

def core.num.U64.pow (x : U64) (n : U32) : Result U64 := UScalar.tryMk _ (x.val ^ n.val)
def lowestBit (bits x : ℕ) : ℕ := ((List.range bits).find? x.testBit).getD bits
def core.num.U32.trailing_zeros (x : U32) : Result U32 := UScalar.tryMk _ (lowestBit 32 x.val)
def core.num.U64.trailing_zeros (x : U64) : Result U32 := UScalar.tryMk _ (lowestBit 64 x.val)
def core.num.I32.unsigned_abs (x : I32) : Result U32 := UScalar.tryMk _ x.val.natAbs
def core.num.U32.ilog2 (x : U32) : Result U32 := if x.val = 0 then fail .panic else UScalar.tryMk _ x.val.log2
def core.num.Usize.next_multiple_of (x y : Usize) : Result Usize := if y.val = 0 then fail .panic else UScalar.tryMk _ ((x.val + y.val - 1) / y.val * y.val)
def core.result.Result.is_err {T E : Type} : core.result.Result T E → Result Bool
  | .Ok _ => ok false
  | .Err _ => ok true
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} : Option T → Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual (T : Type) (_ : Option core.convert.Infallible) : Result (Option T) := ok none
