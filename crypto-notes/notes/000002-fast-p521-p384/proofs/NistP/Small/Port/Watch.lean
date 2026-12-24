import NistP.Small.Rust.Watch
import NistP.Small.Port.Main384
import NistP.Small.Port.Main521
/-! # The portable build of the crate under the watcher, which stands for words::run (part of the statements) -/
namespace NistP.Small.Port
open NistP.Edge NistP.Small.Llvm NistP.Small.Text

/-- words::run hands its slices to symbol, as the functions of machines! do, and a carry is taken without a comparison. -/
def through (symbol : String) (P : Program) : Program :=
  let cut (a o n : Code) := Code.ite n (.narrow (at' a o) n) (k 0)
  let given (i : ℕ) := Code.load 8 (at' (.get 10) (b64 .add (.get 11) (k i)))
  let run : Func := ⟨15, 16, .seq (.set 15 (calls symbol [cut (.get 2) (.get 3) (b64 .mul (.get 4) (k 8)),
    .seq (must (b64 .eq (b64 .and (Llvm.join [.get 5, .get 6]) (k 63)) (k 0))) (cut (.get 5) (.get 6) (k (8 * memoryWords))), cut (.get 7) (.get 8) (b64 .mul (.get 9) (k 8)),
    cut (given 0) (k 0) (given 8), cut (given 16) (k 0) (given 24), cut (.get 12) (.get 13) (.get 14)])) (.ret (b64 .eq (.get 15) (k 0)))⟩
  { P with funcs := P.funcs.map fun g => if g.1.startsWith "@\"fastp::words::run::" then (g.1, run)
    else if [Rust.q "arch::adc", Rust.q "arch::sbb"].contains g.1 then (g.1, { g.2 with body := carrying g.2.body }) else g }

def cpus : String → List ℕ | "x86" => [0, 4096] | "a64" => [0, 8, 24] | _ => [0]
/-- All functions run on the one memory. -/
def build384 (b : String) : Rust.Build := ⟨"portable", fun driver text => through "fastp_run_portable" (program text "" "384" 6 (R384.nest b) 0 (C384.heads ++ C.system) driver []),
  lowered b, fun _ => C384.portable384, R384.image b, 5, cpus b⟩
def build521 (b : String) : Rust.Build := ⟨"portable", fun driver text => through "fastp_run_portable" (program text "" "521" 9 (R521.nest b) 0 (C521.heads ++ C.system) driver []),
  lowered b, fun _ => C521.portable521, R521.image b, 5, cpus b⟩

end NistP.Small.Port
