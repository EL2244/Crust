import NistP.Small.Init.CFaults
import NistP.Small.Rust.Mulx384Laws
/-! # Controls: faults in Curve::new, the tests of lengths and the drivers -/
namespace NistP.Small.Init
open NistP.Small.Text NistP.Small.Rust.Mulx384 Text.Mulx384
set_option maxRecDepth 20000

/-- The changed text if it is read, else the text itself -/
def read (a b : String) : String := let t := edit Rust.x86 a b; if Clang.stillRead Rust.x86 t then t else Rust.x86
def rust (a b : String) : Bool := makes (Rust.Mulx384.maker 2 Rust.curveRoom (read a b)) 2
def driven (a b : String) : Bool := let P := crate fun o => edit (Init.maker (dump 2) 2 pad (Rust.Mulx384.head 2).2.length Rust.curveRoom o) a b ++ Prep.shim (both (dump 2)) "fastp_run_mulx384" 0 [109, 119, 129] 0
  (P.funcs.lookup (entry (dump 2) 0).name).isNone || makes P 2
def other (j : ℕ) : Bool := let l := (Rust.Mulx384.head 2).1 ++ (Rust.Mulx384.head 2).2
  Mulx384.check 2 (Rust.Mulx384.maker 2) [] (l.set j (l.getD j 0 ^^^ 1)) (Rust.ownWords + Rust.used (dump 2))
def newSum := entry (dump 2) (Rust.ownWords + (Rust.Mulx384.head 2).2.length)

#control taken : other 100000 = true

/-- another generator, another order, another word of the curve or of a program, a word behind the programs, a changed entry or status are refused. -/
#control made_refused : [rust "\\0E\\EA\\90|" "\\0F\\EA\\90|", rust "\\B7\\0Avr" "\\B5\\0Avr", rust "s)\\C5\\CC" "q)\\C5\\CC",
    other 3, other 300, other 400, Mulx384.check 2 (Rust.Mulx384.maker 2) [] ((Rust.Mulx384.head 2).1 ++ (Rust.Mulx384.head 2).2) ((Rust.ownWords + 1) + Rust.used (dump 2)),
    driven "return status;" "out[2000] = 0; return status;", driven "return status;" "out[15000] = out[15001]; return status;", driven "return status;" "return 1;"].any id = false

/-- enough words, a test of the length that is turned, a write before the test, and a changed result are refused as failures. -/
#control fails_refused : [failsOk (Rust.Mulx384.maker 2) newSum [], failsOk (Rust.Mulx384.maker 2 (Rust.curveRoom - 1) (read "icmp uge i64 %words.1, %enough" "icmp ule i64 %words.1, %enough")) newSum [],
    failsOk (Rust.Mulx384.short 2 6 (read "icmp uge i64 %words.1, %enough" "icmp ule i64 %words.1, %enough")) (Prep.entry (dump 2) 0) [],
    failsOk (Rust.Mulx384.short 2 4 (read "icmp uge i64 %_3.1.i, %enough" "icmp ule i64 %_3.1.i, %enough")) (Text.entry (dump 2) 4 32) [],
    failsOk (Rust.Mulx384.short 2 5) (Text.entry (dump 2) 5 32) [(0, .c 1)], failsOk (Rust.Mulx384.maker 2 (Rust.curveRoom - 1)) newSum [(0, .n 0)]].any id = false

end NistP.Small.Init
