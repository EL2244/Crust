import Aeneas
/-! # The crate num-bigint, read as the integers

These are the calls of src/ext.rs in the crate gauss. A division by zero and a value that does not fit a word panic. -/
open Aeneas Aeneas.Std Result
namespace gauss
abbrev ext.Big := ℤ
def ext.big (x : U64) : Result ext.Big := ok (x.val : ℤ)
def ext.copy (a : ℤ) : Result ext.Big := ok a
def ext.add (a b : ℤ) : Result ext.Big := ok (a + b : ℤ)
def ext.sub (a b : ℤ) : Result ext.Big := ok (a - b : ℤ)
def ext.mul (a b : ℤ) : Result ext.Big := ok (a * b : ℤ)
def ext.shl (a : ℤ) (e : Usize) : Result ext.Big := ok (a * 2 ^ e.val : ℤ)
def ext.shr (a : ℤ) (e : Usize) : Result ext.Big := ok (a / 2 ^ e.val : ℤ)
def ext.quotient (a b : ℤ) : Result ext.Big := if b = 0 then fail .panic else ok (a.tdiv b)
def ext.remainder (a b : ℤ) : Result ext.Big := if b = 0 then fail .panic else ok (a.tmod b)
def ext.sign (a : ℤ) : Result I8 := ok (if a < 0 then (-1)#i8 else if a = 0 then 0#i8 else 1#i8)
def ext.word (a : ℤ) : Result U128 := if 0 ≤ a ∧ a < 2 ^ 128 then ok ⟨BitVec.ofNat 128 a.toNat⟩ else fail .panic
/-- No other call leaves the translated code, so the class that the crate's users extend is empty. -/
class Ext where
end gauss
