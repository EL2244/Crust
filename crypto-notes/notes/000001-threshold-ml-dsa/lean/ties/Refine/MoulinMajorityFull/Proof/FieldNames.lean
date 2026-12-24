import Rust.MoulinMajorityFull.Types.Field
import Rust.Std.SpecFuns
/-! # The four extension fields of the code, by name

These are the types of field.rs with the same names. The coins of the check lie in Kp and Kq, of degree 8 mod P and 16
mod q. Lp and Lq, of degree 16 mod P and 32 mod q, hold the coin and the blind of a resharing. -/
namespace moulin_majority_full
open Aeneas Aeneas.Std
/-- Arrays of 8 values mod P, read in F_P[Z]/(Z^8 - 7). -/
abbrev field.Kp := field.Ext field.Fp 8#usize 7#usize
abbrev field.Kq := field.Ext field.Fq 16#usize 5#usize
abbrev field.Lp := field.Ext field.Fp 16#usize 7#usize
abbrev field.Lq := field.Ext field.Fq 32#usize 5#usize
end moulin_majority_full
