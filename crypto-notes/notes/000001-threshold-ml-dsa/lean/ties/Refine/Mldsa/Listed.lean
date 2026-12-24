import Refine.Mldsa.Proof.Listed
/-! # The test on listed keys: top theorems -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Fips204

theorem listedTest (set : mldsa.params.Set) (pk : Slice U8) :
    mldsa.listed.filled set pk ⦃ b => b = decide (Filled (par set) (Rust.bytes pk.val)) ⦄ := filled_spec set pk
theorem blankRefused (set : mldsa.params.Set) (b : Fin 256) :
    Filled (par set) (.replicate (par set).pkLen b) ↔ b ≠ 0 ∧ b ≠ 255 := filled_fill set b

end Refine.Mldsa
