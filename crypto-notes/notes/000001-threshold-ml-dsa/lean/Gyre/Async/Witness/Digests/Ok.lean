import Gyre.Async.Proof.Keys.FieldWit
import Gyre.Async.Statement.Game.Digests
/-! # A setup of the game with digests that meets `Ok` and `Blind`

This module defines `encryptSetup`, a concrete setup of the game with digests. It has the following parts:

- four parties, 0 to 3, on one committee, with party 3 corrupt;
- the field of q^48 elements, with the fields of degrees 12 and 16 inside it;
- a bound eps, in units of q^-16, that admits a committee of four positions;
- N_C = 0;
- any tag.

`Blind` holds for a constant tag. Witness/Digests/Tag gives a tag that meets it and is one to one on DEALs with digests. -/
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests.Wit
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
/-- A power basis of `K48` over `Fq`. -/
def base48 : PowerBasis Fq K48 := Field.powerBasisOfFiniteOfSeparable Fq K48
/-- The setup of the game with digests over `K48` with the tag `t`. It puts the parties 0 to 3 on one committee and makes
party 3 corrupt. It uses the bases `basesOf48` of the subfields. -/
def encryptSetup (t : Stmts ℕ (V K48) → ℕ) : Game.Setup K48 :=
  ⟨⟨base48, ⟨[0, 1, 2, 3], 1, 3⟩, fun p => decide (p = 3), 1, 1, 1, fun _ => [], fun _ _ _ => [4]⟩, 1, 0, 1344 * q ^ 4, t,
    basesOf48⟩
theorem encryptSetup_ok (t) : (encryptSetup t).Ok :=
  ⟨le_rfl, show 1 ≤ 32 by norm_num, le_rfl, show 1 ≤ 4 by norm_num, basesOf48_dim.1, basesOf48_dim.2⟩
theorem blind_const (k : ℕ) : Blind (encryptSetup fun _ => k) := fun _ => rfl
end Gyre.Async.Digests.Wit
