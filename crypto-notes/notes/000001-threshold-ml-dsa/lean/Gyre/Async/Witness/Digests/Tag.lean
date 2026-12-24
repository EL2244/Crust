import Gyre.Async.Witness.Digests.Ok
/-! # A tag for DEAL statements in the game with digests

This module defines a tag on the statements of a DEAL. The tag meets `Blind`. It is one to one on DEALs that carry
digests in their roots.

The statements of a DEAL form a countable type, so a natural number can name their form with digests. The module picks
this number by choice and gives no program for it. It therefore does not show that such a tag is efficient. -/
open Gyre.Async.Game
noncomputable section
namespace Gyre.Async.Digests.Wit
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Classical
deriving instance Countable for Committee, Kind, Head, Slot, Body, Sid, Leaf, Shape, Header, Say, Stmt
/-- An injective map that assigns a natural number to each list of statements. It is chosen by choice from the
countability of the type and is not given by a program. -/
def number : Stmts ℕ (V K48) → ℕ := (exists_injective_nat _).choose
/-- The tag of the statements `D` is the `number` of their form with digests. This form comes from applying `digest` under
the setup `encryptSetup fun _ => 0` to each statement of `D` through `onSts`. -/
def formTag (D : Stmts ℕ (V K48)) : ℕ := number (onSts (digest (encryptSetup fun _ => 0)) D)
theorem digest_twice (p : Game.Setup K48) (lf : Leaf ℕ (V K48)) : digest p (digest p lf) = digest p lf := by
  unfold digest
  split_ifs <;> rfl
theorem onSts_twice {P A : Type} {g : Leaf P A → Leaf P A} (h : ∀ lf, g (g lf) = g lf) (D : Stmts P A) :
    onSts g (onSts g D) = onSts g D := by
  have e (y : Say P A) : onSay g (onSay g y) = onSay g y := by simp [onSay, onHd, Function.comp_def, h]
  simp [onSts, onStmt, Function.comp_def, e]
theorem formTag_fits : (encryptSetup formTag).Ok ∧ Blind (encryptSetup formTag) ∧ ∀ D D',
    onSts (digest (encryptSetup formTag)) D = D → onSts (digest (encryptSetup formTag)) D' = D' →
      (encryptSetup formTag).tag D = (encryptSetup formTag).tag D' → D = D' :=
  ⟨encryptSetup_ok _, fun D => congrArg number (onSts_twice (digest_twice _) D).symm,
    fun _ _ h h' e => h.symm.trans (((exists_injective_nat _).choose_spec e).trans h')⟩
end Gyre.Async.Digests.Wit
