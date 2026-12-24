import Graupel.Statement.Reductions.Commitments
import Graupel.Statement.Reductions.Sums
/-! # Graupel's reductions: lists, pads and the contexts of commitments

The file gives the types of the messages in the game on single attempts. Most of them repeat those of Setup and
Protocol under shorter names. A batch has at most 56 attempts, and the code writes `l` for the value v. -/
noncomputable section
namespace Graupel.Proof.Up
open Classical Finset Function Common
open Graupel.Proof.Sign (Engine Top Caps Fine)
variable {E : Engine}

/-- A list with an entry for some parties. -/
abbrev Listed (β : Type) := Party → Option β
/-- The coordinator's reply to step B4: for each attempt, the sum of the bodies and the list of commitments. -/
abbrev Totals := Fin 56 → Rounded × Listed Dig
/-- The openers that the coordinator returns after step W1, by attempt and party. -/
abbrev Seeds := Fin 56 → Listed Seed
/-- The values v' that the coordinator reports after step W2, by attempt. -/
abbrev Ls := Fin 56 → Option (Fin P4)
/-- The four values that a party masks with pads: w, v, the lock and z. -/
inductive Field | w | l | lock | z
/-- Where a pad is used: the masked value, the digest of the view, the attempt and a hash of ciphertexts (0 for w, LockHash for the lock). -/
abbrev PadName := Field × Dig × Fin 56 × Dig
/-- One entry for each of the four masked values, in the order w, v, lock, z. -/
abbrev Pads := Vec 6 Fq × Told × (LockPlace → Lock.Symbol) × Fine
instance : Fintype Pads := inferInstance
/-- The context of a commitment: the digest of a task and a party, for a piece of the coin, or the identifier of a batch,
an attempt and a party, for w. -/
inductive Stem | coin (task : Dig) (j : Party) | w (sid : Dig) (i : Fin 56) (j : Party)
/-- The position of an attempt in its block. -/
def position (i : Fin 56) : Fin 7 := .ofNat 7 i
/-- The eight kinds of commitments: to the coin, or to w at one of the seven positions. -/
def Stem.kind : Stem → Option (Fin 7) | coin .. => none | w _ i _ => some (position i)
/-- The setting for Graupel's commitments. A stream is a pair, whose first part is a piece of the coin and whose second
part hides a rounded share of w. Each kind has as many handles as the cap on blocks. -/
abbrev seals (C : Caps) (E : Engine) : Commit.Setup :=
  { Stem := Stem, Kind := Option (Fin 7), O := Sign.Top, Stream := Dig × Rounded, VO := Top.Ans E, νO := Top.dist E,
    kind := Stem.kind, runs := C.blocks }

/-- The commitment hash c~ and the challenge c. -/
abbrev Pick := Seed × Challenge

end Graupel.Proof.Up
