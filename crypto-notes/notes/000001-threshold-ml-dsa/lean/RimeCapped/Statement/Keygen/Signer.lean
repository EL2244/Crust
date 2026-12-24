import RimeCapped.Statement.Game
import RimeCapped.Statement.Keygen.Dealer
/-! # The setting of a row, the signing form and the wins

All T parties sign, so n = t = T. Party i deals and holds the one piece whose set holds all other parties. The samplers of a piece and of a key check read
strings of F. A signing process runs the steps of Statement/Game on the record that its party keeps under the group's identifier. This record holds the
sessions, the true books, the approved messages and the flagged inputs. The hash with labels of Statement/Game is the hash of this form, and a token is a use
of F under the party's own key. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common
variable {ρ : Row}

/-- The samplers as functions of strings of F: the vector 2^10 x from 320 blocks, and one sample of a key check from three blocks. -/
structure Samplers (ρ : Row) where (piece : Strings → Option Pair) (pair : (Fin 3 → Block) → Option (Places ρ.m × Challenge))
variable (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ)
/-- Parties share pair keys, the key part of a piece is its integer part, and sample s of a check reads the blocks 3 s to 3 s + 2. -/
abbrev setting : Setting where
  n := ρ.T
  t := ρ.T
  pairs := true
  draw := S.piece
  part := whole
  Samples := ρ.Samples
  samples x s := S.pair (x (.ofNat _ s))
  check := ρ.check
  W := W
/-- The set of all parties but i. -/
def rest (i : Fin ρ.T) : PieceSet (setting S W) := ⟨univ.erase i, by simp⟩
/-- How the code of a session reaches H, the hash with labels and F. -/
def reach : (c : Bytes ⊕ Cell ρ ⊕ Dig) → Prog (Ask (setting S W) (Cell ρ)) (Ask.Reply (Cell.Ans D))
    (Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig) c)
  | .inl y => call (Ask.f y) | .inr (.inl c) => call (Ask.h c) | .inr (.inr label) => call (Ask.own (.token label))
/-- A request is a move of Statement/Game, answered on the record with the key and the identifier of the process's group. The moves that are no steps
of a session give nothing new: hash and ask call public oracles, and deal and name do nothing once key and identifier are set. -/
abbrev signer : Signer (setting S W) where
  P := Cell ρ
  A := Cell.Ans D
  law := Cell.law D
  Req := Move ρ
  Rep := Move.Reply D
  Record := RimeCapped.State ρ
  empty := ⟨none, none, [], .empty, [], []⟩
  step g a m s := (RimeCapped.answer D a.i (g.rho, g.A) (a.E (rest S W a.i)) m { s with key := g.key, gid := g.gid }).via (reach S W D)

/-- The two wins at the party i. In an approval win it passed Reveal on no session for the forged message under the group's identifier. In a released win
the forged challenge input is that of no attempt whose flag it sent set. -/
def winAt (w : RimeCapped.Win) (i : Fin ρ.T) : Win (signer S W D) := fun l msg input =>
  if w = .approval then msg ∉ (l i).approved else input ∉ (l i).flagged
/-- Rime's weak win: no honest party approved the message. -/
def weakWin : Win (signer S W D) := fun l msg input => ∀ i ∉ W.C, winAt S W D .approval i l msg input
/-- Some honest party did not approve the message, or did not flag the input. -/
def winAtSome (w : RimeCapped.Win) : Win (signer S W D) := fun l msg input => ∃ i ∉ W.C, winAt S W D w i l msg input
end RimeCapped.Keygen
