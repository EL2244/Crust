import LargeTables.Proof.Wire.Ends.Relay.Known
import LargeTables.Proof.Wire.Ends.Laws

/-! # The relation between the two sides -/
noncomputable section
namespace LargeTables.Wire.Ends.Relay
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Shares)
variable {p : Profile} {R : Rings p} (g : Bytes → Out) (C C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)

/-- The vault of the ideal game. -/
def vaultOf (s : State R) : Vault p := { s.vault with shifts := s.desk.shifts }
/-- What ties the notes M and the records ρ of the ideal book to the state and the board, beside the invariant. -/
structure Tied (s : State R) (B : Rec R) (N : Mem R) (M : Notes R) (ρ : Name → Option (Record p)) : Prop where
  alike : Alike B N M
  passed : M.passed = B.passed
  desk : ∃ ρ' T, M.desk = { s.desk with book := swap s.desk.book ρ', shifts := T }
  (shared : M.shared = s.shared) (named : M.named = s.named)
  sums : ∀ a ∈ s.desk.book.committed, M.sums a = (s.commitJob (s.noise a) a).sums C a
  recs : Recs C B M.toss ρ
/-- The relation without the invariant, and with it. -/
def Near (a : Left R) (b : Right R) : Prop := Same a.2.2.2 b.2.1 ∧ b.2.2.2 = vaultOf a.1 ∧ ∃ ρ, b.2.2.1 = swap a.1.desk.book ρ ∧ Tied C a.1 a.2.1.1 a.2.1.2 b.1 ρ
def Rel (a : Left R) (b : Right R) : Prop := Near C a b ∧ Inv g C C' key a.1 a.2.1.1
/-- A turn on both sides. -/
abbrev Turns (x : Turn R) (s : State R) (B : Rec R) (N : Mem R) (M : Notes R) (ρ : Name → Option (Record p)) (S : Side R) (T : Cells R) (T' : Tbl R) : Prop :=
  Coupled (fun a b => a.1.1 = b.1.1 ∧ Near C (a.1.2, a.2) (b.1.2, b.2)) 1 0
    (lawWith (below C C') (outerTurn g C C' Q ν key x s) ((B, N), S, T)) (lawWith (above g C Q ν key) (M.turn C Q C' x) (T', swap s.desk.book ρ, vaultOf s))

end LargeTables.Wire.Ends.Relay
