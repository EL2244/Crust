import LateApproval.Statement.Three
import LateApproval.Statement.Two
import MoulinTables.Statement.Wire.Translator
import MoulinTables.Statement.Wire.Honest
import MoulinTables.Statement.Two.Wire.Translator
import MoulinTables.Statement.Two.Wire.Honest

/-! # Frazil after a late approval: on messages

The messages, the translators and all limits are those of `MoulinTables/Statement/Wire` and `Two/Wire`: key generation, batches, pair keys, seeds, digests
and chain values are ideal, `T ≥ 2f + 1`, and `C⁺` has `f` members. No message changes. The gate holds a request back, so that no part of the message is sent.
The notions read who has sent on which view, and the approvals. A response shows when the adversary adds messages up, which the preparers do not see, so
`released` has no claim here.

**Figures.** At `h = m = 2^128` the added terms are under `2^-200` in three rounds and `2^-199` in two, and the floor is under `2^-199` on rows 2 and 2f (`Floors`). At `ε = 2^-256` and
`h' + m = 2^128` the first term is `2^-127`, so the losses at `2^-128` and `2^-192` are no claim at that cap. For `s ≤ m` signing moves the forger calls the hash at most `h + 1088 s` times
in three rounds and `h + 1632 s` times in two (`Fine`). -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical

namespace Three.Wire
open MoulinTables MoulinTables.Wire
variable {p : Profile} {R : Rings p}
/-- The door of the ideal steps, read through the moves on messages. A refused move sends no message. -/
def door : Door p (Move.Reply (R := R)) where
  joins | .call x _, r => Three.door.joins x r.1 | _, _ => none
  opens | .call x _ => (Three.door.opens x).map fun y => (y.1, y.2.1, y.2.2, none) | _ => none
abbrev Late (R : Rings p) := Announcer p (Move.Reply (R := R))
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The game on messages. -/
def game (ν : Notion) (A : Late R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, σ), G), W, _) ← aside Table.law (Clerk.played C C' Q key (door.gated A))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ ¬ Excused C W.book G msg ν)
/-- **A message under a view that releases nothing holds no body and no term for a key:** only the terms of Mask can differ from zero. -/
def Quiet : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (σ : Setting R) (o : Values R) (y : Pair) (j : p.Party) (v : View p), ¬ Opening v →
  Leaves (fun m : Terms R × (Fin 16 → Vec 5 Fq) => m.1.1 = 0 ∧ m.1.2.2 = 0 ∧ m.2 = 0) (send C C' σ o y j (.step v))
/-- **The gate holds on messages,** at each end of each run. -/
def Holds : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (α : Type) (A : Late R α),
  Leaves (fun r => Kept C r.2.1.book r.1.2) (Clerk.played C C' Q key (door.gated A))
/-- **The game holds the base one.** -/
def Contains : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Player R (Bytes × Sig)), p.Ok → #C ≤ p.f → ν ≠ .released →
  Pr (MoulinTables.Wire.game C C' Q A) ≤ Pr (game C C' Q ν (door.prompt A))
/-- **The theorem on messages,** in three rounds. -/
def Unforgeable : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Late R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → ν ≠ .released → Player.Calls (door.shut A) h h' m →
  Within (Pr (game C C' Q ν A)) (2 * (h' + m) * ε) .three Q (h + 544 * m) (33 * m)
    (World.rom.nma65 true (forger C C' Q (33 * m) (translate C C' Q (door.shut A))))
end Three.Wire

namespace Two.Wire
open MoulinTables.Two MoulinTables.Two.Wire
variable {p : Profile} {R : Rings p}
def door : Door p.toProfile (Move.Reply (R := R)) where
  joins | .call x _, r => Two.door.joins x r.1 | _, _ => none
  opens | .call x _ => (Two.door.opens x).map fun y => (y.1, y.2.1, y.2.2, none) | _ => none
abbrev Late (R : Rings p) := Announcer p.toProfile (Move.Reply (R := R))
variable (C C' : Finset p.Party) (Q : ℕ)
/-- The game on messages. Bodies and terms for keys `ξ` are sent under views with a request for Answer alone. -/
def game (ν : Notion) (A : Late R (Bytes × Sig)) : P Prop := do
  let key ← sample (ideal Stock.key)
  let (((msg, σ), G), W, _) ← aside Table.law (Clerk.played C C' Q key (door.gated A))
  pure ((← accepts call 55 key.pub.pk msg σ) ∧ W.book.key ≠ none ∧ ¬ Excused C W.book G msg ν)
/-- **The gate holds on messages,** at each end of each run. -/
def Holds : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (key : Key) (α : Type) (A : Late R α),
  Leaves (fun r => Kept C r.2.1.book r.1.2) (Clerk.played C C' Q key (door.gated A))
/-- **The game holds the base one.** -/
def Contains : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Player R (Bytes × Sig)), p.Ok → #C ≤ p.f → ν ≠ .released →
  Pr (MoulinTables.Two.Wire.game C C' Q A) ≤ Pr (game C C' Q ν (door.prompt A))
/-- **The theorem on messages,** in two rounds. -/
def Unforgeable : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (A : Late R (Bytes × Sig)) (h h' m : ℕ) (ε : ℝ),
  p.Ok → R.Ok ε → C ⊆ C' → #C' = p.f → Q ≤ 2 ^ 65 → ν ≠ .released → Player.Calls (door.shut A) h h' m →
  Within (Pr (game C C' Q ν A)) (2 * (h' + m) * ε) p.row Q (h + 1088 * m) (49 * m)
    (World.rom.nma65 true (forger C C' Q (49 * m) (translate C C' Q (door.shut A))))
end Two.Wire

end LateApproval
