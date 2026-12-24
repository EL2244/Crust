import LateApproval.Proof.Contains.Prompt
import LateApproval.Proof.Gate.TwoWire

/-! # Two rounds: the games with a gate hold the games where List approves -/
noncomputable section
namespace LateApproval.Two
open Common Common.KeyOnly Finset Function Classical
open MoulinTables.Two MoulinTables.Two.Book
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ} {B B' : Book p} {G : Gate p.toProfile} {x : Call p} {r : x.Reply}

/-- The party has sent List on the list. -/
def Listed (B : Book p) (j : p.Party) (l : Listing p) : Prop := ({ list := l } : View p) ∈ B.called j
theorem listed_listing (j l k t) : Listed (B.listing j l) k t ↔ some (j, l) = some (k, t) ∨ Listed B k t := by
  rw [Listed, listing_called, or_comm]
  refine or_congr_left ⟨fun ⟨a, b⟩ => ?_, fun a => by cases a; exact ⟨rfl, rfl⟩⟩
  obtain rfl : t = l := congrArg View.list b
  rw [a]
theorem listed_stepped (j n o toss more k t) : Listed (stepped B j n o toss more) k t ↔ none = some (k, t) ∨ Listed B k t := by
  rw [Listed, send_called, or_comm]
  refine or_congr_left ⟨fun a => ?_, nofun⟩
  simpa [next] using congrArg View.steps a.2
theorem Moved.grows (m : Moved C B x r B') : Grows (p := p.toProfile) C (door.joins x r) (Listed B) (Listed B') B.signed B'.signed := by
  refine ⟨fun k t => ?_, fun _ => m.signed, fun j l e a => ?_⟩
  · cases m with
    | still no s => simp [joins_none no, Listed, s.called]
    | listed | complete => exact listed_listing ..
    | sent => exact listed_stepped ..
    | @ready _ n => exact listed_stepped _ n ..
    | asked => exact (or_iff_right nofun).symm
  · cases m with
    | still no s => rw [joins_none no] at e; cases e
    | listed _ no => cases e; exact (no a).elim
    | complete => cases e; exact List.mem_cons_self
    | _ => cases e
/-- The invariant under approvals at the last moment. -/
abbrev Filled (C : Finset p.Party) (G : Gate p.toProfile) (B : Book p) : Prop := Full (p := p.toProfile) C G (Listed B) B.signed
/-- One call keeps it, whoever may reclaim. -/
theorem Filled.step (h : Filled C G B) (F : Finset p.Party) (x : Call p) :
    Leaves (fun r => Filled C (G.join (door.joins x r.1)) r.2) (Book.step C F Q x B) :=
  Ends.mono (step_moved C F Q B x) fun _ m => h.grow m.grows
theorem filled {α : Type} (A : Adversary p α) : Leaves (fun r => Filled C r.1.2 r.2) (around C C' Q (door.gated (door.prompt A))) := by
  unfold around
  refine door.prompt_keeps (I := Filled C) ?_ (fun _ _ _ _ _ i e => i.give e) ?_ A (.first nofun)
  exacts [fun _ _ _ i => Ends.fmap _ fun _ => i, fun x _ _ i => i.step C' x]
/-- A message that is excused in a notion other than `released` is signed. -/
theorem Filled.signed (h : Filled C G B) (k : Kept C B G) (ok : p.Ok) (hf : #C ≤ p.f) {ν : Notion} (hν : ν ≠ .released) {msg}
    (e : Excused C B G msg ν) : msg ∈ B.signed := by
  refine Full.signed h ok.overlap hf ?_
  cases ν; exacts [absurd rfl hν, k.2 _ e, e]

theorem le_game {ν : Notion} {A : Late p (Bytes × Sig)}
    (h : Leaves (fun r => Excused C r.2 r.1.2 r.1.1.1 ν → r.1.1.1 ∈ r.2.signed) (around C C' Q (door.gated A))) :
    Pr (MoulinTables.Two.game C C' Q (door.shut A)) ≤ Pr (game C C' Q ν A) := by
  have e : around C C' Q (door.shut A) = (fun r => (r.1.1, r.2)) <$> around C C' Q (door.gated A) := serve_map ..
  rw [game, MoulinTables.Two.game, e]
  exact Along.pr <| .same _ fun key => ((Along.image h _).symm.serve (keeper key) {}).bind fun ⟨_, _⟩ ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ⟨⟨e, e'⟩, _⟩ => by
    cases e'; exact .last _ e
/-- **The game holds the base one.** -/
theorem contains : Contains := fun p C C' Q ν A ok hC hf => by
  have f := (card_le_card hC).trans hf
  conv_lhs => rw [← transparent _ _ _ _ door A]
  refine le_game (Ends.mono (Ends.and (filled A) (orders p C C' Q _ _ ok hC hf)) fun r ⟨h, k, late⟩ e => ?_)
  by_cases hν : ν = .released
  · subst hν; exact h.signed k ok f (ν := .signedLate) nofun (late _ e)
  · exact h.signed k ok f hν e

namespace Wire
open MoulinTables.Two.Wire
variable {R : Rings p}
theorem move_filled (key : Key) (x : Move R) (s : Desk R × Vault p) (h : Filled C G s.1.book) :
    Leaves (fun r => Filled C (G.join (door.joins x r.1)) r.2.1.book) (move C C' Q key x s) := by
  obtain ⟨W, V⟩ := s
  cases x <;> simp only [move]
  case hash z => exact fun _ => h
  case commit j a =>
    split_ifs; swap; · exact h
    refine Ends.after (Ends.served (h.step C' (.commit a _)) _ _) fun r e => ?_
    split_ifs; swap; · exact h
    exact Ends.seq _ fun _ => Ends.seq _ fun _ => e
  case «show» j n i k =>
    cases W.sentAt j n i with | none => exact h | some a => ?_
    refine Ends.seq _ fun _ => ?_
    split_ifs; swap; · exact h
    exact (Ends.map _ _).2 (Ends.served (h.step univ (.reclaim j n i)) _ _)
  case call x named =>
    split_ifs; swap
    · show Filled C (G.join (Two.door.joins x x.refuse)) _
      rw [joins_none (refuse_unanswered x)]; exact h
    refine Ends.after (Ends.served (h.step C' x) _ _) fun r e => ?_
    rw [← note_book W named r.1.2 x r.1.1] at e
    split
    · exact Ends.seq _ fun _ => Ends.fmap _ fun _ => e
    · exact e
theorem filled {α : Type} (key : Key) (A : Player R α) :
    Leaves (fun r => Filled C r.1.2 r.2.1.book) (Clerk.played C C' Q key (door.gated (door.prompt A))) := by
  unfold Clerk.played
  refine door.prompt_keeps (I := fun G (s : Desk R × Vault p) => Filled C G s.1.book) ?_ (fun _ _ _ _ _ i e => i.give e) ?_ A (.first nofun)
  exacts [fun _ _ _ i => Ends.fmap _ fun _ => i, fun x _ s i => move_filled key x s i]
theorem le_game {ν : Notion} {A : Late R (Bytes × Sig)}
    (h : ∀ key, Leaves (fun r => Excused C r.2.1.book r.1.2 r.1.1.1 ν → r.1.1.1 ∈ r.2.1.book.signed) (Clerk.played C C' Q key (door.gated A))) :
    Pr (MoulinTables.Two.Wire.game C C' Q (door.shut A)) ≤ Pr (game C C' Q ν A) := by
  have e (key) : Clerk.played C C' Q key (door.shut A) = (fun r => (r.1.1, r.2)) <$> Clerk.played C C' Q key (door.gated A) := serve_map ..
  refine Along.pr <| .same _ fun key => ?_
  change Along _ (aside _ (Clerk.played C C' Q key (door.shut A)) >>= _) _
  rw [e]
  exact ((Along.image (h key) _).symm.aside _).bind fun _ ⟨⟨⟨_, _⟩, _⟩, _, _⟩ ⟨e, e'⟩ => by
    cases e'; exact .last _ e
/-- **The game on messages holds the base one.** -/
theorem contains : Contains := fun p R C C' Q ν A ok hf hν => by
  conv_lhs => rw [← transparent _ _ _ _ door A]
  exact le_game fun key => Ends.mono (Ends.and (filled key A) (holds p R C C' Q key _ _)) fun _ h => h.1.signed h.2 ok hf hν
end Wire

end LateApproval.Two
