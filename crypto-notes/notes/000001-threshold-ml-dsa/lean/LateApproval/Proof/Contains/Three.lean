import LateApproval.Proof.Contains.Prompt
import LateApproval.Proof.Gate.Wire

/-! # Three rounds: the games with a gate hold the games where List approves -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Book
variable {p : Profile} {C C' : Finset p.Party} {Q : ℕ} {B B' : Book p} {G : Gate p}

/-- Signed messages stay, and the List that completes a list signs its message. -/
def Signs (C : Finset p.Party) (B : Book p) (x : Call p) (r : x.Reply × Book p) : Prop := (∀ m ∈ B.signed, m ∈ r.2.signed) ∧
  ∀ j l, door.joins x r.1 = some (j, l) → r.2.Agreed C l.base → l.msg ∈ r.2.signed
theorem Signs.still {x : Call p} {r : x.Reply} (no : door.joins x r = none) (e : B'.signed = B.signed) : Signs C B x (r, B') :=
  ⟨fun _ a => e ▸ a, fun _ _ a => by rw [no] at a; cases a⟩
theorem act_signs (F : Finset p.Party) (k : Public) (x : Call p) (B : Book p) : Leaves (Signs C B x) (B.act C F Q k x) := by
  cases x with
  | list j l =>
    simp only [Book.act]
    split_ifs with e a
    · exact Ends.fmap _ fun κ => ⟨fun _ e => List.mem_cons_of_mem _ e, fun _ _ e _ => by cases e; exact List.mem_cons_self⟩
    · exact ⟨fun _ e => e, fun _ _ e b => by cases e; exact (a b).elim⟩
    · exact Signs.still rfl rfl
  | step j n toss reply more =>
    simp only [Book.act]
    cases ho : B.lists j n with
    | none => exact Signs.still rfl rfl
    | some o =>
      simp only [Option.elim_some]
      refine leaves_ite (fun e => Ends.seq _ fun picks => leaves_ite (fun _ => Signs.still rfl rfl) fun hn => ?_) fun _ => Signs.still rfl rfl
      generalize Book.records _ n = t
      cases t with
      | none => exact Signs.still rfl rfl
      | some r => exact leaves_ite (fun _ => Ends.seq _ fun D => Signs.still rfl rfl) fun _ => Signs.still rfl rfl
  | ask n =>
    simp only [Book.act]
    cases B.records n with
    | none => exact Signs.still rfl rfl
    | some r =>
      simp only [Option.elim_some]
      repeat' first
        | exact Signs.still rfl rfl
        | refine Ends.fmap _ fun _ => ?_
        | split
  | _ =>
    simp only [Book.act]
    repeat' first
      | exact Signs.still rfl rfl
      | refine Ends.fmap _ fun _ => ?_
      | split
      | change Signs _ _ _ _
theorem step_signs (F : Finset p.Party) (x : Call p) (B : Book p) : Leaves (Signs C B x) (Book.step C F Q x B) := by
  unfold Book.step
  split
  · exact act_signs F _ x B
  · split
    · split_ifs
      · exact Signs.still rfl rfl
      · exact Ends.fmap _ fun _ => .still rfl rfl
    · exact Signs.still (joins_refuse _) rfl

/-- The party has sent List on the list. -/
def Listed (B : Book p) (j : p.Party) (l : Listing p) : Prop := l.base ∈ B.called j
theorem Effect.listed {x r} (e : Effect B x r B') (j l) : Listed B' j l ↔ door.joins x r = some (j, l) ∨ Listed B j l := by
  unfold Listed
  rcases e with ⟨no, hc, -⟩ | ⟨k, t, yes, -, hc, -⟩ | ⟨k, n, toss, reply, more, o, chals, rfl, -, -, -, hc, -⟩
  · simp [no, hc]
  · rw [yes, hc, listed_called]
    refine or_congr_left ⟨fun ⟨a, b⟩ => ?_, fun a => by cases a; exact ⟨rfl, rfl⟩⟩
    obtain rfl : l = t := congrArg View.list b
    rw [a]
  · rw [hc, stepped_called]
    refine or_congr_left ⟨fun a => ?_, nofun⟩
    simpa using congrArg View.steps a.2
/-- The invariant under approvals at the last moment. -/
abbrev Filled (C : Finset p.Party) (G : Gate p) (B : Book p) : Prop := Full C G (Listed B) B.signed
/-- One call keeps it, whoever may reclaim. -/
theorem Filled.step (h : Filled C G B) (F : Finset p.Party) (x : Call p) :
    Leaves (fun r => Filled C (G.join (door.joins x r.1)) r.2) (Book.step C F Q x B) :=
  Ends.mono (Ends.and (step_effect F x B) (step_signs F x B)) fun _ e => h.grow ⟨e.1.listed, e.2.1, e.2.2⟩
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
    Pr (MoulinTables.game C C' Q (door.shut A)) ≤ Pr (game C C' Q ν A) := by
  have e : around C C' Q (door.shut A) = (fun r => (r.1.1, r.2)) <$> around C C' Q (door.gated A) := serve_map ..
  rw [game, MoulinTables.game, e]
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
open MoulinTables.Wire
variable {R : Rings p}
theorem move_filled (key : Key) (x : Move R) (s : Desk R × Vault p) (h : Filled C G s.1.book) :
    Leaves (fun r => Filled C (G.join (door.joins x r.1)) r.2.1.book) (move C C' Q key x s) := by
  obtain ⟨W, V⟩ := s
  cases x with
  | hash z => exact Ends.fmap _ fun _ => h
  | commit j a =>
    refine leaves_ite (fun _ => Ends.after (Ends.served (h.step C' _) _ _) fun r e => leaves_ite (fun _ => ?_) fun _ => h) fun _ => h
    exact Ends.seq _ fun _ => Ends.seq _ fun _ => e
  | «show» j n i k =>
    simp only [move]
    cases W.kitAt j n i with
    | none => exact h
    | some κ => exact Ends.seq _ fun _ => leaves_ite (fun _ => (Ends.map _ _).2 (Ends.served (h.step univ _) _ _)) fun _ => h
  | call x named =>
    refine leaves_ite (fun _ => Ends.after (Ends.served (h.step C' x) _ _) fun r e => ?_) fun _ => ?_
    · obtain ⟨⟨r, B⟩, V⟩ := r
      have b := note_book W named B x r
      dsimp only
      generalize W.note named B x r = u at b
      obtain ⟨W', _ | ⟨j, l, c⟩⟩ := u
      · subst b; exact e
      · subst b; exact Ends.fmap _ fun _ => e
    · show Filled C (G.join (Three.door.joins x x.refuse)) _
      rw [joins_refuse]; exact h
theorem filled {α : Type} (key : Key) (A : Player R α) :
    Leaves (fun r => Filled C r.1.2 r.2.1.book) (Clerk.played C C' Q key (door.gated (door.prompt A))) := by
  unfold Clerk.played
  refine door.prompt_keeps (I := fun G (s : Desk R × Vault p) => Filled C G s.1.book) ?_ (fun _ _ _ _ _ i e => i.give e) ?_ A (.first nofun)
  exacts [fun _ _ _ i => Ends.fmap _ fun _ => i, fun x _ s i => move_filled key x s i]
theorem le_game {ν : Notion} {A : Late R (Bytes × Sig)}
    (h : ∀ key, Leaves (fun r => Excused C r.2.1.book r.1.2 r.1.1.1 ν → r.1.1.1 ∈ r.2.1.book.signed) (Clerk.played C C' Q key (door.gated A))) :
    Pr (MoulinTables.Wire.game C C' Q (door.shut A)) ≤ Pr (game C C' Q ν A) := by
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

end LateApproval.Three
