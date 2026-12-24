import RobustTables.Proof.Rate.LedgerTools

/-! # What one move of the holders adds to the book -/
noncomputable section
namespace RobustTables.Rate.Ledgers
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck.Frame (Walks)
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key) {α : Type}

/-- The book of a state. -/
abbrev bk (s : X.State) : Book p := s.2.1.desk.book
/-- Nothing is new. -/
abbrev Still (Q : ℕ) (K K' : Book p) : Prop := Grows Q (fun _ => False) (fun _ => False) K K'
theorem walks_booked (F : Finset p.Party) (x : Call p) (s : Desk X.R × Vault p) : Walks (fun _ => True)
    (fun r => Grows Q (fun a => ∃ s, x = .commit a s) (fun l => ∃ j, x = .list j l) s.1.book r.1.2 ∧ Gives x r.1.1 r.1.2) (booked C Q key F x s) :=
  walks_serve (post := fun r : x.Reply × Book p => Grows Q (fun a => ∃ s, x = .commit a s) (fun l => ∃ j, x = .list j l) s.1.book r.2 ∧ Gives x r.1 r.2)
    (fun _ _ => Walks.any _) (book_step C F x s.1.book) _
theorem walks_show (j n i k) (W : Desk X.R) (V : Vault p) :
    Walks (fun _ => True) (fun r => Still Q W.book r.2.1.book) (Wire.move C C' Q key (.show j n i k) (W, V)) := by
  refine walks_elim (.refl _) fun κ _ => (Walks.any _).seq fun _ => .ite (fun _ => walks_map ?_) fun _ => .refl _
  exact (walks_booked C Q key univ _ (W, V)).mono (fun _ e => e) fun r e => e.1.mono (fun _ ⟨_, e⟩ => nomatch e) fun _ ⟨_, e⟩ => nomatch e
theorem walks_showing {β : Type} (j n i k) (W : X.Held) (V : Vault p) (f : Open p → X.Held → X.Rear (β × X.Held))
    (hf : ∀ o W, Walks (fun _ => True) (fun r => r.2.desk = W.desk) (f o W)) :
    Walks (fun _ => True) (fun r => Still Q W.desk.book r.2.1.desk.book) (onShowing C C' Q key j n i k W V f) := by
  refine walks_elim (.refl _) fun o _ => .ite (fun _ => (Walks.any _).seq fun _ => .ite (fun _ => ?_) fun _ => .refl _) fun _ => .refl _
  refine (walks_lift (walks_show C C' Q key j n i k W.desk V)).bind fun r e => walks_map ((hf o _).mono (fun _ e => e) fun y z => ?_)
  dsimp only; rw [z]; exact e
theorem Still.any {c t} {K K' : Book p} (h : Still Q K K') : Grows Q c t K K' := h.mono (fun _ e => e.elim) fun _ e => e.elim
theorem note_book (W : X.Core) (named B) (x : Call p) (r : x.Reply) : (W.note named B x r).1.desk.book = B := by
  cases x <;> first | rfl | (cases r <;> rfl)
/-- The lists that a move after the message may open. -/
def Step.Lists (x : X.Step) (l : Listing p) : Prop := ∃ j n, x = .call (.list j l) n
def Step.Gives : (x : X.Step) → x.Reply → Book p → Prop
  | .call (.list j l) _, r, K => r.2 ≠ none → l.Valid ∧ l.base ∈ K.called j
  | _, _, _ => True
theorem walks_step (x : X.Step) (W : X.Held) (V : Vault p) : Walks (fun _ => True)
    (fun r => Grows Q (fun _ => False) (Step.Lists x) W.desk.book r.2.1.desk.book ∧ Step.Gives x r.1 r.2.1.desk.book) (step C C' Q key x (W, V)) := by
  have same {c t} : Grows Q c t W.desk.book W.desk.book := .refl _
  cases x with
  | hash | ask | masks | probe | judge => exact (Walks.any _).map fun _ => ⟨same, trivial⟩
  | pads | pair => exact .ite (fun _ => (Walks.any _).map fun _ => ⟨same, trivial⟩) fun _ => ⟨same, trivial⟩
  | call x named =>
    refine .ite (fun ad => (walks_lift (walks_booked C Q key C' x (W.desk, V))).bind ?_) fun _ => ⟨same, ?_⟩
    · rintro ⟨⟨r, B⟩, V'⟩ ⟨g, e⟩
      have g' : Grows Q (fun _ => False) (Step.Lists (.call x named)) W.desk.book B :=
        g.mono (by rintro a ⟨s, rfl⟩; exact ad.1) (by rintro l ⟨j, rfl⟩; exact ⟨j, named, rfl⟩)
      have nb := note_book W.toCore named B x r
      have gv (m) (h : (W.toCore.note named B x r).2 = none → m = none) : Step.Gives (.call x named) (r, m) B := by
        cases x with
        | list j l => exact fun hm => e fun z => hm (h (by rw [show r = none from z]; rfl))
        | _ => trivial
      dsimp only
      generalize W.toCore.note named B x r = n at nb gv
      obtain ⟨D, _ | ⟨j, l, chals⟩⟩ := n
      · exact ⟨nb ▸ g', nb ▸ gv none fun _ => rfl⟩
      · exact (Walks.any _).seq fun u => ⟨nb ▸ g', nb ▸ gv _ nofun⟩
    · cases x <;> first | trivial | exact fun e => (e rfl).elim
  | «show» j n i k => exact walks_map ((walks_lift (walks_show C C' Q key j n i k W.desk V)).mono (fun _ e => e) fun _ e => ⟨e.mono (fun _ e => e) nofun, trivial⟩)
  | dispute j n h dl ch =>
    refine walks_elim ⟨same, trivial⟩ fun o _ => .ite (fun _ => (Walks.any _).seq fun _ => .ite (fun _ => ?_) fun _ => ⟨same, trivial⟩) fun _ => ⟨same, trivial⟩
    exact (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => ⟨.same rfl rfl rfl, trivial⟩
  | sign j n l =>
    refine ⟨?_, trivial⟩
    cases W.answered j n with
    | none => exact same
    | some a => dsimp only [Option.elim]; split <;> exact same
  | lanes j n i k s =>
    refine Walks.mono (post := fun r => Still Q W.desk.book r.2.1.desk.book) ?_ (fun _ e => e) fun _ e => ⟨e.any, trivial⟩
    rw [step]
    refine walks_showing C C' Q key j n i k W V _ fun _ _ => ?_
    exact (Walks.any _).seq fun _ => .pure rfl
  | places j n i k =>
    refine Walks.mono (post := fun r => Still Q W.desk.book r.2.1.desk.book) ?_ (fun _ e => e) fun _ e => ⟨e.any, trivial⟩
    rw [step]
    refine walks_showing C C' Q key j n i k W V _ fun _ _ => ?_
    exact .pure rfl
  | dismiss => exact ⟨same, trivial⟩

/-- The attempts that a move may commit, and the lists that it may open. -/
def Commits (x : Bytes ⊕ X.Move) (a : Name) : Prop := ∃ j, x = .inr (.commit j a)
def Lists (x : Bytes ⊕ X.Move) (l : Listing p) : Prop := ∃ j n, x = .inr (.late (.call (.list j l) n))
def Move.Gives : (x : Bytes ⊕ X.Move) → Two (fun _ => Out) Firm.Move.Reply x → Book p → Prop
  | .inr (.commit _ a), r, K => r ≠ none → a ∈ K.committed
  | .inr (.late x), r, K => Step.Gives x r K
  | _, _, _ => True
/-- What one move does to the book. -/
def Effect (x : Bytes ⊕ X.Move) (s : X.State) (r : Two (fun _ => Out) Firm.Move.Reply x) (t : X.State) : Prop :=
  Grows Q (Commits x) (Lists x) (bk s) (bk t) ∧ Move.Gives x r (bk t)
theorem walks_host (x : Bytes ⊕ X.Move) (s : X.State) : Walks (fun _ => True) (fun r => Effect Q x s r.1 r.2) (host C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  have same {c t} : Grows Q c t W.desk.book W.desk.book := .refl _
  rcases x with z | x
  · exact (Walks.any _).map fun _ => ⟨same, trivial⟩
  cases x with
  | ask | keys | judge => exact (Walks.any _).map fun _ => ⟨same, trivial⟩
  | shown | name | spoil | ready | pass | dismiss => exact ⟨same, trivial⟩
  | lock => exact .ite (fun _ => (Walks.any _).seq fun _ => (Walks.any _).seq fun _ => ⟨same, trivial⟩) fun _ => ⟨same, trivial⟩
  | audit | sums | single => exact .ite (fun _ => (Walks.any _).map fun _ => ⟨same, trivial⟩) fun _ => ⟨same, trivial⟩
  | hold j y =>
    refine .ite (fun _ => walks_map ((walks_lift (walks_step C C' Q key _ W V)).mono (fun _ e => e) fun _ e => ⟨e.1.mono nofun ?_, trivial⟩)) fun _ => ⟨same, trivial⟩
    rintro l ⟨_, _, e⟩; cases e
  | commit j a =>
    refine .ite (fun _ => (walks_lift (walks_lift (walks_booked C Q key C' _ (W.desk, V)))).bind ?_) fun _ => ⟨same, fun e => (e rfl).elim⟩
    rintro ⟨⟨r, B⟩, V'⟩ ⟨g, -⟩
    refine .pure ?_
    split
    · next m => exact ⟨g.mono (by rintro b ⟨s, e⟩; cases e; exact ⟨j, rfl⟩) (by rintro l ⟨_, e⟩; cases e), fun _ => m⟩
    · exact ⟨same, fun e => (e rfl).elim⟩
  | late x =>
    have go : Walks (fun _ => True) (fun r => Effect Q (.inr (.late x)) (F, W, V) r.1 r.2)
        ((fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (V := Ahead.Val (X := X)) (step C C' Q key x (W, V))) :=
      walks_map ((walks_lift (walks_step C C' Q key x W V)).mono (fun _ e => e) fun _ e =>
        ⟨e.1.mono nofun (by rintro l ⟨j, n, rfl⟩; exact ⟨j, n, rfl⟩), e.2⟩)
    cases x with
    | call y named => cases y <;> first | exact go | exact ⟨same, trivial⟩
    | _ => exact go

end RobustTables.Rate.Ledgers
