import RobustTables.Proof.Run.NoteBook

/-! # The run for `u`: what each move does to the book, the nonces and the record of the batches -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
namespace Note
variable {p : Profile} {X : Firm p} (C C' : Finset p.Party) (Q : ℕ) (key : Key)

attribute [local irreducible] Ends

theorem Same.refl (B : Book p) (V : Vault p) : Same B B V V := ⟨rfl, rfl, rfl⟩
theorem show_ends (j : p.Party) (n i : ℕ) (k : X.R.K) (W : Desk X.R) (V : Vault p) :
    Ends (fun r => Same W.book r.2.1.book V V) (Wire.move C C' Q key (.show j n i k) (W, V)) := by
  simp only [Wire.move]
  cases W.kitAt j n i with
  | none => exact ends_pure (Same.refl _ _)
  | some κ =>
    refine ends_seq _ fun _ => ends_ite (fun _ => ?_) fun _ => ends_pure (.refl _ _)
    exact (booked_ends C univ Q key (.reclaim j n i) (W, V)).map fun r e => ⟨e.made, e.key, rfl⟩
theorem onShowing_ends {β : Type} (j : p.Party) (n : Name) (i : Fin 16) (k : X.R.K) (W : X.Held) (V : Vault p) {f : Open p → X.Held → X.Rear (β × X.Held)}
    (hf : ∀ o W, Ends (fun r => r.2.desk = W.desk) (f o W)) :
    Ends (fun r => Same W.desk.book r.2.1.desk.book V r.2.2) (onShowing C C' Q key j n i k W V f) := by
  unfold onShowing
  cases W.seen j n with
  | none => exact ends_pure (Same.refl _ _)
  | some o =>
    refine ends_ite (fun _ => ends_seq _ fun _ => ends_ite (fun _ => ?_) fun _ => ends_pure (.refl _ _)) fun _ => ends_pure (.refl _ _)
    refine (show_ends C C' Q key j n i k W.desk V).lift.bind fun r e => (hf o _).map fun y h => ?_
    show Same _ y.2.desk.book V V
    rw [h]; exact e

/-- What a move after the message does. -/
def Stepped (B B' : Book p) (V V' : Vault p) : (x : X.Step) → x.Reply → Prop
  | .call y _, r => Booked key B B' V V' y r.1
  | _, _ => Same B B' V V'
theorem note_book (W : X.Core) (named : Option Item → Wire.Named X.R) (B : Book p) (x : Call p) (r : x.Reply) : (W.note named B x r).1.desk.book = B := by
  show (W.desk.note named B x r).1.book = B
  unfold Desk.note; split <;> rfl
theorem step_ends (x : X.Step) (W : X.Held) (V : Vault p) :
    Ends (fun r => Stepped key W.desk.book r.2.1.desk.book V r.2.2 x r.1) (step C C' Q key x (W, V)) := by
  cases x with
  | hash | ask | masks | probe | judge => simp only [step]; exact ends_map _ fun _ => Same.refl _ _
  | pads | pair => simp only [step]; exact ends_ite (fun _ => ends_map _ fun _ => Same.refl _ _) fun _ => ends_pure (Same.refl _ _)
  | dismiss => exact ends_pure (Same.refl _ _)
  | call y named =>
    refine ends_ite (fun _ => (booked_ends C C' Q key y (W.desk, V)).lift.bind fun r e => ?_) fun h => ends_pure (booked_refuse key _ V y (.inr ?_))
    · obtain ⟨⟨r, B⟩, V'⟩ := r
      have nb := note_book W.toCore named B y r
      dsimp only
      generalize W.toCore.note named B y r = n at nb
      obtain ⟨D, _ | ⟨j, l, chals⟩⟩ := n
      · refine ends_pure ?_
        show Booked key _ D.desk.book V V' y r
        rw [show D.desk.book = B from nb]; exact e
      · refine ends_seq _ fun _ => ends_pure ?_
        show Booked key _ D.desk.book V V' y r
        rw [show D.desk.book = B from nb]; exact e
    · rintro c rfl; exact h ⟨trivial, trivial⟩
  | «show» j n i k => exact (show_ends C C' Q key j n i k W.desk V).lift.map fun r e => e
  | dispute j n h dl ch =>
    simp only [step]
    cases W.seen j n with
    | none => exact ends_pure (Same.refl _ _)
    | some o =>
      refine ends_ite (fun _ => ends_seq _ fun _ => ends_ite (fun _ => ?_) fun _ => ends_pure (Same.refl _ _)) fun _ => ends_pure (Same.refl _ _)
      refine ends_seq _ fun _ => ends_seq _ fun _ => ends_seq _ fun _ => ends_pure ?_
      exact Same.mk rfl rfl rfl
  | sign j n l =>
    refine ends_pure ?_
    cases W.answered j n with
    | none => exact Same.refl _ _
    | some a => simp only [Option.elim_some]; split_ifs <;> exact Same.refl _ _
  | lanes j n i k s =>
    simp only [step]
    refine onShowing_ends C C' Q key j n i k W V fun _ _ => ?_
    exact ends_seq _ fun _ => ends_pure rfl
  | places j n i k =>
    simp only [step]
    refine onShowing_ends C C' Q key j n i k W V fun _ _ => ?_
    exact ends_pure rfl

/-- The record without the fields that the simulator does not keep. -/
def strip (F : X.Front) : X.Front := { F with formed := 0, summed := ∅, told := fun _ => ∅ }
/-- What a move does to the record of the batches. -/
def Fronted (F F' : X.Front) (made : Set Item) : (x : X.Move) → x.Reply → Prop
  | .lock j b, r => (r = none ∧ F' = F) ∨ (r ≠ none ∧ F.MayLock C j b ∧ strip F' = strip (F.move j b .locked))
  | x, _ => strip F' = strip (F.note made x)
/-- What a move does to the book and the nonces. -/
def Moved (B B' : Book p) (V V' : Vault p) : (x : X.Move) → x.Reply → Prop
  | .late x, r => Stepped key B B' V V' x r
  | _, _ => Same B B' V V'
theorem move_ends (x : X.Move) (s : X.State) : Ends (fun r => Fronted C s.1 r.2.1 s.2.1.desk.book.made x r.1 ∧
    Moved key s.2.1.desk.book r.2.2.1.desk.book s.2.2 r.2.2.2 x r.1) (move C C' Q key x s) := by
  obtain ⟨F, W, V⟩ := s
  cases x with
  | ask | keys | judge => exact ends_map _ fun _ => ⟨rfl, Same.refl _ _⟩
  | shown | name | spoil | ready | pass | dismiss => exact ends_pure ⟨rfl, Same.refl _ _⟩
  | lock j b =>
    exact ends_ite (fun h => ends_seq _ fun _ => ends_seq _ fun _ => ends_pure ⟨.inr ⟨nofun, h, rfl⟩, Same.refl _ _⟩) fun _ =>
      ends_pure ⟨.inl ⟨rfl, rfl⟩, Same.refl _ _⟩
  | hold j y =>
    exact ends_ite (fun _ => (step_ends C C' Q key (.call (.hold j y) F.at') W V).lift.map fun r e => ⟨rfl, e⟩) fun _ => ends_pure ⟨rfl, Same.refl _ _⟩
  | commit j a =>
    refine ends_ite (fun _ => (booked_ends C C' Q key _ (W.desk, V)).lift.lift.bind fun r e => ends_pure ?_) fun _ => ends_pure ⟨rfl, Same.refl _ _⟩
    split_ifs
    exacts [⟨rfl, e.made, e.key, rfl⟩, ⟨rfl, e.made, e.key, rfl⟩, ⟨rfl, Same.refl _ _⟩]
  | audit | sums | single => exact ends_ite (fun _ => ends_map _ fun _ => ⟨rfl, Same.refl _ _⟩) fun _ => ends_pure ⟨rfl, Same.refl _ _⟩
  | late x =>
    have other : Ends (fun r : x.Reply × X.State => strip r.2.1 = strip (F.note W.desk.book.made (.late x)) ∧
        Stepped key W.desk.book r.2.2.1.desk.book V r.2.2.2 x r.1) ((fun r => (r.1, F.note ∅ (.late x), r.2)) <$>
          (lift (step C C' Q key x (W, V)) : X.Whole _)) :=
      (step_ends C C' Q key x W V).lift.map fun r e => ⟨by cases x with | call y => cases y <;> rfl | _ => rfl, e⟩
    cases x with
    | call y named =>
      cases y with
      | hold => exact ends_pure ⟨rfl, Same.refl _ _⟩
      | _ => exact other
    | _ => exact other
end Note

end RobustTables.Run
