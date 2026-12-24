import LateApproval.Proof.Gate.Wire
import LateApproval.Statement.Engine

/-! # Three rounds around the engine: the gate holds -/
noncomputable section
namespace LateApproval.Three.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {G : Gate p} {N : ℕ}
variable {Q Z β : Type} {A : Q → Type} {B : Z → Type}

/-- A call that is no List and no later request. -/
theorem still_held {K : Book p} (h : Held G K) (D : Finset p.Party) (x : MoulinTables.Call p) (a : Three.door.opens x = none)
    (b : ∀ r, Three.door.joins x r = none) : Held G (still C D N K x) := by
  have := h.step (C := C) (Q := N) D x (by simp [a])
  unfold still
  split
  · next r e => rw [e] at this; change Held (G.join _) _ at this; rwa [b] at this
  · exact h
theorem fold_held (j : p.Party) (l : List Item) {K : Book p} (h : Held G K) : Held G (l.foldl (fun K y => still C C'.1 N K (.hold j y)) K) := by
  induction l generalizing K with
  | nil => exact h
  | cons y l ih => exact ih (still_held h _ _ rfl fun _ => rfl)
theorem turn_held (s : Shares → PMF Pair) (E : Ports F C C' Q A Z β B) (key : Key) (υ) (x : F.Turn C C' Z) (t : F.Home) (h : Held G t.desk.book)
    (w : ∀ y ∈ (door (β := β) (B := B)).opens x, ¬ G.Waits y.1 y.2.1) :
    Leaves (fun r => Held (G.join (door.joins x r.1)) r.2.desk.book) (turnWith s N E key υ x t) := by
  cases x with
  | hash z => exact Ends.fmap _ fun _ => h
  | key named ring =>
    refine leaves_ite (fun _ => h) fun _ => ?_
    exact leaves_ite (fun _ => Ends.seq _ fun _ => h.quiet rfl fun _ _ _ e => e) fun _ => h.quiet rfl fun _ _ _ e => e
  | fix k => exact leaves_ite (fun _ => h) fun _ => Ends.fmap _ fun _ => h
  | read rid => exact h
  | draw j => exact leaves_ite (fun _ => h) fun _ => Ends.fmap _ fun g => by dsimp only; split_ifs <;> exact h
  | start j x => exact leaves_ite (fun _ => Ends.fmap _ fun g => by dsimp only; split <;> exact h) fun _ => h
  | collect j n =>
    simp only [turnWith, turn]
    cases t.runs j n with
    | none => exact h
    | some r => exact Ends.fmap _ fun out => by cases out; exacts [h, fold_held j _ h]
  | commit j a =>
    refine leaves_ite (fun _ => Ends.seq _ fun _ => Ends.seq _ fun _ => ?_) fun _ => h
    show Held G (ite _ _ _)
    split_ifs
    exacts [h, h.quiet rfl fun _ _ _ e => e]
  | «show» j n i k =>
    show Held G (Home.desk (Prod.snd (ite _ _ _))).book
    split_ifs
    exacts [still_held h _ _ rfl fun _ => rfl, h]
  | late x =>
    refine leaves_ite (fun _ => Ends.after (Ends.served (h.step C'.1 x fun y e => w _ (Option.mem_map_of_mem _ e)) _ _) fun r e => ?_) fun _ => ?_
    · obtain ⟨⟨r, K⟩, V⟩ := r
      have b := Wire.note_book t.desk (fun _ => {}) K x r
      dsimp only
      generalize t.desk.note (fun _ => {}) K x r = u at b
      obtain ⟨W', _ | ⟨j, l, c⟩⟩ := u
      · subst b; exact e
      · subst b; exact Ends.fmap _ fun _ => e
    · show Held (G.join (Three.door.joins x x.refuse)) _
      rw [joins_refuse]; exact h
  | engine z => exact Ends.fmap _ fun _ => h
theorem holds : Holds := fun p F C C' s N key υ α P => by
  unfold played Door.gated
  refine Ends.mono (door.keeps (I := fun G (t : F.Home) => Held G t.desk.book) ?_ (fun a _ _ i => i.give a) ?_ P (.first rfl rfl)) fun _ h => h.kept
  exacts [fun _ _ _ i => Ends.fmap _ fun _ => i, fun x _ t i w => turn_held s _ key υ x t i w]

attribute [local irreducible] each in
theorem quiet : Quiet := fun p R C m j chals Q Y A y v h => by
  have b : Leaves (fun u : Wire.Terms R × (Fin 16 → Vec 5 Fq) => (u.1.1 = 0 ∧ u.1.2.2 = 0) ∧ u.2 = 0) (m.covers (Q := Q) (Y := Y) j chals (.step v)) :=
    Ends.after (Wire.each_quiet h _) fun z e => Ends.after (Wire.each_quiet h _) fun b e' => ⟨Wire.gather_quiet h j _, by rw [e, e', zero_add]; rfl⟩
  unfold Mine.send
  exact Ends.seq _ fun _ => Ends.after b fun u e => Wire.sum_quiet (b := u.1) (y := u.2) (Wire.gather_quiet h j _) e.1 rfl e.2

end LateApproval.Three.Run
