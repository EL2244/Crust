import LateApproval.Proof.Gate.Three
import LateApproval.Statement.Wire

/-! # Three rounds on messages: the gate holds, and messages that release nothing are quiet -/
noncomputable section
namespace LateApproval.Three.Wire
open Common Common.KeyOnly Finset Function Classical
open MoulinTables MoulinTables.Wire
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {Q : ℕ} {G : Gate p}

theorem note_book (W : Desk R) (named B) (x : Call p) (r : x.Reply) : (W.note named B x r).1.book = B := by
  unfold Desk.note; split <;> rfl
theorem move_held (key : Key) (x : Move R) (s : Desk R × Vault p) (h : Held G s.1.book) (w : ∀ y ∈ door.opens x, ¬ G.Waits y.1 y.2.1) :
    Leaves (fun r => Held (G.join (door.joins x r.1)) r.2.1.book) (move C C' Q key x s) := by
  obtain ⟨W, V⟩ := s
  cases x with
  | hash z => exact Ends.fmap _ fun _ => h
  | commit j a =>
    refine leaves_ite (fun _ => Ends.after (Ends.served (h.step C' _ fun _ e => (Option.not_mem_none _ e).elim) _ _) fun r e => leaves_ite (fun _ => ?_) fun _ => h) fun _ => h
    exact Ends.seq _ fun _ => Ends.seq _ fun _ => e
  | «show» j n i k =>
    simp only [move]
    cases W.kitAt j n i with
    | none => exact h
    | some κ => exact Ends.seq _ fun _ => leaves_ite (fun _ => (Ends.map _ _).2 (Ends.served (h.step univ _ fun _ e => (Option.not_mem_none _ e).elim) _ _)) fun _ => h
  | call x named =>
    refine leaves_ite (fun _ => Ends.after (Ends.served (h.step C' x fun y e => w _ (Option.mem_map_of_mem _ e)) _ _) fun r e => ?_) fun _ => ?_
    · obtain ⟨⟨r, B⟩, V⟩ := r
      have b := note_book W named B x r
      dsimp only
      generalize W.note named B x r = u at b
      obtain ⟨W', _ | ⟨j, l, c⟩⟩ := u
      · subst b; exact e
      · subst b; exact Ends.fmap _ fun _ => e
    · show Held (G.join (Three.door.joins x x.refuse)) _
      rw [joins_refuse]; exact h
theorem holds : Holds := fun p R C C' Q key α A => by
  unfold Clerk.played Door.gated
  refine Ends.mono (door.keeps (I := fun G (s : Desk R × Vault p) => Held G s.1.book) ?_ (fun a _ _ i => i.give a) ?_ A (.first rfl rfl)) fun _ h => h.kept
  exacts [fun _ _ _ i => Ends.fmap _ fun _ => i, fun x _ s i w => move_held key x s i w]

/-- The entries of such a message, but for those of Mask, are zero. -/
theorem gather_quiet {v : View p} (h : ¬ Opening v) (j : p.Party) (g : Finset p.Party → Terms R) :
    (Label.gather j (.step v) g : Terms R).1 = 0 ∧ (Label.gather j (.step v) g : Terms R).2.2 = 0 := by
  have no (i : ℕ) : ¬ MoulinTables.Wire.Released v i := fun e => h (e.1.trans_lt e.2)
  exact ⟨funext fun l => if_neg fun e => h (First.opening ⟨e.1, e.2.1⟩),
    Prod.ext (funext fun l => if_neg fun e => h e.1) (funext fun i => funext fun l => if_neg fun e => no i e.1)⟩
theorem each_quiet {X β : Type} {Y : X → Type} [Zero β] {v : View p} (h : ¬ Opening v) (f : Fin 16 → Prog X Y β) :
    Leaves (· = 0) (each 16 fun i : Fin 16 => if MoulinTables.Wire.Released v i then f i else pure 0) := by
  have no (i : ℕ) : ¬ MoulinTables.Wire.Released v i := fun e => h (e.1.trans_lt e.2)
  simp only [no, if_false, each_pure]; rfl
theorem sum_quiet {a b : Terms R} {x y : Fin 16 → Vec 5 Fq} (ha : a.1 = 0 ∧ a.2.2 = 0) (hb : b.1 = 0 ∧ b.2.2 = 0) (hx : x = 0) (hy : y = 0) :
    ((a, x) + (b, y)).1.1 = 0 ∧ ((a, x) + (b, y)).1.2.2 = 0 ∧ ((a, x) + (b, y)).2 = 0 := by
  simp only [Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, ha.1, ha.2, hb.1, hb.2, hx, hy, add_zero, and_self]
attribute [local irreducible] each in
theorem quiet : Quiet := fun p R C C' σ o y j v h => by
  have a (s) : Leaves (· = 0) (locked (Q := Bytes) (A := fun _ => Out) C' σ o s j (.step v)) := each_quiet h _
  have b (s) : Leaves (fun u : Terms R × (Fin 16 → Vec 5 Fq) => (u.1.1 = 0 ∧ u.1.2.2 = 0) ∧ u.2 = 0)
      (streams (Q := Bytes) (A := fun _ => Out) C' σ s j (.step v)) :=
    (Ends.map _ _).2 (Ends.mono (each_quiet h _) fun _ e => ⟨gather_quiet h j _, by rw [e]; rfl⟩)
  unfold send
  exact Ends.seq _ fun s => Ends.seq _ fun _ => Ends.after (a s) fun _ e => Ends.after (b s) fun u e' =>
    sum_quiet (b := u.1) (y := u.2) (gather_quiet h j _) e'.1 e e'.2

end LateApproval.Three.Wire
