import Pingo.Game.Wire.Fresh
import Common.Tools.Same

/-! # Pingo: a piece of the mirror under fresh draws, beside a piece of the outer layer over the true game -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold
variable {Γ : Family} {α β γ : Type}

/-- A piece of the mirror, with fresh draws for its values. -/
def up (x : M Γ α) (s : Mir Γ) : Common.P (α × Mir Γ) := (x s).via freshly
theorem up_bind (x : M Γ α) (f : α → M Γ β) (s) : up (x >>= f) s = up x s >>= fun r => up (f r.1) r.2 := via_bind _ (x s) _
theorem up_map (x : M Γ α) (f : α → β) (s) : up (f <$> x) s = (fun r => (f r.1, r.2)) <$> up x s := by
  rw [← bind_pure_comp, up_bind]; rfl
theorem up_pure (a : α) (s : Mir Γ) : up (pure a) s = pure (a, s) := rfl
theorem up_get (f : Mir Γ → M Γ α) (s) : up (get >>= f) s = up (f s) s := rfl
theorem up_book (f : Book Γ → M Γ α) (s) : up (M.book >>= f) s = up (f s.book) s := rfl
theorem up_draw (p : PMF α) (s : Mir Γ) : up (M.draw p) s = (·, s) <$> sample p := rfl
theorem up_alter (f) (s : Mir Γ) : up (M.alter f) s = pure ((), { s with truth := f s.truth }) := rfl
theorem up_cal (c : Cal Γ) (s) : up (M.cal c) s = (·, s) <$> freshly c := rfl
theorem up_mint {z : Ora Γ} (h : ¬ IsFips z) (s) : up (M.mint z) s = (·, s) <$> sample (lawOf z) := by
  rw [M.mint, up_get]; split
  · rfl
  · rw [up_cal, freshly_mint h]

variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part)
/-- The true game under its rules. -/
def ruled := guarded C (call : Bytes → Common.P Out) (fun s : Truth Γ => (s.tapes, s.pick)) (truth C key part)
/-- A piece of the outer layer over the true game, with the states regrouped. -/
def down (y : Keeping Γ α) (s : Mir Γ) : Common.P (α × Mir Γ) :=
  (fun r => (r.1.1, ⟨r.1.2, r.2.1, r.2.2.1, r.2.2.2⟩)) <$> (y s.book).serve (ruled C key part) (s.ledger, s.foul, s.truth)
theorem down_bind (x : Keeping Γ α) (f : α → Keeping Γ β) (s) :
    down C key part (x >>= f) s = down C key part x s >>= fun r => down C key part (f r.1) r.2 := by
  show _ <$> Prog.serve _ (x s.book >>= fun r => f r.1 r.2) _ = _
  simp only [down, serve_seq, map_bind, bind_map_left]
/-- The two pieces have one distribution from each state. -/
def Sim (x : M Γ α) (y : Keeping Γ α) : Prop := ∀ s, (up x s).Same (down C key part y s)

namespace Sim
variable {C key part}
theorem pure (a : α) : Sim C key part (Pure.pure a) (Pure.pure a) := fun _ => .refl _
theorem bind {x : M Γ α} {y : Keeping Γ α} {f : α → M Γ β} {g : α → Keeping Γ β} (h : Sim C key part x y)
    (h' : ∀ a, Sim C key part (f a) (g a)) : Sim C key part (x >>= f) (y >>= g) := fun s => by
  rw [up_bind, down_bind]; exact (h s).bind fun r => h' r.1 r.2
theorem map {x : M Γ α} {y : Keeping Γ α} (f : α → β) (h : Sim C key part x y) : Sim C key part (f <$> x) (f <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact h.bind fun _ => pure _
theorem ite {c : Prop} {i i' : Decidable c} {x x' : M Γ α} {y y' : Keeping Γ α} (h : Sim C key part x y) (h' : Sim C key part x' y') :
    Sim C key part (@_root_.ite _ c i x x') (@_root_.ite _ c i' y y') := by
  by_cases e : c
  · rwa [if_pos e, if_pos e]
  · rwa [if_neg e, if_neg e]
theorem dite {c : Prop} {i i' : Decidable c} {x : c → M Γ α} {x' y y'} (h : ∀ e, Sim C key part (x e) (y e))
    (h' : ∀ e, Sim C key part (x' e) (y' e)) : Sim C key part (@_root_.dite _ c i x x') (@_root_.dite _ c i' y y') := by
  by_cases e : c
  · rw [dif_pos e, dif_pos e]; exact h e
  · rw [dif_neg e, dif_neg e]; exact h' e
theorem elim (o : Option β) {x : M Γ α} {y} {f : β → M Γ α} {g} (h : Sim C key part x y) (h' : ∀ b, Sim C key part (f b) (g b)) :
    Sim C key part (o.elim x f) (o.elim y g) := by
  cases o
  · exact h
  · exact h' _
theorem book {f : Book Γ → M Γ α} {g} (h : ∀ b, Sim C key part (f b) (g b)) : Sim C key part (M.book >>= f) (get >>= g) :=
  fun s => h s.book s
theorem get {f : Mir Γ → M Γ α} {y} (h : ∀ s, Sim C key part (f s) y) : Sim C key part (get >>= f) y := fun s => h s s
theorem change (f : Book Γ → Book Γ) : Sim C key part (M.change f) (modify f) := fun _ => .refl _
theorem program (z a) : Sim C key part (M.program z a) (program z a) := change _
theorem draw (p : PMF α) : Sim C key part (M.draw p) (draw p) := fun _ => .refl _
theorem mint {z : Ora Γ} (h : ¬ IsFips z) : Sim C key part (M.mint z) (Pingo.draw (lawOf z)) := fun s => by
  rw [up_mint h]; exact .refl _
theorem bytes : Sim C key part (M.cal .bytes) (Pingo.draw (unif Salt)) := fun _ => .refl _
theorem note (d) {f : Unit → M Γ α} {y} (h : Sim C key part (f ()) y) : Sim C key part (M.cal (.note d) >>= f) y := h
theorem fips (y) : Sim C key part (M.cal (.fips y)) (liftM (call (R := Two _ Inner.Ans) (.inl y) : Outer Γ _)) := fun _ => .refl _
theorem forM (l : List β) {f : β → M Γ Unit} {g} (h : ∀ b, Sim C key part (f b) (g b)) : Sim C key part (l.forM f) (l.forM g) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => exact (h a).bind fun _ => ih
theorem mapM (l : List β) {f : β → M Γ α} {g} (h : ∀ b, Sim C key part (f b) (g b)) : Sim C key part (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → M Γ (R x)} {h' : (x : Q) → Keeping Γ (R x)}
    (e : ∀ x, Sim C key part (h x) (h' x)) (p : Common.Prog Q R α) :
    Sim C key part (fun s => p.serve h s) (fun s => p.serve h' s) := by
  induction p with
  | ret a => exact pure a
  | draw l k ih => exact (draw l).bind ih
  | ask x k ih => exact (e x).bind ih
end Sim
end Pingo.Game
