import Rime.BoundSessions.Model.Protocol
import Rime.Witness.Live.KeyEval
namespace Rime.BoundSessions.Live
export Rime.Live (ev ev_bind noDraw_bind)
end Rime.BoundSessions.Live
noncomputable section
namespace Rime.BoundSessions.Live
open Classical Function Shared.Games Shared.GamesRime Common
variable {Z α β ι : Type} {V : Z → Type} (g : (z : Z) → V z)

variable {G : Setting} {T : Signer G} (g : (z : Ora T) → z.Ans)
def val (p : Y T α) : Option α := ev g p.run
@[simp] theorem val_pure (a : α) : val g (pure a : Y T α) = some a := rfl
@[simp] theorem val_failure : val g (failure : Y T α) = none := rfl
@[simp] theorem val_bind (p : Y T α) (f : α → Y T β) : val g (p >>= f) = (val g p).bind fun a => val g (f a) := by
  refine (ev_bind g p.run _).trans ?_
  unfold val; cases ev g p.run <;> rfl
@[simp] theorem val_map (p : Y T α) (f : α → β) : val g (f <$> p) = (val g p).map f := by
  refine (val_bind g p fun a => pure (f a)).trans ?_
  cases val g p <;> rfl
@[simp] theorem val_H (x : Point G) : val (α := no_index x.Ans) g (H x) = some (g (.h x)) := rfl
@[simp] theorem val_expand (r : Key) : val g (expandA r) = some (g (.a r)) := rfl
@[simp] theorem val_need (o : Option α) : val g (need o : Y T α) = o := rfl
@[simp] theorem val_discard (p : Y T α) : val g (discard p) = (val g p).map fun _ => () := val_map g p _
theorem val_test (p : Prop) : val g (test p : Y T Unit) = if p then some () else none := by
  unfold test; split <;> rfl
@[simp] theorem val_test_some (p : Prop) (u : Unit) : val g (test p : Y T Unit) = some u ↔ p := by
  rw [val_test]; split <;> simp [*]
@[simp] theorem val_ite (c : Prop) [Decidable c] (p p' : Y T α) : val g (if c then p else p') = if c then val g p else val g p' := by
  split <;> rfl
theorem val_mapM (l : List ι) (f : ι → Y T α) (φ : ι → α) (h : ∀ a ∈ l, val g (f a) = some (φ a)) :
    val g (l.mapM f) = some (l.map φ) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.mapM_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]
theorem val_mapM_none (l : List ι) (f : ι → Y T α) (a : ι) (ha : a ∈ l) (h : val g (f a) = none) : val g (l.mapM f) = none := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.mapM_cons, val_bind]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [h]; rfl
    · simp [ih ha]
theorem val_all (l : List ι) (f : ι → Y T Unit) : val g (all l f) = if ∀ a ∈ l, val g (f a) = some () then some () else none := by
  induction l with
  | nil => simp [all]
  | cons a l ih =>
    have : all (a :: l) f = f a >>= fun _ => all l f := rfl
    rw [this, val_bind, ih]
    cases h : val g (f a) <;> simp [h]
theorem val_mapM' (l : List ι) (f : ι → Y T α) : val g (l.mapM f) = l.mapM fun a => val g (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, val_bind, val_pure, ih]; rfl

def Sure (p : Y T α) : Prop := NoDraw p.run
theorem Sure.pure (a : α) : Sure (Pure.pure a : Y T α) := trivial
theorem Sure.failure : Sure (Alternative.failure : Y T α) := trivial
theorem Sure.bind {p : Y T α} {f : α → Y T β} (h : Sure p) (h' : ∀ a, Sure (f a)) : Sure (p >>= f) :=
  noDraw_bind (p := p.run) h fun | none => trivial | some a => h' a
theorem Sure.map {p : Y T α} (f : α → β) (h : Sure p) : Sure (f <$> p) := h.bind fun _ => trivial
theorem Sure.H (x : Point G) : Sure (BoundSessions.H x : Y T _) := fun _ => trivial
theorem Sure.expand (r : Key) : Sure (expandA r : Y T _) := fun _ => trivial
theorem Sure.need (o : Option α) : Sure (BoundSessions.need o : Y T α) := trivial
theorem Sure.test (p : Prop) : Sure (BoundSessions.test p : Y T Unit) := by unfold BoundSessions.test; split <;> trivial
theorem Sure.discard {p : Y T α} (h : Sure p) : Sure (Functor.discard p) := h.map _
theorem Sure.ite {c : Prop} [Decidable c] {p p' : Y T α} (h : Sure p) (h' : Sure p') : Sure (if c then p else p') := by
  split <;> assumption
theorem Sure.mapM (l : List ι) {f : ι → Y T α} (h : ∀ a, Sure (f a)) : Sure (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem Sure.all (l : List ι) {f : ι → Y T Unit} (h : ∀ a, Sure (f a)) : Sure (BoundSessions.all l f) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact Sure.bind (h a) fun _ => ih
theorem Sure.elim {o : Option ι} {p : Y T α} {f : ι → Y T α} (h : Sure p) (h' : ∀ a, Sure (f a)) : Sure (o.elim p f) := by
  cases o; exacts [h, h' _]
end Rime.BoundSessions.Live
