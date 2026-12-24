import Refine.Nunatak.Proof.Moves
import Refine.Nunatak.Proof.Bits
/-! # Outcomes of the items of a call -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Protocol Wire Classical Function
open nunatak (Abort)

/-- The result, the notes and the model's state after a program. -/
abbrev Outcome (α : Type) := (Except Abort α × Notes) × MState
/-- The outcome after a further step that touches neither notes nor state. -/
def Outcome.after {α β : Type} (f : α → Except Abort β) (o : Outcome α) : Outcome β := ((o.1.1.bind f, o.1.2), o.2)
/-- The notes once the step at position pos is taken. -/
abbrev Wire.Notes.taken (N : Notes) (p : Party) (pos : ℕ) : Notes := N.upd p (·.onSteps (·.set pos .done))
/-- The steps in flight name attempts of the notes. -/
def Ranged (n : Note) : Prop := ∀ u ∈ n.steps, ∀ t ∈ u.attempt, t < n.attempts.length
/-- The notes are sound after a success, and the session may end after an abort. -/
def Fine {α : Type} (p : Party) (o : Outcome α) : Prop :=
  match o.1.1 with
  | .ok _ => Sound p (o.1.2.party p) o.1.2.names o.2
  | .error _ => Ends p (o.1.2.party p) o.1.2.names o.2 ∧ Ranged (o.1.2.party p)
variable {p : Party} {st : MState} {n n' : Note} {M : Names} {z : Session}
theorem Sound.ranged (h : Sound p n M st) : Ranged n := by
  intro u hu t ht
  cases o : n.session with
  | none => simp [Note.steps, o] at hu
  | some z => exact ((h.session z o).2.2.2.2 u (by simpa [Note.steps, o] using hu) t ht).1
theorem Ranged.of_subset (h : Ranged n) (len : n'.attempts.length = n.attempts.length)
    (sub : ∀ u ∈ n'.steps, u = .done ∨ u ∈ n.steps) : Ranged n' := fun u hu t ht => by
  rcases sub u hu with rfl | e
  · cases ht
  · exact len ▸ h u e t ht
theorem Ranged.taken (h : Ranged n) (hz : n.session = some z) {pos : ℕ} (len : n'.attempts.length = n.attempts.length)
    (steps : n'.steps = z.steps.set pos .done) : Ranged n' :=
  h.of_subset len fun u hu => (List.mem_or_eq_of_mem_set (steps ▸ hu)).symm.imp id fun e => by simpa [Note.steps, hz] using e
theorem Fine.after {α β : Type} {o : Outcome α} (h : Fine p o) (f : α → Except Abort β) : Fine p (o.after f) := by
  obtain ⟨⟨_ | a, N⟩, st⟩ := o
  · exact h
  · unfold Fine Outcome.after
    simp only [Except.bind]
    cases f a
    exacts [⟨Sound.ends h, Sound.ranged h⟩, h]
theorem sem_after {α β : Type} {h : Host} {x : Run α} {N : Notes} {o : Outcome α} (e : sem h x N st = pure o)
    {g : α → Run β} {f : α → Except Abort β} (hg : ∀ a N st, sem h (g a) N st = pure ((f a, N), st)) :
    sem h (x >>= g) N st = pure (o.after f) := by
  rw [sem_bind, e]
  obtain ⟨⟨_ | a, N⟩, st⟩ := o
  · rfl
  · exact hg a N st
theorem sem_index_ask {β : Type} {h : Host} {N N₁ : Notes} {t : ℕ} (mk : ℕ → Protocol.Ask etaMac)
    {a : (mk (N.names.attempt ((N.party p).id t))).Reply × MState} (e : N₁.names = N.names ∧ (N₁.party p).id t = (N.party p).id t)
    (E : h (.inr (mk (N.names.attempt ((N.party p).id t)))) st = pure a) (g : (j : ℕ) → (mk j).Reply → Run β) :
    sem h (index p t >>= fun j => ask (mk j) >>= g j) N₁ st = sem h (g _ a.1) N₁ a.2 := by
  rw [sem_bind_ok _ _ _ (sem_index ..), e.1, e.2, sem_bind, sem_ask, E]; rfl
/-- receive, by the length and the MAC of Statement.Steps. -/
theorem sem_receive' (h : Host) (N : Notes) (st : MState) (mac : Mac) (c : Corruption) (p : Party) (t : ℕ) (s : String) (len : ℕ)
    (log x : Bytes) : sem h (receive mac c p t s len log x) N st =
    pure (if x.length ≠ len then (.error .Malformed, N.upd p (·.drop t))
      else if ¬ (N.linkAt mac p t).Sealed s log x then (.error .Mac, N.upd p (·.drop t))
      else (.ok (), N.flag c p t s (log ++ x.take (len - 32))), st) := by
  rw [sem_receive]
  by_cases l : x.length = len
  · subst l; simp only [sealed_iff, ne_eq]
  · simp only [ne_eq, l, not_false_eq_true, if_true]
@[simp] theorem onSteps_id (n : Note) (g) (t : ℕ) : (n.onSteps g).id t = n.id t := rfl
@[simp] theorem drop_id (n : Note) (u t : ℕ) : (n.drop u).id t = n.id t := rfl
@[simp] theorem flag_linkAt (N : Notes) (c : Corruption) (p : Party) (t : ℕ) (s : String) (d : Bytes) (mac : Mac) (p' u) :
    (N.flag c p t s d).linkAt mac p' u = N.linkAt mac p' u := by simp [Notes.linkAt]

end Refine.Nunatak
