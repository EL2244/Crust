import Rime.Estimates.Model.Entries
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Witness.Live.KeyEval
noncomputable section
namespace Rime.Estimates.Live
open Classical Function Shared.Games Shared.GamesRime Common Rime.Live
variable {α β ι : Type}
theorem ev_each {Z : Type} {V : Z → Type} (g : (z : Z) → V z) : ∀ (n : ℕ) (f : Fin n → Prog Z V α),
    ev g (each n f) = fun i => ev g (f i)
  | 0, f => funext fun i => i.elim0
  | n + 1, f => by simp only [each, ev_bind, ev_pure, ev_each g n]; funext i; refine i.cases rfl fun _ => rfl
theorem noDraw_each {Z : Type} {V : Z → Type} : ∀ (n : ℕ) (f : Fin n → Prog Z V α), (∀ i, NoDraw (f i)) → NoDraw (each n f)
  | 0, _, _ => trivial
  | n + 1, _, h => noDraw_bind (h 0) fun _ => noDraw_bind (noDraw_each n _ fun i => h i.succ) fun _ => trivial
theorem ev_via {Q Z : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (h : (x : Q) → Prog Z V (R x)) (p : Prog Q R α) :
    ev g (p.via h) = ev (fun x => ev g (h x)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact ih _
  | ask x k ih => exact (ev_bind g _ _).trans (ih _)
theorem noDraw_via {Q Z : Type} {R : Q → Type} {V : Z → Type} (h : (x : Q) → Prog Z V (R x)) (hh : ∀ x, NoDraw (h x))
    {p : Prog Q R α} (hp : NoDraw p) : NoDraw (p.via h) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact hp.elim
  | ask x k ih => exact noDraw_bind (hh x) fun v => ih v (hp v)
variable {G : Setting}

theorem noDraw_noise {P : Type} {A : P → Type} (x : P) (label : A x → Dig) (i : Party G) : NoDraw (noise x label i) :=
  fun _ => noDraw_each _ _ fun j => by
    split
    · exact fun _ => trivial
    · split
      exacts [fun _ => trivial, trivial]
end Rime.Estimates.Live
