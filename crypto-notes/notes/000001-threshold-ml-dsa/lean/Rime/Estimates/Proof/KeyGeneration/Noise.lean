import Rime.Estimates.Proof.KeyGeneration.Plan
import Rime.Estimates.Proof.Via
open Common.Hop
noncomputable section
namespace Rime.Estimates.Keygen
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {P : Type} {A : P → Type}
theorem noise_barred (x : P) (label : A x → Dig) (i : Party G) : Law.Calls (Barred i) (noise x label i) 0 :=
  noise_only x label i rfl (fun _ => rfl) fun p j l n => by simp [Barred, p, n]
variable {Z α ι : Type} {V : Z → Type}
theorem eval_off {c : Z → Bool} {p : Prog Z V α} (h : Law.Calls c p 0) {g g' : (z : Z) → V z} (e : ∀ z, c z = false → g z = g' z) :
    Hop.eval g p = Hop.eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h _ q.support_nonempty.some_mem)
  | ask z k ih =>
    have n : c z = false := by have := h.1; cases k : c z <;> simp_all
    simp only [eval_ask, ← e z n]; exact ih _ (by simpa using h.2 _)
theorem noDraw_mapM {l : List ι} {f : ι → Prog Z V α} (h : ∀ i, NoDraw (f i)) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
theorem eval_mapM (g : (z : Z) → V z) (l : List ι) (f : ι → Prog Z V α) : Hop.eval g (l.mapM f) = l.map fun i => Hop.eval g (f i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, eval_bind, ih, eval_pure, List.map_cons]
theorem mapM_eq_map {f : ι → Option α} {h : ι → α} (e : ∀ i b, f i = some b → b = h i) : ∀ {l : List ι} {r}, l.mapM f = some r → r = l.map h
  | [], r, k => by simpa using k.symm
  | a :: l, r, k => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at k
    obtain ⟨x, hx, y, hy, rfl⟩ := k
    rw [e a x hx, mapM_eq_map e hy]; rfl
end Rime.Estimates.Keygen
