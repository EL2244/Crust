import Shared.Oracle.Lifted.OneHLivePath
import Shared.Shell.Line.Spec
open Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Shared.Games.Six.Live
open Classical Finset Function
open Common
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Common (serve_map serve_call)
variable {α β φ : Type}

section
variable {Z : Type} {V : Z → Type} {g : (z : Z) → V z}
theorem path_each : ∀ {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}, (∀ i, Games.Lifted.OneH.Live.Path g (f i) (a i)) → Games.Lifted.OneH.Live.Path g (each n f) a
  | 0, _, _, _ => funext fun i => i.elim0
  | _ + 1, _, a, h => path_bind (h 0) (path_bind (path_each fun i => h i.succ) (Fin.cons_self_tail a))
theorem path_via {Z' : Type} {V' : Z' → Type} {g' : (z : Z') → V' z} {ρ : (z : Z) → Prog Z' V' (V z)}
    (hρ : ∀ z, Games.Lifted.OneH.Live.Path g' (ρ z) (g z)) {p : Prog Z V α} {a} (h : Games.Lifted.OneH.Live.Path g p a) : Games.Lifted.OneH.Live.Path g' (p.via ρ) a := by
  induction p with
  | ret b => exact h
  | draw q k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask x k ih => exact path_bind (hρ x) (ih _ h)
end

end Shared.Games.Six.Live
