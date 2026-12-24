import Freshet.Proof.Views.Erase
import Freshet.Proof.Views.Share
/-! # Two locks: the reduction's host on a move that runs the game's step

When the reduction answers a move by the game's own step, on its copy of the state, its host is the step under the
host of the reduction's oracles (`hostC_lift`). Random oracles keep what they answered (`ro_extends`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The table `T'` holds every value that `T` holds. -/
def Extends {Z : Type} {V : Z → Type} (T T' : Tab V) : Prop := ∀ z v, T z = some v → T' z = some v

theorem ro_extends {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) :
    ∀ r ∈ (lawWith (ro ν) p T).support, Extends T r.2 := by
  refine lawWith_inv (Inv := fun T' => Extends T T') (fun z T' hT' r hr => ?_) p (fun z v h => h)
  obtain ⟨e, hv⟩ := mem_ro ν hr
  intro y w hy
  have := hT' y w hy
  rw [e]
  by_cases hyz : y = z
  · subst hyz; rw [hv w this]; simp
  · rw [update_of_ne hyz]; exact this

variable (St)
/-- The reduction's host on a move that it answers by the game's step. -/
theorem hostC_lift (a : Rho × Mat) (κ : ℕ) (x : Move St) (t : RAll St)
    (hx : redStep St a κ x t.1.1.1 = lift (step St a x t.1.1.1.1) t.1.1.1.2) :
    hostC St a κ x t = (lawWith hostP (step St a x t.1.1.1.1) (t.1.1.2, t.2)).map
      (fun r => (r.1.1, ((((r.1.2, t.1.1.1.2), r.2.1), t.1.2), r.2.2))) := by
  obtain ⟨⟨⟨⟨sR, e⟩, TG⟩, cs⟩, TH⟩ := t
  simp only [hostC, under, redCore, redTab, hx, lift, serve_map, lawWith_map, PMF.map_comp]
  rw [plumb a (step St a x sR) TG cs TH, PMF.map_comp]
  rfl
end Freshet.Views
