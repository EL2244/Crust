import Frm.ArrRunSum
import Frm.SumMain
namespace Frm.Arr
open Frm.Sum
variable {Pt Pb In Sl X O HX HY : Type} {Γ : Prg Pt Pb In Sl X O HX HY} {kind : Nat → Kind} {γ : GReq Pt (Lab Sl In) X O → Nat}

/-- A program of depth 1 makes no conditional request. -/
theorem oneGate_depth_one (h : ∀ a p m v vs φ, ¬ Yields (Γ.next a p m (v :: vs)) (some φ)) : OneGate Γ first γ :=
  fun _ _ ⟨a, p, _, m, cl, φ, e, y⟩ _ g _ _ => by
    subst e
    cases cl with
    | nil => simp [req, first] at g
    | cons c cl => exact absurd y (h a p m c.2 (vals cl) φ)
/-- The record of masks names the slot, and only step n is conditional among the steps that the program makes. -/
theorem oneGate_step {n : Nat} (hs : ∀ x y, γ x = γ y → x.r.lab.1 = y.r.lab.1)
    (hn : ∀ a p m vs φ, Yields (Γ.next a p m vs) (some φ) → kind (vs.length + 1) = .gated → vs.length + 1 = n) : OneGate Γ kind γ :=
  fun x y ⟨_, _, _, _, cl, _, e, u⟩ ⟨_, _, _, _, cl', _, e', u'⟩ g g' k => ⟨hs x y k, by
    subst e e'
    have a := hn _ _ _ _ _ u (by simpa [req, vals] using g)
    have b := hn _ _ _ _ _ u' (by simpa [req, vals] using g')
    simp only [vals, List.length_map] at a b
    exact a.trans b.symm⟩

end Frm.Arr
