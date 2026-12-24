import Whiteout.Proof.Base.Rounding
/-! # Residues modulo q and their representatives -/

section
namespace Whiteout.Base.Residues
open Whiteout.Base.Rounding
abbrev F := ZMod 8380417
abbrev V := Fin 256 → F
def red (f : Poly) : V := fun n => (f n : F)
def rep (w : V) : Poly := fun n => ((w n).val : ℤ)

end Whiteout.Base.Residues
end

section
namespace Whiteout.Base.Residues
open Whiteout.Base.Rounding Polynomial

theorem red_rep (w : V) : red (rep w) = w := by
  funext n; simp [red, rep]

theorem red_eq_iff (f g : Poly) : red f = red g ↔ ∀ k, q ∣ f k - g k := by
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  unfold red
  rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rfl

end Whiteout.Base.Residues
end
