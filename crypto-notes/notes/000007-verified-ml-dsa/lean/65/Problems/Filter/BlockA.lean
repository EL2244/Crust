import Problems.Filter.Filter
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems.PF
open Lean.Grind FinSum Modular Classical Skel Skel.Dist
open Sig.Polys (toq Rq)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] unifT unifNat draws prodF

theorem tab_getD {α : Type} {n m : Nat} (g : Nat → α) (z : α) (h : m < n) : (tab n g).getD m z = g m := by
  unfold tab; simp [List.getD_eq_getElem?_getD, h]
theorem polyQ_tOf (A : Mat) (s : Nat → Int) {i : Nat} (hi : i < 6) : polyQ ((tOf A s).getD · 0) 0 i = abar A (polysQ s) i :=
  Sig.NP.ext_coeff fun j hj => by
    unfold polyQ tOf
    rw [Sig.NP.coeff_ofCoeffs _ hj]
    dsimp only
    rw [tab_getD _ _ (by omega), show (0 + 256 * i + j) / 256 = i by omega, show (0 + 256 * i + j) % 256 = j by omega]
end Problems.PF
