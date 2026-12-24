import Problems.Filter.Prod
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems.PF
open Lean.Grind FinSum Modular Classical Skel Skel.Dist

theorem bytesOf_length {n : Nat} (y : Fin n → Fin 256) : (bytesOf y).length = n := by simp [bytesOf]
theorem bytesOf_getD {n : Nat} (y : Fin n → Fin 256) {i : Nat} (h : i < n) : (bytesOf y).getD i 0 = (y ⟨i, h⟩).val := by
  simp [bytesOf, List.getD_eq_getElem?_getD, h]
theorem bytesOf_inj {n : Nat} {y y' : Fin n → Fin 256} (h : bytesOf y = bytesOf y') : y = y' := by
  funext i
  have a := bytesOf_getD y i.isLt
  rw [h, bytesOf_getD y' i.isLt] at a
  exact Fin.ext a.symm

end Problems.PF
