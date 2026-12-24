import Moulin.Model.Window.Claims

open scoped ENNReal BigOperators Classical
open Finset

namespace Moulin.Proof.Window

variable {τ : Ty} (P : Par τ)

lemma val_sub_natCast (l v : ZMod τ.Pm) : ((((l - v).val : ℕ) : ZMod τ.Pm)) = l - v :=
  ZMod.natCast_zmod_val _

lemma A_val (hD : 0 < P.Dc) {l v : ZMod τ.Pm} (hv : v ∈ P.A l) : P.Th ≤ v.val ∧ v.val < P.ThM := by
  unfold Par.A at hv
  rw [Finset.mem_filter] at hv
  have hv := P.cell_okCell hv.2
  unfold Par.okCell at hv
  set r := (l - v).val with hr
  have h1 : P.Dc * (r / P.Dc) ≤ r := Nat.mul_div_le r P.Dc
  have h2 : r < P.Dc * (r / P.Dc + 1) := by
    rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ r hD
  have h3 : r < τ.Pm := ZMod.val_lt _
  have := hv r h1 (lt_min h2 h3)
  rwa [hr, val_sub_natCast, sub_sub_cancel] at this

lemma adm_of_cell (hD : 0 < P.Dc) (l : ZMod τ.Pm) (lam : ℕ) (hlt : P.Dc * lam < τ.Pm)
    (hc : P.cell l lam) : l - ((P.Dc * lam : ℕ) : ZMod τ.Pm) ∈ P.A l := by
  unfold Par.A
  rw [Finset.mem_filter]
  refine ⟨mem_univ _, ?_⟩
  unfold Par.Adm
  rw [sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_cancel_left _ hD]
  exact hc

end Moulin.Proof.Window
