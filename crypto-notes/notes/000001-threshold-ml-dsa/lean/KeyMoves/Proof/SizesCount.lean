import KeyMoves.Statement.Sizes
import KeyMoves.Proof.Shares
import SeedEngine.Proof.CheckRing

/-! # Counts in one check ring, and the layout of dealings -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical Polynomial SeedEngine

theorem share_le_of_mean {X : Type} [Fintype X] [Nonempty X] {p : X → Prop} {a k : ℕ} (hk : 0 < k)
    (h : mean (unif X) (fun x => ind (p x)) ≤ a / k) : share X p ≤ a / k := by
  have e : share X p = (mean (unif X) fun x => ind (p x)).toReal := by
    rw [mean_unif, share_eq]; simp [ind]
  rw [e]
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (by simp) (by simpa using hk.ne')) h).trans_eq (by simp)

namespace Check
variable (c : Check)
theorem k_pos : 0 < c.k := Proof.Check.residues_pos
theorem row_ne {room} (h : c.Ok room) {v : c.V} (hv : v ≠ 0) : c.row v ≠ 0 := fun z => hv <| funext fun φ => funext fun t =>
  h.read φ (by have := congrFun z (finSigmaFinEquiv ⟨φ, t⟩); rw [row, Equiv.symm_apply_apply] at this; simpa using this)
theorem powers_rare {m : ℕ} {y : Fin m → c.Λ} (hy : y ≠ 0) (b : c.Λ) : share c.Λ (fun γ => ∑ l : Fin m, γ ^ (l.val + 1) * y l = b) ≤ m / c.k := by
  obtain ⟨l, hl⟩ := ne_iff.1 hy
  have := Proof.fewRoots c.Λ (∑ l : Fin m, monomial (l.val + 1) (y l) - C b) m (fun z => hl ?_) ?_
  · refine share_le_of_mean c.k_pos (le_of_eq_of_le ?_ this)
    simp [eval_finsetSum, sub_eq_zero, mul_comm]
  · have := congrArg (coeff · (l.val + 1)) z
    simpa [coeff_monomial, Fin.val_inj] using this
  · rw [natDegree_sub_C]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_monomial_le _).trans l.2
theorem blind_rare {z : c.Λ} (hz : z ≠ 0) (y : c.Λ) : share c.Λ (fun b => b * z = y) ≤ (1 : ℕ) / c.k := by
  simpa using c.powers_rare (m := 1) (y := fun _ => z) (fun e => hz (congrFun e 0)) y
theorem weights_rare {y : Fin c.m → c.Λ} (hy : y ≠ 0) : share ((Fin c.side → c.Λ) × (Fin c.side → c.Λ))
    (fun α => ∑ l, α.1 (c.pair l).1 * α.2 (c.pair l).2 * y l = 0) ≤ (2 : ℕ) / c.k := by
  refine share_le_of_mean c.k_pos ?_
  have := (Proof.weights c.Λ _ _ _ y hy).1 c.pair
  convert this <;> rfl
end Check

section Lay
variable {M : Type} {m w : ℕ}
/-- The outputs of dealings in one list, and a list in groups. -/
def lay [Zero M] (x : Fin w → Fin m → M) (a : Fin m) : M :=
  if h : 0 < w then x ⟨a % w, Nat.mod_lt _ h⟩ ⟨a / w, (Nat.div_le_self ..).trans_lt a.2⟩ else 0
@[inherit_doc lay] def groups [Zero M] (w : ℕ) (v : Fin m → M) (h : Fin w) (t : Fin m) : M := if a : w * t + h < m then v ⟨_, a⟩ else 0
theorem laid_lay [Zero M] (x : Fin w → Fin m → M) : Laid x (lay x) := fun h t a e => by
  rw [lay, dif_pos h.pos]
  congr 1 <;> refine Fin.ext ?_ <;> simp [e, Nat.mul_add_div h.pos, Nat.div_eq_of_lt h.2, Nat.mod_eq_of_lt h.2]
theorem Laid.groups [Zero M] (hw : 0 < w) {v y : Fin m → M} (h : Laid (groups w v) y) : y = v := funext fun a => by
  rw [h ⟨a % w, Nat.mod_lt _ hw⟩ ⟨a / w, (Nat.div_le_self ..).trans_lt a.2⟩ a (Nat.div_add_mod ..).symm, KeyMoves.groups,
    dif_pos (by simp [Nat.div_add_mod])]
  simp [Nat.div_add_mod]
variable (A : Type) [CommRing A] [AddCommGroup M] [Module A M]
/-- The same as linear maps. -/
def layL : (Fin w → Fin m → M) →ₗ[A] Fin m → M where
  toFun := lay
  map_add' x y := funext fun a => by simp only [lay, Pi.add_apply]; split <;> simp
  map_smul' r x := funext fun a => by simp only [lay, Pi.smul_apply]; split <;> simp
@[inherit_doc layL] def groupsL (h : Fin w) : (Fin m → M) →ₗ[A] Fin m → M where
  toFun v := groups w v h
  map_add' x y := funext fun a => by simp only [groups, Pi.add_apply]; split <;> simp
  map_smul' r x := funext fun a => by simp only [groups, Pi.smul_apply]; split <;> simp
end Lay

end KeyMoves
