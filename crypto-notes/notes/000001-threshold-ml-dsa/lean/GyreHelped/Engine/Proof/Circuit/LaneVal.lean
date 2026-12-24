import GyreHelped.Engine.Proof.Circuit.LaneMap
/-! # Values on one lane

On one lane the held values are elements of `ℤ/q`, and the public map reads lane `s` (`prj s`). A sum's value there is
`∑ xᵢ wᵢ(s) + y + c(s)` (`Lin.val`), and a kept result is its mask plus its opened lane. The value at lane `s` of a show run on all
lanes is the value of the same show on lane `s` alone. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace)

variable {κ : ℕ}
/-- The projection to lane `s`. -/
abbrev prj (s : Fin κ) : (Fin κ → Fq) →ₗ[Fq] Fq := LinearMap.proj s

/-- The value of a sum on one lane, with the public values read at lane `s`. -/
def Lin.val (x : Lin κ Fq) (s : Fin κ) : Fq := (x.terms.map fun t => t.1 * t.2 s).sum + x.held + x.cst s

namespace Lin
variable (s : Fin κ)
theorem val_zero : (0 : Lin κ Fq).val s = 0 := by simp [val]; rfl
theorem val_add (a b : Lin κ Fq) : (a + b).val s = a.val s + b.val s := by
  show ((a.terms ++ b.terms).map _).sum + (a.held + b.held) + (a.cst + b.cst) s = _
  simp only [val, List.map_append, List.sum_append, Pi.add_apply]; ring
theorem val_smul (c : Fq) (a : Lin κ Fq) : (c • a).val s = c * a.val s := by
  show ((a.terms.map fun t => (t.1, c • t.2)).map _).sum + c • a.held + (c • a.cst) s = _
  simp only [val, List.map_map, Function.comp_def, Pi.smul_apply, smul_eq_mul]
  rw [show (fun t : Fq × (Fin κ → Fq) => t.1 * (c * t.2 s)) = fun t => c * (t.1 * t.2 s) from funext fun t => by ring,
    List.sum_map_mul_left]
  ring
theorem val_sub (a b : Lin κ Fq) : (a - b).val s = a.val s - b.val s := by
  show (a + (-1 : Fq) • b).val s = _
  rw [val_add, val_smul]; ring
theorem val_ofPub (c : Fin κ → Fq) : (ofPub c : Lin κ Fq).val s = c s := by simp [val, ofPub]
theorem val_ofHeld (y : Fq) : (ofHeld y : Lin κ Fq).val s = y := by simp [val, ofHeld]
theorem val_total {X : Type} (l : List X) (g : X → Lin κ Fq) : (total (l.map g)).val s = (l.map fun x => (g x).val s).sum := by
  induction l with
  | nil => exact val_zero s
  | cons x l ih =>
    show (g x + total (l.map g)).val s = _
    rw [val_add, ih, List.map_cons, List.sum_cons]
theorem val_ite (c : Prop) [Decidable c] (a b : Lin κ Fq) : (if c then a else b).val s = if c then a.val s else b.val s :=
  apply_ite (fun x => Lin.val x s) c a b
end Lin

theorem val_bitLin (s : Fin κ) (a : Fq) (δ w : Fin κ → Fq) : (bitLin a δ w).val s = w s * 2⁻¹ * δ s * a + w s * 2⁻¹ := by
  simp [Lin.val, bitLin]; ring

theorem val_tritLin (s : Fin κ) (a a2 : Fq) (r w : Fin κ → Fq) :
    (tritLin a a2 r w).val s = a * (w s * (sqrtMinus3 * r s)⁻¹) + a2 * -(w s * (sqrtMinus3 * r s ^ 2)⁻¹) := by
  simp [Lin.val, tritLin]

theorem val_pickedLin (s : Fin κ) (a : BitPlace → Fq) (δ : BitPlace → Fin κ → Fq) (pick : Fin κ → Cand) (b : Fin 23)
    (w : Fin κ → Fq) : (pickedLin a δ pick b w).val s =
      w s * 2⁻¹ * δ ((pick s).bit b) s * a ((pick s).bit b) + w s * 2⁻¹ := by
  have hnd := List.nodup_reverse.2 (List.nodup_dedup ((List.finRange κ).map pick).reverse)
  have hm : pick s ∈ ((List.finRange κ).map pick).reverse.dedup.reverse :=
    List.mem_reverse.2 (List.mem_dedup.2 (List.mem_reverse.2 (List.mem_map.2 ⟨s, List.mem_finRange s, rfl⟩)))
  simp only [Lin.val, pickedLin, List.map_map, Function.comp_def, add_zero, Pi.mul_apply, Pi.inv_apply]
  rw [← List.sum_toFinset _ hnd]
  rw [Finset.sum_eq_single_of_mem (pick s) (List.mem_toFinset.2 hm) fun c _ hc => by
    rw [if_neg (Ne.symm hc), mul_zero]]
  rw [if_pos rfl]
  simp only [Pi.ofNat_apply]; ring

/-! ## Shows on one lane -/

theorem value_prodShow (x y : Fq) : (prodShow x y).value = x * y := by simp [prodShow, Show.value]
theorem value_prodKept (x y r : Fq) : (prodKept x y r).value = x * y - r := by simp [prodKept, Show.value]; ring
theorem value_toShow (s : Fin κ) (x : Lin κ Fq) : (x.toShow (prj s)).value = x.val s := by
  simp only [Show.value, Lin.toShow, Lin.val, List.map_map, Function.comp_def, map_add]; rw [← add_assoc]; rfl
theorem value_keepShow (s : Fin κ) (x : Lin κ Fq) (r : Fq) : (keepShow (prj s) x r).value = x.val s - r := by
  have := value_toShow s x
  simp only [Show.value, keepShow] at this ⊢
  rw [← this]; ring
theorem kept_prj (s : Fin κ) (r : Fq) (o : Fin κ → Fq) : kept (prj s) r o = r + o s := rfl
theorem sumVal_prj (s : Fin κ) (x : Lin κ Fq) (r : Fq) (o : Fin κ → Fq) :
    sumVal (prj s) x r o = if κ = 1 then x.val s else r + o s := by
  unfold sumVal
  split_ifs with h
  · subst h
    have hs : s = ⟨0, by omega⟩ := Subsingleton.elim _ _
    subst hs
    simp only [Lin.eval1, Lin.val, LinearMap.coe_proj, Function.eval, smul_eq_mul]
    congr 2
    exact congrArg List.sum (List.map_congr_left fun t _ => mul_comm _ _)
  · rfl

/-- The value at lane `s` of a show on lanes is the value of its map to lane `s`. -/
theorem value_map_prj (s : Fin κ) (x : Show (Fin κ → Fq)) : (x.map (prj s)).value = x.value s := by
  simp only [Show.value, Show.map, List.map_map, Function.comp_def, Prod.map, LinearMap.coe_proj, Function.eval, Pi.add_apply]
  congr 1
  induction x.pairs with
  | nil => rfl
  | cons p l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply, ih]
end GyreHelped.Engine.Circuit
