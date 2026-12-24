import MoulinMajority.Proof.AlgVals
import MoulinHelped.Model.MacField
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.MacField
open Classical Finset Polynomial
open Common (q Fq)
open Moulin.Engine (nth)

theorem card_F4 : Fintype.card K = P ^ 4 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr coords.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]
abbrev root4 : K := AdjoinRoot.root _
theorem elem4_eq (a : Fin 4 → Fp) : ofCoords a = ∑ l, a l • root4 ^ l.val := by
  rw [show ofCoords a = basisK.equivFun.symm a from rfl, Module.Basis.equivFun_symm_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [basisK, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl
theorem card_F8 : Fintype.card Kq = q ^ 8 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr coordsq.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]
theorem wide_narrow (x : K × Kq) : wide (narrow x) = x := by
  simp only [wide, narrow, nth_fin]
  exact Prod.ext (coords.symm_apply_apply x.1) (coordsq.symm_apply_apply x.2)
theorem narrow_wide (v : Vals) : narrow (wide v) = cut (4, 8) v := by
  funext i
  simp only [narrow, wide, cut, ofCoords, LinearEquiv.apply_symm_apply, nth_eq]
  ext <;> simp only [dite_eq_ite]
def wideAdd : Vals →+ K × Kq where
  toFun := wide
  map_zero' := by simp only [wide]; exact Prod.ext (map_zero ofCoords) (map_zero coordsq.symm)
  map_add' v w := Prod.ext (map_add ofCoords (fun c : Fin 4 => (v c).1) (fun c : Fin 4 => (w c).1))
    (map_add coordsq.symm (fun c : Fin 8 => (v c).2) (fun c : Fin 8 => (w c).2))
theorem wide_add (v w : Vals) : wide (v + w) = wide v + wide w := wideAdd.map_add v w
theorem wide_sub (v w : Vals) : wide (v - w) = wide v - wide w := wideAdd.map_sub v w
theorem wide_smul (c : Twin) (v : Vals) : wide (c • v) = (c.1 • (wide v).1, c.2 • (wide v).2) :=
  Prod.ext (map_smul ofCoords c.1 (fun k : Fin 4 => (v k).1)) (map_smul coordsq.symm c.2 (fun k : Fin 8 => (v k).2))
def narrowAdd : K × Kq →+ Vals where
  toFun := narrow
  map_zero' := by funext i; simp [narrow, nth_eq]
  map_add' x y := by funext i; simp only [narrow, Prod.fst_add, Prod.snd_add, map_add, nth_eq, Pi.add_apply]; ext <;> split_ifs <;> simp
theorem narrow_add (x y : K × Kq) : narrow (x + y) = narrow x + narrow y := narrowAdd.map_add x y
theorem narrow_smul (c : Twin) (x : K × Kq) : narrow (c.1 • x.1, c.2 • x.2) = c • narrow x := by
  funext i; simp only [narrow, map_smul, nth_eq, Pi.smul_apply]; ext <;> split_ifs <;> simp
theorem cut_narrow {n : ℕ × ℕ} (h1 : 4 ≤ n.1) (h2 : 8 ≤ n.2) (x : K × Kq) : cut n (narrow x) = narrow x := by
  funext i; simp only [cut, narrow, nth_eq]; ext <;> split_ifs <;> first | rfl | omega
theorem wide_cut {n : ℕ × ℕ} (h1 : 4 ≤ n.1) (h2 : 8 ≤ n.2) (v : Vals) : wide (cut n v) = wide v := by
  have e : ((min (4, 8).1 n.1, min (4, 8).2 n.2) : ℕ × ℕ) = (4, 8) := by simp [h1, h2]
  rw [← wide_narrow (wide (cut n v)), narrow_wide, cut_cut, e, ← narrow_wide, wide_narrow]
end MoulinHelped.MacField
