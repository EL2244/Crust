import MoulinMajority.Model.CheckField
open Moulin
noncomputable section
namespace MoulinMajority.Check
open Classical Finset Polynomial

theorem card_F4 : Fintype.card Kp = P ^ 8 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr coords.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]
abbrev root4 : Kp := AdjoinRoot.root _
theorem elem4_eq (a : Fin 8 → Fp) : ofCoords a = ∑ l, a l • root4 ^ l.val := by
  rw [show ofCoords a = basisKp.equivFun.symm a from rfl, Module.Basis.equivFun_symm_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [basisKp, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl
end MoulinMajority.Check
