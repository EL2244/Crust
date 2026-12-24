import Moulin.Model.Functions
import Moulin.Proof.Window.GateNumA1
import Moulin.Proof.Window.GateY0
open Common
noncomputable section
namespace Moulin.Proof.Test
open Finset Shared.Games
open Moulin.Proof.Window

def splitLast (X : Type) : (Fin 12 → X) ≃ (Fin 11 → X) × X where
  toFun U := (fun i => U i.castSucc, U (Fin.last 11))
  invFun p := Fin.snoc (α := fun _ => X) p.1 p.2
  left_inv U := Fin.snoc_init_self (α := fun _ => X) U
  right_inv p := by simp only [Fin.snoc_castSucc, Fin.snoc_last]

def packBits : (Fin (4 * 31) → Bool) ≃ (Fin 4 → Fin (2 ^ 31)) :=
  ((finProdFinEquiv.symm.arrowCongr finTwoEquiv.symm).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight fun _ => finFunctionFinEquiv)

theorem packBits_val (b : Fin (4 * 31) → Bool) (a : Fin 4) :
    (packBits b a).val = ∑ t : Fin 31, 2 ^ t.val * (b (finProdFinEquiv (a, t))).toNat := by
  refine (finFunctionFinEquiv_apply _).trans (sum_congr rfl fun t _ => ?_)
  change (finTwoEquiv.symm (b (finProdFinEquiv (a, t)))).val * 2 ^ t.val = _
  rw [mul_comm]
  cases b (finProdFinEquiv (a, t)) <;> rfl

theorem sum_packBits (b : Fin (4 * 31) → Bool) : ∑ a, (packBits b a).val = ∑ j, 2 ^ (j.val % 31) * (b j).toNat := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => (packBits_val b a).trans (sum_congr rfl fun t _ => ?_)
  have : (finProdFinEquiv (a, t)).val % 31 = t.val := by
    have := t.isLt
    simp only [finProdFinEquiv_apply_val]
    omega
  rw [this]

def coinEquiv : Coin ≃ Coins := ((splitLast _).prodCongr packBits).trans (Equiv.prodAssoc _ _ _)

theorem gn_eq {τ : Ty} (P : Par τ) (hd : P.cdig = NumA.cv) (ht : P.ctop = (14379542418763, 2514429550063)) (u : Coin) :
    P.y0Of (coinEquiv u) = (u.gn : ℤ) := by
  have hn : nOf (packBits u.2) = ((∑ j : Fin 124, 2 ^ (j.val % 31) * (u.2 j).toNat : ℕ) : ℤ) := by
    rw [nOf, ← Nat.cast_sum]
    exact congrArg _ (sum_packBits u.2)
  have hth (i : Fin 11) : th (i.castLE (by decide)) = NumA.cv i := by fin_cases i <;> rfl
  change 2 ^ 31 * P.eOf (fun i => u.1 i.castSucc) (u.1 (Fin.last 11)) + nOf (packBits u.2) = _
  rw [hn]
  have low : ((∑ i : Fin 11, 2 ^ (31 + i.val) * (if (u.1 i.castSucc).val < th (i.castLE (by decide)) then 1 else 0) : ℕ) : ℤ) =
      2 ^ 31 * ∑ i : Fin 11, (2 : ℤ) ^ i.val * P.digOf (fun i => u.1 i.castSucc) i := by
    rw [Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Par.digOf, hd, hth, pow_add]
    split_ifs <;> simp
  have top : ((2 ^ 42 * ((if (u.1 11).val < th 11 then 1 else 0) + (if (u.1 11).val < th 12 then 1 else 0)) : ℕ) : ℤ) =
      2 ^ 31 * (2 ^ 11 * P.topOf (u.1 (Fin.last 11))) := by
    rw [Par.topOf, ht]
    change ((2 ^ 42 * ((if (u.1 (Fin.last 11)).val < 14379542418763 then 1 else 0) +
      (if (u.1 (Fin.last 11)).val < 2514429550063 then 1 else 0)) : ℕ) : ℤ) = _
    split_ifs <;> norm_num
  rw [Par.eOf, mul_add, ← low, ← top, ← Nat.cast_add, ← Nat.cast_add]
  rfl

theorem map_unif_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (unif α).map e = unif β := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y) fun x hx => if_neg fun h => hx (by rw [h, e.symm_apply_apply]),
    if_pos (e.apply_symm_apply y).symm, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem y0law_coin {τ : Ty} (P : Par τ) (hd : P.cdig = NumA.cv) (ht : P.ctop = (14379542418763, 2514429550063)) :
    P.y0law = (unif Coin).map fun u => (u.gn : ℤ) := by
  rw [y0law_eq, ← funext (gn_eq P hd ht)]
  exact (congrArg (PMF.map P.y0Of) (map_unif_equiv coinEquiv)).symm.trans (PMF.map_comp _ _ _)

end Moulin.Proof.Test
