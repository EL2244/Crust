import Moulin.Engine.Ring
import MoulinUnaided.Proof.Box.CalmBatchTry
import MoulinUnaided.Proof.Box.WitNum
open Common
noncomputable section
namespace Moulin.Proof.Wit
open Classical Finset Function MoulinUnaided.Box MoulinUnaided.Box.Calm MoulinUnaided.Box.Wit
open Shared.Games
open Common (fixed)
variable {G : Setup}

def Sgn (x : Fq) : Prop := x = 1 ∨ x = -1
theorem Sgn.mul {x y : Fq} (h : Sgn x) (h' : Sgn y) : Sgn (x * y) := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Sgn]
theorem sgn_if (p : Prop) [Decidable p] : Sgn (if p then 1 else -1) := by split_ifs <;> simp [Sgn]
theorem mono (g : ZMod 512) : ∃ k₀ ε, Sgn ε ∧ (fun k : Fin 256 =>
    (((if g.val = k then 1 else if g.val = k + 256 then -1 else 0 : ℤ) : Fq))) = Pi.single k₀ ε := by
  have := ZMod.val_lt g
  refine ⟨⟨g.val % 256, by omega⟩, if g.val < 256 then 1 else -1, sgn_if _, funext fun k => ?_⟩
  have := k.2
  simp only [Pi.single_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem rot_one (g : ZMod 512) (i) : Sgn (rot g (fun _ => 1 : Vec 6 Fq) i) := by
  obtain ⟨k₀, ε, h, e⟩ := mono g
  rw [rot, scale, e, ringMul, sum_eq_single (i.modNat - k₀) (fun b _ ne => by
    rw [Pi.single_eq_of_ne fun e => ne (by rw [← e, sub_sub_cancel])]; simp) (by simp), sub_sub_cancel, Pi.single_eq_same, mul_one]
  split_ifs
  exacts [h, by simpa using h.mul (.inr rfl)]
theorem rot_unit (g : ZMod 512) (j : Fin 5) : ∃ k₀ ε, Sgn ε ∧
    rot g (Pi.single (finProdFinEquiv (j, 0)) 1 : Vec 5 Fq) = Pi.single (finProdFinEquiv (j, k₀)) ε := by
  obtain ⟨k₀, ε, h, e⟩ := mono g
  refine ⟨k₀, ε, h, funext fun i => ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  have d : (finProdFinEquiv (a, b)).divNat = a ∧ (finProdFinEquiv (a, b)).modNat = b :=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply (a, b))
  rw [rot, scale, e, ringMul, d.1, d.2, sum_eq_single 0 (fun c _ ne => by simp [ne]) (by simp)]
  by_cases c : a = j <;> simp [Pi.single_apply, c]
theorem ones_unit (j k₀) {ε} (h : Sgn ε) (c) : Sgn (ones.app (Pi.single (finProdFinEquiv (j, k₀)) ε) c) := by
  rw [Mat.app, sum_eq_single j (fun a _ ne => by simp [ringMul, ne]) (by simp), ringMul,
    sum_eq_single k₀ (fun a _ ne => by simp [ne]) (by simp), Pi.single_eq_same]
  exact (sgn_if _).mul h
theorem image_one : Common.image ones key1 = fun _ => 1 := funext fun c => by
  simp only [Common.image, Pi.add_apply, Mat.app, ones, show modq key1.1 = fun i => (key1.1 i : Fq) from rfl, ring_one, sum_ite_eq',
    mem_univ, if_true]
  simp [key1, modq]
theorem enc_neg (w : Vec 6 Fq) : enc' 14 w + enc' 14 (-w) = 0 := funext fun i => by
  have h := ZMod.val_lt (w i)
  show ((_ : ℕ) : ZMod (2 ^ 14)) + ((_ : ℕ) : ZMod (2 ^ 14)) = 0
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, Pi.neg_apply, ZMod.neg_val]
  split_ifs with e
  · simp [e, q]
  · have : (w i).val ≠ 0 := (ZMod.val_eq_zero _).not.2 e
    simp only [q] at h ⊢
    generalize (w i).val = x at *
    rw [show (2 ^ (14 + 1) * x + 8380417) / (2 * 8380417) + (2 ^ (14 + 1) * (8380417 - x) + 8380417) / (2 * 8380417) = 2 ^ 14 by omega]
theorem enc_sgn {w : Vec 6 Fq} (h : ∀ i, Sgn (w i)) : enc' 14 w = 0 := funext fun i => by
  rcases h i with e | e <;> rw [enc', e, Pi.zero_apply] <;> decide +kernel
theorem residue_neg (r : Row) (x : Both Fp) : residue r (-x) 0 = -residue r x 0 := by
  have e (a : Fp) : (-a).valMinAbs = -a.valMinAbs := ZMod.valMinAbs_neg_of_ne_half (by show _ ≠ 16476570255361; omega)
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
    simp only [residue, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Int.cast_zero,
      sub_zero, mul_neg, e]
attribute [local irreducible] answered coverOn digitLine testLine cellLine phi Accepts
theorem fifth {P : Finset (Party G)} {y : Party G → Attempt Fp} {tie row m x gn gr mw n} (S : SharedTry P y tie row m x gn gr mw n)
    {k : Pair} {d : KeyVec Fp} {dw W gv z pick c} {t : Party G → Ready} {ks : Party G → Vec 5 Fq} (ne : P.Nonempty) (hP : #P ≤ 128)
    (hd : m + d = plain row k) (ht : ∀ j, (t j).rows = y j) (sum : Summed P row d dw t ks pick W gv z) (pk : pick W = some c)
    (acc : Accepts row ((logRatio row x k c : ℤ) + gn + gr) gr)
    (hr : ∃ n : ℕ, row.sc2 = n * row.sc1 := by exact Class.divides _) :
    (fun i => ((z i).val : Fq)) = ∑ j ∈ P, (t j).y1 + scale c (∑ j ∈ P, ks j) := by
  have two (g) : W g = elem (unflat dw g + mw g) := (sum.two g).trans (by simp only [ht]; exact (S.two ne dw g).1)
  obtain ⟨g1, g2⟩ := S.three ne hd c hr
  have three := (sum.three _ pk).trans (by simp only [ht]; exact g1)
  have four : ∑ l ∈ P, fourth row (gating row d dw W (t l) c) gv = -n.2.2.2.2 := by
    simp only [fourth, gating, three, two, ht, sum_sub_distrib, sum_add_distrib, Waves.vals_inF3]
    rw [sum_comm, sum_eq_zero fun g _ => (S.two ne dw g).2, g2, S.accepts acc, S.veils, add_zero, add_zero, zero_sub]
  rw [sum.five _ pk, four, sum_add_distrib]
  simp only [ht]
  rw [S.covered, add_zero, Calm.sum_answered hP]
end Moulin.Proof.Wit
