import Ml87.Common.Regularity.Proof.MeanAdj
import Ml87.Common.Regularity.Proof.MeanBlocks
-- A copy of `Common.Regularity.Proof.Mean` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The mean of the bound over a uniform matrix -/

noncomputable section
namespace Common.Regularity
open Classical Finset _root_.Common.Regularity.Ring
open scoped BigOperators
attribute [local irreducible] ideal slots

namespace Slots

theorem prod_flat {n : ℕ} (psi : Fq → ℝ) (v : Vec n Fq) : ∏ k, psi (v k) = ∏ j, ∏ e, psi (elt v j e) := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  rfl

/-- A vector of ring elements, element by element. -/
def eltE {n : ℕ} : Vec n Fq ≃ (Fin n → Fin 256 → Fq) where
  toFun v j := elt v j
  invFun w c := w c.divNat c.modNat
  left_inv v := by funext c; simp only [elt, pair_div_mod]
  right_inv w := by funext j e; simp only [elt, divNat_pair, modNat_pair]

/-- A sum of products over vectors with parts in T, when one vector whose product is 1 is left out. -/
theorem sum_parts_le {V X : Type} {n : ℕ} (e : V ≃ (Fin n → X)) (T : Finset X) {Φ : X → ℝ} (hΦ : ∀ x, 0 ≤ Φ x)
    (U : Finset V) {o : V} (ho : o ∉ U) (hoT : ∀ r, e o r ∈ T) (hT : ∀ v ∈ U, ∀ r, e v r ∈ T)
    (h1 : ∏ r, Φ (e o r) = 1) :
    ∑ v ∈ U, ∏ r, Φ (e v r) ≤ (∑ x ∈ T, Φ x) ^ n - 1 := by
  rw [le_sub_iff_add_le', ← h1, ← sum_insert (f := fun v => ∏ r, Φ (e v r)) ho, sum_pow',
    ← sum_image (f := fun u : Fin n → X => ∏ r, Φ (u r)) e.injective.injOn]
  refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun u _ _ => prod_nonneg fun r _ => hΦ _
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
  exact Fintype.mem_piFinset.2 ((mem_insert.1 hv).elim (fun h => h ▸ hoT) (hT v))

theorem slots_nonempty {v : Vec 8 Fq} (hv : v ≠ 0) : (slots v).Nonempty := by
  by_contra h
  refine hv (ext_ev fun j i => ?_)
  have := not_exists.1 (mt mem_slots.2 fun hi : i ∈ slots v => h ⟨i, hi⟩) j
  exact (not_not.1 this).trans (ev_zero _).symm

theorem total_nonneg {psi : Fq → ℝ} (hs : Shape psi) (J : Finset (Fin 256)) : 0 ≤ total psi J :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => (hs.2 _).1

theorem sum_slots_le {psi : Fq → ℝ} (hs : Shape psi) (J : Finset (Fin 256)) (U : Finset (Vec 8 Fq))
    (hU : ∀ v ∈ U, v ≠ 0 ∧ slots v = J) : ∑ v ∈ U, ∏ k, psi (v k) ≤ total psi J ^ 8 - 1 := by
  simp only [prod_flat psi]
  refine sum_parts_le eltE (ideal J) (Φ := fun x => ∏ e, psi (x e)) (fun x => prod_nonneg fun _ _ => (hs.2 _).1) U
    (o := 0) (fun h => (hU 0 h).1 rfl) (fun _ => Slots.zero_mem J) (fun v hv r => mem_ideal.2 fun i hi => ?_)
    (prod_eq_one fun r _ => prod_eq_one fun _ _ => hs.1)
  rw [← (hU v hv).2] at hi
  exact not_not.1 (not_exists.1 (mt mem_slots.2 hi) r)

theorem expect_adj (psi : Fq → ℝ) (v : Vec 8 Fq) :
    𝔼 A, ∏ i, psi (adj A v i) = (total psi (slots v) / q ^ #(slots v)) ^ 7 := by
  simp only [prod_flat psi]
  rw [adjMean v fun x => ∏ e, psi (x e), expect_eq_sum_div_card, idealCard, Nat.cast_pow, total]

end Slots
open Slots

end Common.Regularity
