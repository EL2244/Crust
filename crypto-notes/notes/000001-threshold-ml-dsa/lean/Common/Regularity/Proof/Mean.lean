import Common.Regularity.Proof.MeanAdj
import Common.Regularity.Proof.MeanBlocks

/-! # The mean of the bound over a uniform matrix

The nonzero vectors v are grouped by the set J of roots at which they do not vanish, and the sets J by their size. -/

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

theorem slots_nonempty {v : Vec 6 Fq} (hv : v ≠ 0) : (slots v).Nonempty := by
  by_contra h
  refine hv (ext_ev fun j i => ?_)
  have := not_exists.1 (mt mem_slots.2 fun hi : i ∈ slots v => h ⟨i, hi⟩) j
  exact (not_not.1 this).trans (ev_zero _).symm

theorem total_nonneg {psi : Fq → ℝ} (hs : Shape psi) (J : Finset (Fin 256)) : 0 ≤ total psi J :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => (hs.2 _).1

theorem sum_slots_le {psi : Fq → ℝ} (hs : Shape psi) (J : Finset (Fin 256)) (U : Finset (Vec 6 Fq))
    (hU : ∀ v ∈ U, v ≠ 0 ∧ slots v = J) : ∑ v ∈ U, ∏ k, psi (v k) ≤ total psi J ^ 6 - 1 := by
  simp only [prod_flat psi]
  refine sum_parts_le eltE (ideal J) (Φ := fun x => ∏ e, psi (x e)) (fun x => prod_nonneg fun _ _ => (hs.2 _).1) U
    (o := 0) (fun h => (hU 0 h).1 rfl) (fun _ => Slots.zero_mem J) (fun v hv r => mem_ideal.2 fun i hi => ?_)
    (prod_eq_one fun r _ => prod_eq_one fun _ _ => hs.1)
  rw [← (hU v hv).2] at hi
  exact not_not.1 (not_exists.1 (mt mem_slots.2 hi) r)

theorem expect_adj (psi : Fq → ℝ) (v : Vec 6 Fq) :
    𝔼 A, ∏ i, psi (adj A v i) = (total psi (slots v) / q ^ #(slots v)) ^ 5 := by
  simp only [prod_flat psi]
  rw [adjMean v fun x => ∏ e, psi (x e), expect_eq_sum_div_card, idealCard, Nat.cast_pow, total]

/-- The bound on the vectors that live in one set of s roots. -/
def term (psiY psiW : Fq → ℝ) (δ : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0 else if s = 1 then (power psiY 256 / q) ^ 5 * ((1 + q * δ ^ 128) ^ 6 - 1)
  else (power psiY (256 / s) ^ 5 * power psiW (256 / s) ^ 6 / q ^ 5) ^ s

theorem group_le {psiY psiW : Fq → ℝ} {δ : ℝ} (hY : Shape psiY) (hW : Shape psiW)
    (hδ : ∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psiW x ≤ δ) (J : Finset (Fin 256)) (U : Finset (Vec 6 Fq))
    (hU : ∀ v ∈ U, v ≠ 0 ∧ slots v = J) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 5 ≤ term psiY psiW δ #J := by
  have hq : (0 : ℝ) < q := by norm_num [q]
  have tY := total_nonneg hY J
  have tW := total_nonneg hW J
  have h0 : 0 ≤ ∑ v ∈ U, ∏ k, psiW (v k) := sum_nonneg fun _ _ => prod_nonneg fun _ _ => (hW.2 _).1
  have h1 := sum_slots_le hW J U hU
  rw [sum_congr rfl fun v hv => by rw [(hU v hv).2], ← sum_mul, mul_comm, term]
  generalize ∑ v ∈ U, ∏ k, psiW (v k) = S at h0 h1 ⊢
  split_ifs with c0 c1
  · obtain rfl := card_eq_zero.1 c0
    have := blocks psiW ∅ 1 hW one_pos (by simp)
    rw [card_empty, pow_zero] at this
    have h2 : total psiW ∅ ^ 6 ≤ 1 := pow_le_one₀ tW this
    rw [show S = 0 by linarith, mul_zero]
  · obtain ⟨i, rfl⟩ := card_eq_one.1 c1
    have bY := blocks psiY {i} 256 hY (by norm_num) (by simp)
    have bW := oneSlot psiW δ i hW hδ
    rw [card_singleton, pow_one] at bY ⊢
    have h2 : S ≤ (1 + q * δ ^ 128) ^ 6 - 1 := h1.trans (sub_le_sub_right (pow_le_pow_left₀ tW bW 6) 1)
    exact mul_le_mul (pow_le_pow_left₀ (div_nonneg tY hq.le) (div_le_div_of_nonneg_right bY hq.le) 5) h2 h0
      (pow_nonneg (div_nonneg (tY.trans bY) hq.le) 5)
  · have hs : #J ≤ 256 := (card_le_univ J).trans_eq (Fintype.card_fin 256)
    have hm : 0 < 256 / #J := Nat.div_pos hs (Nat.pos_of_ne_zero c0)
    have bY := blocks psiY J _ hY hm (Nat.div_mul_le_self _ _)
    have bW := blocks psiW J _ hW hm (Nat.div_mul_le_self _ _)
    have h2 : S ≤ (power psiW (256 / #J) ^ #J) ^ 6 := h1.trans ((sub_le_self _ zero_le_one).trans
      (pow_le_pow_left₀ tW bW 6))
    have hq' : (0 : ℝ) ≤ q ^ #J := pow_nonneg hq.le _
    refine (mul_le_mul (pow_le_pow_left₀ (div_nonneg tY hq') (div_le_div_of_nonneg_right bY hq') 5) h2 h0
      (pow_nonneg (div_nonneg (tY.trans bY) hq') 5)).trans_eq ?_
    generalize (q : ℝ) = Q
    simp only [div_pow, mul_pow, ← pow_mul, mul_comm #J]
    ring

theorem sum_by_size {ι : Type} [Fintype ι] {n : ℕ} (hn : Fintype.card ι = n + 1) (f : ℕ → ℝ) :
    ∑ J ∈ (univ : Finset ι).powerset, f #J = f 0 + (n + 1 : ℕ) * f 1 + ∑ s ∈ Icc 2 (n + 1), (n + 1).choose s * f s := by
  rw [sum_powerset_apply_card, card_univ, hn, ← sum_range_add_sum_Ico _ (show 2 ≤ n + 1 + 1 by omega),
    show Ico 2 (n + 1 + 1) = Icc 2 (n + 1) from by ext s; simp only [mem_Ico, mem_Icc]; omega]
  simp [sum_range_succ]

theorem sum_le_terms {psiY psiW : Fq → ℝ} {δ : ℝ} (hY : Shape psiY) (hW : Shape psiW)
    (hδ : ∀ x : Fq, 2047 ≤ x.valMinAbs.natAbs → psiW x ≤ δ) (U : Finset (Vec 6 Fq)) (hU : ∀ v ∈ U, v ≠ 0) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 5 ≤
      ∑ J ∈ (univ : Finset (Fin 256)).powerset, term psiY psiW δ #J := by
  rw [← sum_fiberwise_of_maps_to (g := slots) fun v _ => mem_powerset.2 (subset_univ (slots v))]
  exact sum_le_sum fun J _ => group_le hY hW hδ J _ fun v hv => ⟨hU v (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩

end Slots
open Slots

theorem mean : Mean := by
  intro psiY psiW δ hY hW hδ
  simp only [bound]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_adj]
  refine (sum_le_terms hY hW hδ _ fun _ => ne_of_mem_erase).trans_eq ?_
  rw [sum_by_size (n := 255) (Fintype.card_fin 256)]
  simp only [term, if_true, one_ne_zero, if_false, zero_add, mul_assoc]
  refine congrArg₂ (· + ·) (by norm_num) (sum_congr rfl fun s hs => ?_)
  have := (mem_Icc.1 hs).1
  rw [if_neg (by omega), if_neg (by omega)]

end Common.Regularity
