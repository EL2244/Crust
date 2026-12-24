import Aggregate.Flat.Proof.Stream
import Aggregate.Flat.Statement.ShortStream

/-! # A short stream of the flat digest is rare: proof

The words of a stream are its 8,211 draws and five spare bits for each pair of words, by a bijection. A short stream has
20 draws at or above the prime, and a union over these sets bounds their number. -/

namespace Aggregate.Flat.Ring
open Finset

instance : NeZero (2 ^ 64 : ℕ) := ⟨by norm_num⟩

/-- Two words, low word first, as five spare bits and three draws. -/
def pairSplit : (Fin 2 → Fin (2 ^ 64)) ≃ Fin 32 × (Fin 3 → Fin (2 ^ 41)) :=
  finFunctionFinEquiv.trans ((finCongr (by norm_num)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finFunctionFinEquiv.symm)))
/-- The words of a stream as its draws and spare bits. -/
def split : Stream ≃ (Fin 8211 → Fin (2 ^ 41)) × (Fin 2737 → Fin 32) :=
  ((Equiv.arrowCongr (finProdFinEquiv (m := 2737) (n := 2)).symm (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
    ((Equiv.arrowCongr (Equiv.refl _) pairSplit).trans ((Equiv.arrowProdEquivProdArrow _ _ _).trans
      ((Equiv.prodComm _ _).trans (Equiv.prodCongr ((Equiv.curry _ _ _).symm.trans
        (Equiv.arrowCongr (finProdFinEquiv (m := 2737) (n := 3)) (Equiv.refl _))) (Equiv.refl _)))))

theorem pairSplit_snd (w : Fin 2 → Fin (2 ^ 64)) (k : Fin 3) :
    ((pairSplit w).2 k).val = ((w 0).val + 2 ^ 64 * (w 1).val) / 2 ^ (41 * k.val) % 2 ^ 41 := by
  simp only [pairSplit, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    finProdFinEquiv_symm_apply, finFunctionFinEquiv_symm_apply_val, Fin.coe_modNat, finCongr_apply, Fin.val_cast,
    finFunctionFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  rw [← pow_mul, mul_comm (w 1).val]
  generalize (w 0).val + 2 ^ 64 * (w 1).val = m
  fin_cases k
  · show m % 2 ^ 123 / 2 ^ 0 % 2 ^ 41 = m / 2 ^ 0 % 2 ^ 41
    rw [pow_zero, Nat.div_one, Nat.div_one, Nat.mod_mod_of_dvd _ (by norm_num)]
  · show m % 2 ^ 123 / 2 ^ 41 % 2 ^ 41 = m / 2 ^ 41 % 2 ^ 41
    rw [show (2 : ℕ) ^ 123 = 2 ^ 41 * 2 ^ 82 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by norm_num)]
  · show m % 2 ^ 123 / 2 ^ 82 % 2 ^ 41 = m / 2 ^ 82 % 2 ^ 41
    rw [show (2 : ℕ) ^ 123 = 2 ^ 82 * 2 ^ 41 by norm_num, Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem split_fst (x : Stream) (i : Fin 8211) : (split x).1 i =
    (pairSplit fun c => x (finProdFinEquiv (((finProdFinEquiv (m := 2737) (n := 3)).symm i).1, c))).2
      ((finProdFinEquiv (m := 2737) (n := 3)).symm i).2 := rfl

theorem split_draws (x : Stream) (i : Fin 8211) : ((split x).1 i).val = (draws x).getD i 0 := by
  rw [split_fst, pairSplit_snd, draws, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [finProdFinEquiv_symm_apply, Fin.coe_modNat, pairAt, dif_pos i.isLt, Option.getD_some]
  have e (c : Fin 2) : finProdFinEquiv (Fin.divNat (m := 2737) (n := 3) i, c) = ⟨2 * (i.val / 3) + c.val, by omega⟩ :=
    Fin.ext (by simp only [finProdFinEquiv_apply_val, Fin.coe_divNat]; ring)
  rw [e 0, e 1]
  rfl

theorem length_filter_ofFn {n : ℕ} (f : Fin n → ℕ) (b : ℕ) :
    ((List.ofFn f).filter (· < b)).length = #(univ.filter fun i => f i < b) := by
  rw [card_def, filter_val, ← Multiset.coe_card, ← Multiset.filter_coe, ← Fin.univ_val_map, Multiset.filter_map,
    Multiset.card_map]
  rfl

/-- Lists of draws below M with at least k draws at or above b are few. -/
theorem few_kept {n M b k : ℕ} (s : Finset (Fin n → Fin M))
    (hs : ∀ d ∈ s, ((List.ofFn fun i => (d i).val).filter (· < b)).length + k ≤ n) :
    #s ≤ n.choose k * ((M - b) ^ k * M ^ (n - k)) := by
  let bad : Finset (Fin M) := univ.filter fun v => b ≤ v.val
  have hbad : #bad = M - b := by
    have : bad.map Fin.valEmbedding = Ico b M := by
      ext v
      simp only [bad, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
      exact ⟨fun ⟨w, h, e⟩ => e ▸ ⟨h, w.isLt⟩, fun h => ⟨⟨v, h.2⟩, h.1, rfl⟩⟩
    rw [← card_map, this, Nat.card_Ico]
  have sub : s ⊆ (powersetCard k univ).biUnion fun T => Fintype.piFinset fun i => if i ∈ T then bad else univ := by
    intro d hd
    have h := hs d hd
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => (d i).val < b
    rw [length_filter_ofFn] at h
    rw [card_univ, Fintype.card_fin] at hc
    obtain ⟨T, hT, hk⟩ := exists_subset_card_eq (s := univ.filter fun i => ¬ (d i).val < b) (n := k) (by omega)
    refine mem_biUnion.2 ⟨T, mem_powersetCard.2 ⟨subset_univ _, hk⟩, Fintype.mem_piFinset.2 fun i => ?_⟩
    split_ifs with hi
    · exact mem_filter.2 ⟨mem_univ _, not_lt.1 (mem_filter.1 (hT hi)).2⟩
    · exact mem_univ _
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun T hT => le_of_eq ?_).trans_eq
    (by rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul])))
  have hk := (mem_powersetCard.1 hT).2
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (· ∈ T)
  rw [filter_mem_eq_inter, univ_inter, hk, card_univ, Fintype.card_fin] at hc
  simp only [Fintype.card_piFinset, apply_ite card, hbad, card_univ, Fintype.card_fin, prod_ite, prod_const]
  rw [filter_mem_eq_inter, univ_inter, hk, show #(univ.filter fun i => i ∉ T) = n - k by omega]

theorem card_le_of_fst {α β γ : Type} [Fintype γ] [DecidableEq β] (e : α ≃ β × γ) (s : Finset α) :
    #s ≤ #(s.image fun x => (e x).1) * Fintype.card γ := by
  rw [← card_univ, ← card_product]
  exact card_le_card_of_injOn e (fun x hx => mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ hx, mem_univ _⟩))
    e.injective.injOn

theorem numbers : (8211 : ℕ).descFactorial 20 / (20 : ℕ).factorial * ((2 ^ 41 - p) ^ 20 * (2 ^ 41) ^ (8211 - 20)) *
    32 ^ 2737 * 2 ^ 214 ≤ (2 ^ 64) ^ 5474 := by decide +kernel

theorem draws_eq (x : Stream) : draws x = List.ofFn fun i => ((split x).1 i).val :=
  List.ext_getElem (by rw [length_draws, List.length_ofFn]) fun i h1 _ => by
    rw [List.getElem_ofFn, split_draws, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]

theorem short_of_none {x : Stream} (h : (read x).isNone) : (kept x).length < 8192 := by
  by_contra c
  rw [read, if_neg c] at h
  exact Bool.false_ne_true h

theorem count (s : Finset Stream) (hs : ∀ x ∈ s, (read x).isNone) : #s * 2 ^ 214 ≤ Fintype.card Stream := by
  have h1 := card_le_of_fst split s
  have h2 := few_kept (b := p) (k := 20) (s.image fun x => (split x).1) fun d hd => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    have := short_of_none (hs x hx)
    rw [kept, draws_eq] at this
    omega
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
  rw [Nat.choose_eq_descFactorial_div_factorial] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_right _ h2))).trans numbers

theorem short : ShortStmt := by
  obtain ⟨s, hs⟩ : ∃ s : Finset Stream, ∀ x, (read x).isNone = true ↔ x ∈ s :=
    ⟨(Set.toFinite {x | (read x).isNone = true}).toFinset, fun x => by rw [Set.Finite.mem_toFinset]; rfl⟩
  exact Digest.chance_map s _ hs (count s fun x hx => (hs x).2 hx)

theorem known : KnownStmt := fun x h0 h1 => by
  have g (j : ℕ) (hj : j < 3) := getD_draws x 0 j (by omega) hj
  have e : pairAt x 0 (by omega) = 0xe9ccd1cfc4bff627 + 2 ^ 64 * 0xb84081ef6bac1a2c := by
    have a : (x ⟨2 * 0, by omega⟩).val = 0xe9ccd1cfc4bff627 := h0
    have b : (x ⟨2 * 0 + 1, by omega⟩).val = 0xb84081ef6bac1a2c := h1
    rw [pairAt, a, b]
  have l := length_draws x
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega)
  rw [e] at g0 g1 g2
  rw [kept]
  match hd : draws x, l with
  | a :: b :: c :: t, _ =>
    rw [hd] at g0 g1 g2
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.mul_zero, Nat.zero_add] at g0 g1 g2
    norm_num at g0 g1 g2
    subst g0 g1 g2
    rw [List.filter_cons_of_pos (by decide), List.filter_cons_of_pos (by decide), List.filter_cons_of_pos (by decide)]
    rfl

end Aggregate.Flat.Ring
