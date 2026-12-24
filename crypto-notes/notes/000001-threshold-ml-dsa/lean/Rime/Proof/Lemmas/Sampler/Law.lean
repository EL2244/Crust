import Rime.Proof.Lemmas.Sampler.Stmt

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler

set_option linter.constructorNameAsVariable false

def magU (B : Blk) (i u : ℕ) : ℕ := magOf B i (u / 2 ^ 60) (u % 2 ^ 60)

lemma val1_eq_iff (B : Blk) (i : ℕ) (s : Bool) (u : ℕ) (lad : ℕ → Bool) (y : ℤ) :
    val1 B i s u lad = y ↔ ladSum B.m lad - half B.m =
      y - 2 ^ B.m.length * (magU B i u : ℤ) * (1 - 2 * (if s then 1 else 0)) := by
  unfold val1 magU
  constructor <;> intro h <;> linarith

lemma count_lad (B : Blk) (i : ℕ) (s : Bool) (u : ℕ) (y : ℤ) :
    ((univ : Finset (Fin B.m.sum → Bool)).filter fun f => val1 B i s u (extB f) = y).card =
      ladCount B.m (y - 2 ^ B.m.length * (magU B i u : ℤ) * (1 - 2 * (if s then 1 else 0))) := by
  unfold ladCount
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and]
  exact val1_eq_iff B i s u (extB f) y

lemma valCount_eq (B : Blk) (y : ℤ) :
    valCount B y = ∑ i : Fin 256, ∑ u : Fin (2 ^ 96),
      (ladCount B.m (y - 2 ^ B.m.length * (magU B i u : ℤ)) +
        ladCount B.m (y + 2 ^ B.m.length * (magU B i u : ℤ))) := by
  unfold valCount
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  have key : ∀ s : Bool, (∑ f : Fin B.m.sum → Bool,
      (if val1 B (i : ℕ) s (u : ℕ) (extB f) = y then 1 else 0)) =
      ladCount B.m (y - 2 ^ B.m.length * (magU B i u : ℤ) * (1 - 2 * (if s then 1 else 0))) := by
    intro s
    rw [← count_lad, card_filter]
  rw [key true, key false]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [add_comm]
  congr 2 <;> ring

lemma sum_mag (B : Blk) (hal : ∀ i < 256, B.al.getD i 0 < 256) (G : ℕ → ℕ) :
    ∑ i : Fin 256, ∑ u : Fin (2 ^ 96), G (magU B i u) =
      ∑ k ∈ range 256, (((range 256 ×ˢ range (2 ^ 96)).filter fun p =>
        magOf B p.1 (p.2 / 2 ^ 60) (p.2 % 2 ^ 60) = k).card) * G k := by
  have h1 : ∑ i : Fin 256, ∑ u : Fin (2 ^ 96), G (magU B i u) =
      ∑ p ∈ range 256 ×ˢ range (2 ^ 96), G (magU B p.1 p.2) := by
    rw [sum_product]
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ u : Fin (2 ^ 96), G (magU B i u))]
    refine sum_congr rfl fun i _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun u => G (magU B i u)) _
  rw [h1]
  have hmap : ∀ p ∈ range 256 ×ˢ range (2 ^ 96), magU B p.1 p.2 ∈ range 256 := by
    intro p hp
    rw [mem_product, mem_range, mem_range] at hp
    rw [mem_range]
    unfold magU magOf
    split_ifs
    · exact hp.1
    · exact hal _ hp.1
  rw [← sum_fiberwise_of_maps_to' hmap]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_const, smul_eq_mul]
  rfl

theorem value_law (B : Blk) (n : List ℤ) (h : MagLaw B n) (hal : ∀ i < 256, B.al.getD i 0 < 256) :
    ValueLaw B n := by
  intro y
  rw [valCount_eq, sum_mag B hal (fun k => ladCount B.m (y - 2 ^ B.m.length * (k : ℤ)) +
    ladCount B.m (y + 2 ^ B.m.length * (k : ℤ)))]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add]
  refine sum_congr rfl fun k hk => ?_
  rw [h k (mem_range.mp hk)]

def ladW (m : List ℕ) : List ℕ := (List.range m.length).flatMap fun l => List.replicate (m.getD l 0) (2 ^ l)

def wsum : List ℕ → (ℕ → Bool) → ℕ → ℕ
  | [], _, _ => 0
  | w :: ws, bit, off => (if bit off then w else 0) + wsum ws bit (off + 1)

lemma wsum_append (ws vs : List ℕ) (bit : ℕ → Bool) (off : ℕ) :
    wsum (ws ++ vs) bit off = wsum ws bit off + wsum vs bit (off + ws.length) := by
  induction ws generalizing off with
  | nil => simp [wsum]
  | cons w ws ih =>
    simp only [List.cons_append, wsum, ih, List.length_cons]
    rw [show off + 1 + ws.length = off + (ws.length + 1) by omega]
    ring

lemma wsum_replicate (a w : ℕ) (bit : ℕ → Bool) (off : ℕ) :
    (wsum (List.replicate a w) bit off : ℤ) =
      (w : ℤ) * ((List.range a).map fun i => if bit (off + i) then (1 : ℤ) else 0).sum := by
  induction a generalizing off with
  | zero => simp [wsum]
  | succ a ih =>
    rw [List.replicate_succ, wsum, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    push_cast
    rw [ih (off + 1)]
    have : ((List.range a).map fun i => if bit (off + 1 + i) then (1 : ℤ) else 0) =
        (List.range a).map ((fun i => if bit (off + i) then (1 : ℤ) else 0) ∘ Nat.succ) := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show off + (i + 1) = off + 1 + i by omega]
    rw [this]
    simp only [add_zero]
    by_cases hb : bit off <;> simp [hb] <;> ring

lemma take_succ_sum (m : List ℕ) (k : ℕ) : (m.take (k + 1)).sum = (m.take k).sum + m.getD k 0 := by
  rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD]
  cases m[k]? <;> simp

lemma flat_length (m : List ℕ) (k : ℕ) :
    ((List.range k).flatMap fun l => List.replicate (m.getD l 0) (2 ^ l)).length = (m.take k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, take_succ_sum]
    simp

lemma flat_wsum (m : List ℕ) (bit : ℕ → Bool) (k : ℕ) :
    (wsum ((List.range k).flatMap fun l => List.replicate (m.getD l 0) (2 ^ l)) bit 0 : ℤ) =
      ((List.range k).map fun l => (2 : ℤ) ^ l * ((List.range (m.getD l 0)).map fun i =>
        if bit ((m.take l).sum + i) then (1 : ℤ) else 0).sum).sum := by
  induction k with
  | zero => simp [wsum]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, wsum_append, flat_length, List.map_append,
      List.sum_append]
    push_cast
    rw [ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, zero_add]
    rw [wsum_replicate]
    push_cast
    ring

lemma ladW_length (m : List ℕ) : (ladW m).length = m.sum := by
  unfold ladW
  rw [flat_length, List.take_length]

lemma ladSum_eq (m : List ℕ) (bit : ℕ → Bool) : ladSum m bit = (wsum (ladW m) bit 0 : ℤ) := by
  unfold ladSum ladW
  rw [flat_wsum]

lemma polyAddShift_getD (p : List ℕ) (s t : ℕ) :
    (polyAddShift p s).getD t 0 = p.getD t 0 + if s ≤ t then p.getD (t - s) 0 else 0 := by
  unfold polyAddShift
  by_cases ht : t < p.length + s
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht]
    rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    have h0 : p.getD t 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h0]
    split_ifs with h1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    · rfl

lemma ladPoly_inner (s a : ℕ) (p : List ℕ) :
    (List.range a).foldl (fun p _ => polyAddShift p s) p = (List.replicate a s).foldl polyAddShift p := by
  induction a generalizing p with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, List.replicate_succ, List.foldl_cons]
    exact ih _

lemma ladPoly_flat (m : List ℕ) (L : List ℕ) (p : List ℕ) :
    L.foldl (fun p l => (List.range (m.getD l 0)).foldl (fun p _ => polyAddShift p (2 ^ l)) p) p =
      (L.flatMap fun l => List.replicate (m.getD l 0) (2 ^ l)).foldl polyAddShift p := by
  induction L generalizing p with
  | nil => simp
  | cons l L ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, List.foldl_append, ladPoly_inner]

lemma ladPoly_eq (m : List ℕ) : ladPoly m = (ladW m).foldl polyAddShift [1] := by
  unfold ladPoly ladW
  exact ladPoly_flat m _ [1]

lemma wsum_shift (ws : List ℕ) (bit : ℕ → Bool) (off : ℕ) :
    wsum ws bit (off + 1) = wsum ws (fun r => bit (r + 1)) off := by
  induction ws generalizing off with
  | nil => rfl
  | cons w ws ih => simp only [wsum, ih (off + 1)]

lemma extB_cons_zero {n : ℕ} (b : Bool) (f : Fin n → Bool) :
    extB (Fin.cons b f : Fin (n + 1) → Bool) 0 = b := by
  unfold extB
  rw [dif_pos (by omega)]
  rfl

lemma extB_cons_succ {n : ℕ} (b : Bool) (f : Fin n → Bool) (r : ℕ) :
    extB (Fin.cons b f : Fin (n + 1) → Bool) (r + 1) = extB f r := by
  unfold extB
  by_cases h : r < n
  · rw [dif_pos (by omega), dif_pos h]
    exact Fin.cons_succ (α := fun _ => Bool) b f ⟨r, h⟩
  · rw [dif_neg (by omega), dif_neg h]

lemma sum_fun_succ {n : ℕ} {M : Type*} [AddCommMonoid M] (G : (Fin (n + 1) → Bool) → M) :
    ∑ f, G f = ∑ b : Bool, ∑ f : Fin n → Bool, G (Fin.cons b f) := by
  rw [← Fintype.sum_prod_type' (fun b f => G (Fin.cons b f))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ (fun x => rfl)).symm

lemma foldl_count (ws p : List ℕ) (t n : ℕ) (hn : ws.length = n) :
    (ws.foldl polyAddShift p).getD t 0 = ∑ f : Fin n → Bool,
      (if wsum ws (extB f) 0 ≤ t then p.getD (t - wsum ws (extB f) 0) 0 else 0) := by
  induction ws generalizing p t n with
  | nil => subst hn; simp [wsum]
  | cons w ws ih =>
    rw [List.length_cons] at hn
    subst hn
    rw [List.foldl_cons, ih _ _ _ rfl, sum_fun_succ, Fintype.sum_bool, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    have e1 : ∀ b : Bool, wsum (w :: ws) (extB (Fin.cons b f : Fin (ws.length + 1) → Bool)) 0 =
        (if b then w else 0) + wsum ws (extB f) 0 := by
      intro b
      rw [wsum, extB_cons_zero, wsum_shift]
      congr 2
      funext r
      exact extB_cons_succ b f r
    rw [e1 true, e1 false, polyAddShift_getD]
    simp only [if_true, Bool.false_eq_true, if_false, zero_add]
    set W := wsum ws (extB f) 0
    have hsub : t - (w + W) = t - W - w := by omega
    rw [hsub]
    by_cases h1 : W ≤ t <;> by_cases h2 : w + W ≤ t <;> by_cases h3 : w ≤ t - W <;>
      simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add] <;>
      first | ring1 | (exfalso; omega)

theorem lad_closed (m : List ℕ) : LadClosed m := by
  intro z
  have hc : ladCount m z = ∑ f : Fin m.sum → Bool,
      (if (wsum (ladW m) (extB f) 0 : ℤ) = z + half m then 1 else 0) := by
    unfold ladCount
    rw [card_filter]
    refine sum_congr rfl fun f _ => ?_
    rw [ladSum_eq]
    congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  have hp : ∀ t : ℕ, (ladPoly m).getD t 0 = ∑ f : Fin m.sum → Bool,
      (if wsum (ladW m) (extB f) 0 = t then 1 else 0) := by
    intro t
    rw [ladPoly_eq, foldl_count _ _ _ _ (ladW_length m)]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with h1 h2 h2
    · rw [show t - wsum (ladW m) (extB f) 0 = 0 by omega]; rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    · omega
    · rfl
  rw [hc]
  split_ifs with hz
  · rw [hp]
    push_cast
    refine sum_congr rfl fun f _ => ?_
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  · push_cast
    refine sum_eq_zero fun f _ => ?_
    rw [if_neg]
    intro h
    have : (0 : ℤ) ≤ (wsum (ladW m) (extB f) 0 : ℤ) := Nat.cast_nonneg _
    omega

end Rime.Lemmas.Sampler
