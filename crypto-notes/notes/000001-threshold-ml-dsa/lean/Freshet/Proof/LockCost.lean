import Freshet.Proof.Gain
/-! # The proof of `LockCost`: the keys of `f + 1` of the other voters, one after the other -/
open Finset
namespace Freshet.Bounds
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The chain: keys that the extra values `Z` give, each worth `λ` beyond `Y` and the keys before it. -/
theorem chain_gain (keys : ℕ → Submodule F V) (Y Z : Submodule F V) (lam : ℕ) :
    ∀ m : ℕ, (∀ a < m, keys a ≤ Z ⊔ Y) →
      (∀ a < m, lam ≤ gain (keys a) (Y ⊔ ⨆ b ∈ range a, keys b)) → m * lam ≤ gain Z Y := by
  -- First: the gain of the join of the first m keys is at least m λ.
  have key : ∀ m : ℕ, (∀ a < m, lam ≤ gain (keys a) (Y ⊔ ⨆ b ∈ range a, keys b)) →
      m * lam ≤ gain (⨆ b ∈ range m, keys b) Y := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      have e : (⨆ b ∈ range (m + 1), keys b) = (⨆ b ∈ range m, keys b) ⊔ keys m := by
        rw [range_add_one, Finset.iSup_insert, sup_comm]
      rw [e, gain_sup, sup_comm Y]
      have h1 := ih fun a ha => h a (by omega)
      have h2 := h m (by omega)
      rw [sup_comm] at h2
      nlinarith
  intro m hK hstep
  refine (key m hstep).trans (gain_le_of_le ?_)
  exact iSup₂_le fun a ha => hK a (mem_range.mp ha)

end Freshet.Bounds

namespace Freshet.Bounds
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The `b`-th voter of a list, and `d` past its end. -/
def nth {α : Type} (l : List α) (d : α) (b : ℕ) : α := if h : b < l.length then l.get ⟨b, h⟩ else d

theorem nth_mem {α : Type} (l : List α) (d : α) {b : ℕ} (hb : b < l.length) : nth l d b ∈ l := by
  simp only [nth, dif_pos hb]; exact List.get_mem l ⟨b, hb⟩

theorem nth_inj {α : Type} {l : List α} (hl : l.Nodup) (d : α) {a b : ℕ} (ha : a < l.length) (hb : b < l.length)
    (h : nth l d a = nth l d b) : a = b := by
  simp only [nth, dif_pos ha, dif_pos hb] at h
  have := (List.Nodup.get_inj_iff hl).mp h
  simpa using this

theorem exists_nth {α : Type} {l : List α} (d : α) {j : α} (hj : j ∈ l) : ∃ b < l.length, nth l d b = j := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp hj
  exact ⟨n, n.2, by simp only [nth, dif_pos n.2]; simpa using hn⟩

/-- The sets of the chain for the `a`-th key: the states of `B_a` and the votes of `A_a`. -/
def setB (f a : ℕ) : Finset ℕ := range a ∪ Ico (f + a) (2 * f)
def setA (f a : ℕ) : Finset ℕ := Ico a (f + a)

theorem card_setB {f a : ℕ} (ha : a ≤ f) : (setB f a).card ≤ f := by
  refine (card_union_le _ _).trans ?_
  simp only [card_range, Nat.card_Ico]; omega
theorem card_setA (f a : ℕ) : (setA f a).card ≤ f := by simp [setA]

theorem lockCost_core : LockCost := by
  intro F V _ _ _ _ f lam P K W S hKS hWS hopen hhide i Sv hi hcard
  classical
  -- The chain for a list of the other voters, with keys taken in its order.
  have main : ∀ (l : List (Fin (3 * f + 1))) (m : ℕ) (Y : Submodule F V), l.Nodup → l.length = 2 * f →
      l.toFinset = Sv → 1 ≤ f → m ≤ f + 1 → P ⊔ (⨆ j ∈ Sv, W j) ≤ Y →
      (∀ a < m, Y ≤ P ⊔ (⨆ j ∈ (setB f a).image (nth l i), S j) ⊔ ⨆ j ∈ (setA f a).image (nth l i), W j) →
      m * lam ≤ gain (W i) Y := by
    intro l m Y hnd hlen hset hf hm hXY hY
    have hmem : ∀ b < 2 * f, nth l i b ∈ Sv := fun b hb => by
      rw [← hset]; exact List.mem_toFinset.mpr (nth_mem l i (by omega))
    refine chain_gain (fun a => K (nth l i a)) Y (W i) lam m ?_ ?_
    · -- each key is given by the votes of the others and `i`
      intro a ha
      have hA : (insert i Sv).card = 2 * f + 1 := by rw [card_insert_of_notMem hi, hcard]
      have := hopen (insert i Sv) hA (nth l i a) (mem_insert_of_mem (hmem a (by omega)))
      refine this.trans ?_
      refine sup_le (le_sup_right.trans' (le_sup_left.trans hXY)) ?_
      refine iSup₂_le fun j hj => ?_
      rcases mem_insert.mp hj with rfl | hj
      · exact le_sup_left
      · exact le_sup_of_le_right (hXY.trans' (le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)))
    · intro a ha
      have haf : a ≤ f := by omega
      have hnot : nth l i a ∉ (setB f a).image (nth l i) := by
        intro hin
        obtain ⟨b, hb, hba⟩ := mem_image.mp hin
        have hb' : b < 2 * f := by
          simp only [setB, mem_union, mem_range, mem_Ico] at hb; omega
        have := nth_inj hnd i (by omega) (by omega) hba
        subst this
        simp only [setB, mem_union, mem_range, mem_Ico] at hb; omega
      have hh := hhide ((setB f a).image (nth l i)) ((setA f a).image (nth l i)) (nth l i a)
        (card_image_le.trans (card_setB haf)) (card_image_le.trans (card_setA f a)) hnot
      refine hh.trans (gain_mono_right (sup_le (hY a ha) ?_))
      refine iSup₂_le fun b hb => ?_
      have hbB : b ∈ setB f a := by simp only [setB, mem_union, mem_range]; left; exact mem_range.mp hb
      exact le_sup_of_le_left (le_sup_of_le_right
        ((hKS _).trans (le_iSup₂_of_le (nth l i b) (mem_image_of_mem _ hbB) le_rfl)))
  -- The votes of the list lie below the states of `B_a` and the votes of `A_a`.
  have cover : ∀ (l : List (Fin (3 * f + 1))), l.toFinset = Sv → l.length = 2 * f → ∀ a ≤ f,
      P ⊔ (⨆ j ∈ Sv, W j) ≤ P ⊔ (⨆ j ∈ (setB f a).image (nth l i), S j) ⊔ ⨆ j ∈ (setA f a).image (nth l i), W j := by
    intro l hset hlen a ha
    refine sup_le (le_sup_of_le_left le_sup_left) (iSup₂_le fun j hj => ?_)
    rw [← hset] at hj
    obtain ⟨b, hb, rfl⟩ := exists_nth i (List.mem_toFinset.mp hj)
    by_cases hA : b ∈ setA f a
    · exact le_sup_of_le_right (le_iSup₂_of_le (nth l i b) (mem_image_of_mem _ hA) le_rfl)
    · have hB : b ∈ setB f a := by
        simp only [setA, setB, mem_union, mem_range, mem_Ico] at hA ⊢; omega
      exact le_sup_of_le_left (le_sup_of_le_right ((hWS _).trans (le_iSup₂_of_le (nth l i b) (mem_image_of_mem _ hB) le_rfl)))
  rcases Nat.eq_zero_or_pos f with hf | hf
  · -- No other voter: the key of `i` alone.
    subst hf
    have hSv : Sv = ∅ := card_eq_zero.mp (by simpa using hcard)
    subst hSv
    refine ⟨?_, by simp⟩
    have h1 : K i ≤ W i ⊔ (P ⊔ ⨆ j ∈ (∅ : Finset (Fin (3 * 0 + 1))), W j) := by
      have := hopen {i} (by simp) i (by simp)
      simp only [Finset.iSup_singleton] at this
      simp only [notMem_empty, iSup_false, iSup_bot, sup_bot_eq]
      exact this.trans (le_of_eq (sup_comm _ _))
    have h2 : lam ≤ gain (K i) (P ⊔ ⨆ j ∈ (∅ : Finset (Fin (3 * 0 + 1))), W j) := by
      have := hhide ∅ ∅ i (by simp) (by simp) (by simp)
      simpa using this
    simpa using h2.trans (gain_le_of_le h1)
  · constructor
    · -- `f + 1` keys of the others, in sorted order.
      let l := Sv.sort (· ≤ ·)
      have hset : l.toFinset = Sv := sort_toFinset _ _
      have hlen : l.length = 2 * f := by rw [length_sort, hcard]
      exact main l (f + 1) _ (sort_nodup _ _) hlen hset hf le_rfl le_rfl
        (fun a ha => cover l hset hlen a (by omega))
    · -- With the state of `r`: `f` keys, and `r` last in the order.
      intro r hr
      let l := (Sv.erase r).sort (· ≤ ·) ++ [r]
      have hnd : l.Nodup := by
        refine List.nodup_append.mpr ⟨sort_nodup _ _, List.nodup_singleton r, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy; subst hy
        have := (mem_sort _).mp hx
        simp at this; exact this.1
      have hset : l.toFinset = Sv := by
        ext x
        by_cases h : x = r
        · subst h; simp [l, hr]
        · simp [l, h]
      have hlen : l.length = 2 * f := by
        simp only [l, List.length_append, length_sort, List.length_singleton, card_erase_of_mem hr, hcard]; omega
      have hA : ((Sv.erase r).sort (· ≤ ·)).length = 2 * f - 1 := by
        rw [length_sort, card_erase_of_mem hr, hcard]
      have hlast : nth l i (2 * f - 1) = r := by
        have hlt : 2 * f - 1 < l.length := by rw [hlen]; omega
        simp [nth, hlt, l, List.getElem_append, hA]
      refine main l f _ hnd hlen hset hf (by omega) le_sup_left (fun a ha => sup_le (cover l hset hlen a (by omega)) ?_)
      have hB : 2 * f - 1 ∈ setB f a := by simp only [setB, mem_union, mem_range, mem_Ico]; omega
      exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le r (by rw [← hlast]; exact mem_image_of_mem _ hB) le_rfl))

end Freshet.Bounds
