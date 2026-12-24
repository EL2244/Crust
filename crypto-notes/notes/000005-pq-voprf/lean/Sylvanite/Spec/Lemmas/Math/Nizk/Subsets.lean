import Mathlib
/-!
`Cw`: a word agrees with a polynomial of degree below k on a point set. A word failing this on E, at distinct points,
fails on at least C(|E|-1, k) subsets of size k+1.
-/
open Polynomial Finset
namespace Sylvanite.Nizk
variable {F : Type} [Field F] {pt : ℕ → F}

/-- On `E`, the word `v` agrees with a polynomial of degree below `k`. -/
def Cw (pt : ℕ → F) (k : ℕ) (v : ℕ → F) (E : Finset ℕ) : Prop :=
  ∃ p : F[X], p.degree < k ∧ ∀ x ∈ E, v x = p.eval (pt x)

theorem Cw.of_card_le {k : ℕ} {v : ℕ → F} {E : Finset ℕ} (hi : Set.InjOn pt E) (h : E.card ≤ k) :
    Cw pt k v E := by
  classical
  exact ⟨Lagrange.interpolate E pt v,
    (Lagrange.degree_interpolate_lt v hi).trans_le (by exact_mod_cast h),
    fun x hx => (Lagrange.eval_interpolate_at_node v hi hx).symm⟩

/-- Dividing out one point lowers the degree by one. -/
theorem cw_insert_iff {j x : ℕ} {v : ℕ → F} {S : Finset ℕ} (hx : ∀ y ∈ S, pt y ≠ pt x) :
    Cw pt (j + 1) v (insert x S) ↔ Cw pt j (fun y => (v y - v x) / (pt y - pt x)) S := by
  constructor
  · rintro ⟨q, hq, hv⟩
    have hr : (q - C (v x)).IsRoot (pt x) := by simp [hv x (mem_insert_self _ _)]
    obtain ⟨q', hq'⟩ := dvd_iff_isRoot.2 hr
    refine ⟨q', ?_, fun y hy => ?_⟩
    · by_cases h0 : q' = 0
      · simp [h0]
      · have h1 : (q - C (v x)).degree < (j + 1 : ℕ) :=
          (degree_sub_le _ _).trans_lt (max_lt hq (degree_C_le.trans_lt (by exact_mod_cast j.succ_pos)))
        rw [hq', degree_mul, degree_X_sub_C, degree_eq_natDegree h0] at h1
        rw [degree_eq_natDegree h0]
        norm_cast at h1 ⊢
        omega
    · have := congrArg (eval (pt y)) hq'
      simp only [eval_sub, eval_C, eval_mul, eval_X] at this
      rw [div_eq_iff (sub_ne_zero.2 (hx y hy)), hv y (mem_insert_of_mem hy), this, mul_comm]
  · rintro ⟨p, hp, hv⟩
    refine ⟨C (v x) + (X - C (pt x)) * p, ?_, fun y hy => ?_⟩
    · refine (degree_add_le _ _).trans_lt
        (max_lt (degree_C_le.trans_lt (by exact_mod_cast j.succ_pos)) ?_)
      by_cases h0 : p = 0
      · simp [h0]
      · rw [degree_mul, degree_X_sub_C, degree_eq_natDegree h0]
        rw [degree_eq_natDegree h0] at hp
        norm_cast at hp ⊢
        omega
    · rcases mem_insert.1 hy with rfl | hy
      · simp
      · have := hv y hy
        rw [div_eq_iff (sub_ne_zero.2 (hx y hy))] at this
        simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X]
        linear_combination this

open Classical in
/-- If `v` is not a codeword on `E`, it is not one on at least `C(|E| - 1, k)` subsets of size
`k + 1`. -/
theorem card_bad_subsets (E : Finset ℕ) : ∀ (k : ℕ) (v : ℕ → F), Set.InjOn pt E → ¬ Cw pt k v E →
    (E.card - 1).choose k ≤ ((powersetCard (k + 1) E).filter fun S => ¬ Cw pt k v S).card := by
  induction E using Finset.induction_on with
  | empty => exact fun k v hi h => absurd (Cw.of_card_le hi (by simp)) h
  | insert x E hx ih =>
    intro k v hi h
    have hi' : Set.InjOn pt E := hi.mono (by simp)
    have hne : ∀ y ∈ E, pt y ≠ pt x := fun y hy e =>
      hx (hi (by simp [hy]) (by simp) e ▸ hy)
    rw [card_insert_of_notMem hx, Nat.add_sub_cancel]
    have hinj : ∀ n, Set.InjOn (insert x) (powersetCard n E : Set (Finset ℕ)) := fun n S hS T hT e => by
      have hS : x ∉ S := fun h => hx ((mem_powersetCard.1 hS).1 h)
      have hT : x ∉ T := fun h => hx ((mem_powersetCard.1 hT).1 h)
      rw [← erase_insert hS, e, erase_insert hT]
    have hsplit : ((powersetCard (k + 1) (insert x E)).filter fun S => ¬ Cw pt k v S).card =
        ((powersetCard (k + 1) E).filter fun S => ¬ Cw pt k v S).card +
        ((powersetCard k E).filter fun S => ¬ Cw pt k v (insert x S)).card := by
      rw [powersetCard_succ_insert hx, filter_union, card_union_of_disjoint, filter_image,
        card_image_of_injOn ((hinj k).mono (coe_subset.2 (filter_subset _ _)))]
      refine disjoint_filter_filter (disjoint_left.2 fun S h1 h2 => ?_)
      obtain ⟨T, -, rfl⟩ := mem_image.1 h2
      exact hx ((mem_powersetCard.1 h1).1 (mem_insert_self _ _))
    rw [hsplit]
    by_cases hc : Cw pt k v E
    · obtain ⟨p, hp, hv⟩ := hc
      rw [filter_true_of_mem (s := powersetCard k E), card_powersetCard]
      · omega
      rintro S hS ⟨q, hq, hw⟩
      obtain ⟨hS, hk⟩ := mem_powersetCard.1 hS
      have : p = q := eq_of_degrees_lt_of_eval_index_eq S (hi'.mono hS) (hk ▸ hp) (hk ▸ hq)
        fun y hy => by rw [← hv y (hS hy), hw y (mem_insert_of_mem hy)]
      refine h ⟨p, hp, fun y hy => ?_⟩
      rcases mem_insert.1 hy with rfl | hy
      · rw [this]; exact hw _ (mem_insert_self _ _)
      · exact hv y hy
    · have h1 := ih k v hi' hc
      rcases k with _ | j
      · simp only [Nat.choose_zero_right] at h1 ⊢; omega
      have h2 := ih j _ hi' (mt (cw_insert_iff hne).2 h)
      have h3 : ((powersetCard (j + 1) E).filter fun S => ¬ Cw pt (j + 1) v (insert x S)) =
          (powersetCard (j + 1) E).filter fun S =>
            ¬ Cw pt j (fun y => (v y - v x) / (pt y - pt x)) S :=
        filter_congr fun S hS => not_congr
          (cw_insert_iff fun y hy => hne y ((mem_powersetCard.1 hS).1 hy))
      rw [h3]
      have hpos : E.card ≠ 0 := fun h0 => hc (Cw.of_card_le hi' (by omega))
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hn] at h1 h2 ⊢
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1 h2
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one] at *
      omega

end Sylvanite.Nizk
