import Gyre.Async.Proof.Binding.Norm
open Common Common.Regularity.Ring
noncomputable section
namespace Gyre.Async.Base.Bind
open Finset Classical

def ternary : Finset (Fin 256 → ℤ) := Fintype.piFinset fun _ => {-1, 0, 1}
def Vanishes (S : Finset (Fin 256)) (a : Fin 256 → ℤ) : Prop := ∀ i ∈ S, ev (rt i) (fun k => (a k : Fq)) = 0
def zeros (S : Finset (Fin 256)) : Finset (Fin 256 → ℤ) := ternary.filter (Vanishes S)
variable {S : Finset (Fin 256)} {a a' : Fin 256 → ℤ}

theorem mem_ternary : a ∈ ternary ↔ ∀ k, a k = -1 ∨ a k = 0 ∨ a k = 1 := by simp [ternary]
theorem mem_zeros : a ∈ zeros S ↔ a ∈ ternary ∧ Vanishes S a := by rw [zeros, mem_filter]
theorem card_ternary : ternary.card = 3 ^ 256 := by
  rw [ternary, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  rfl
attribute [local irreducible] ternary zeros

theorem Vanishes.sub (h : Vanishes S a) (h' : Vanishes S a') : Vanishes S (a - a') := fun i hi => by
  have := congrArg₂ (· - ·) (h i hi) (h' i hi)
  simpa only [ev, Pi.sub_apply, Int.cast_sub, sub_mul, sum_sub_distrib, sub_zero] using this

theorem low_zero (h : Vanishes S a) (h0 : ∀ k : Fin 256, S.card ≤ k → a k = 0) (k : Fin 256) : (a k : Fq) = 0 := by
  let p : Polynomial Fq := ∑ k : Fin 256, Polynomial.monomial k (a k : Fq)
  have hc : ∀ k : Fin 256, p.coeff k = a k := fun k => by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [sum_eq_single k (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp), if_pos rfl]
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero S rt_injective.injOn ?_ fun i hi => ?_
    · refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      refine sum_eq_zero fun b _ => ?_
      split
      · rw [h0 b (by omega), Int.cast_zero]
      · rfl
    · simpa only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ev] using h i hi
  rw [← hc, hp, Polynomial.coeff_zero]

theorem card_zeros_le (S : Finset (Fin 256)) : (zeros S).card ≤ 3 ^ (256 - S.card) := by
  let D : Fin 256 → Finset ℤ := fun k => if (k : ℕ) < S.card then {0} else {-1, 0, 1}
  have hD : (Fintype.piFinset D).card = 3 ^ (256 - S.card) := by
    have : ∀ k, (D k).card = if (k : ℕ) < S.card then 1 else 3 := fun k => by simp only [D]; split <;> rfl
    have hs : S.card ≤ 256 := by simpa using S.card_le_univ
    have hp : ∀ s m : ℕ, (∏ k ∈ range (s + m), if k < s then 1 else 3) = 3 ^ m := fun s m => by
      rw [prod_range_add, prod_eq_one fun k hk => if_pos (mem_range.1 hk), prod_congr rfl fun k _ => if_neg (by omega)]
      simp
    rw [Fintype.card_piFinset, prod_congr rfl fun k _ => this k,
      Fin.prod_univ_eq_prod_range (fun k => if k < S.card then 1 else 3), ← hp S.card, Nat.add_sub_cancel' hs]
  rw [← hD]
  refine card_le_card_of_injOn (fun a k => if (k : ℕ) < S.card then 0 else a k) (fun a ha => ?_) fun a ha a' ha' e => ?_
  · have := mem_ternary.1 (mem_zeros.1 ha).1
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun k => ?_)
    simp only [D]
    split
    · simp
    · simpa using this k
  · obtain ⟨t, v⟩ := mem_zeros.1 ha
    obtain ⟨t', v'⟩ := mem_zeros.1 ha'
    funext k
    have h1 := low_zero (v.sub v') (fun k hk => by
      have := congrFun e k
      simp only [if_neg (Nat.not_lt.2 hk)] at this
      exact sub_eq_zero.2 this) k
    have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 h1
    have := mem_ternary.1 t k
    have := mem_ternary.1 t' k
    simp only [Pi.sub_apply, q] at h2
    omega

theorem eq_zero_of_many (ha : a ∈ zeros S) (hS : 45 ≤ S.card) : a = 0 := by
  by_contra h
  obtain ⟨t, v⟩ := mem_zeros.1 ha
  have h1 := pow_le_of_vanish h v (w := 256) (by
    refine (sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans (by simp)
    rcases mem_ternary.1 t k with e | e | e <;> simp [e])
  have h2 : q ^ 45 ≤ q ^ S.card := Nat.pow_le_pow_right (by norm_num [q]) hS
  exact absurd (h2.trans h1) (by norm_num [q])

def room (σ : ℤ) (a : Fin 256 → ℤ) : Finset (Fin 256) := univ.filter fun k => a k ≠ -σ
theorem mem_room {σ : ℤ} {k : Fin 256} : k ∈ room σ a ↔ a k ≠ -σ := by simp [room]
attribute [local irreducible] room

theorem pack_side {r : ℕ} (hr : (2 * r) ^ 128 < q ^ S.card) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ((zeros S).filter fun a => 128 ≤ (room σ a).card).card * Nat.choose 128 r ≤ 3 ^ 256 := by
  set Z := (zeros S).filter fun a => 128 ≤ (room σ a).card
  have h1 : Z.card * Nat.choose 128 r ≤ (Z.sigma fun a => (room σ a).powersetCard r).card := by
    rw [card_sigma, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun a ha => ?_
    rw [card_powersetCard]
    exact Nat.choose_le_choose r (mem_filter.1 ha).2
  refine h1.trans (card_ternary ▸ card_le_card_of_injOn (fun y k => y.1 k - if k ∈ y.2 then σ else 0)
    (fun y hy => ?_) fun y hy y' hy' e => ?_)
  · obtain ⟨hz, hE⟩ := mem_sigma.1 (mem_coe.1 hy)
    refine mem_coe.2 (mem_ternary.2 fun k => ?_)
    have t := mem_ternary.1 (mem_zeros.1 (mem_filter.1 hz).1).1 k
    by_cases hk : k ∈ y.2
    · have := mem_room.1 ((mem_powersetCard.1 hE).1 hk)
      simp only [if_pos hk]
      omega
    · simpa only [if_neg hk, sub_zero] using t
  · obtain ⟨a, E⟩ := y
    obtain ⟨a', E'⟩ := y'
    obtain ⟨hz, hE⟩ := mem_sigma.1 (mem_coe.1 hy)
    obtain ⟨hz', hE'⟩ := mem_sigma.1 (mem_coe.1 hy')
    have ek : ∀ k, a k - (if k ∈ E then σ else 0) = a' k - if k ∈ E' then σ else 0 := congrFun e
    have haa : a = a' := by
      by_contra hne
      refine absurd (pow_le_of_vanish (sub_ne_zero.2 hne)
        ((mem_zeros.1 (mem_filter.1 hz).1).2.sub (mem_zeros.1 (mem_filter.1 hz').1).2) (w := 2 * r) ?_) (not_le.2 hr)
      have hb : ∀ k, (a - a') k ^ 2 ≤ (if k ∈ E then 1 else 0) + if k ∈ E' then 1 else 0 := fun k => by
        have h := ek k
        have : (a - a') k = (if k ∈ E then σ else 0) - if k ∈ E' then σ else 0 := by rw [Pi.sub_apply]; omega
        rw [this]
        rcases hσ with rfl | rfl <;> split <;> split <;> norm_num
      refine (sum_le_sum fun k _ => hb k).trans ?_
      have c1 : E.card = r := (mem_powersetCard.1 hE).2
      have c2 : E'.card = r := (mem_powersetCard.1 hE').2
      simp [sum_add_distrib, c1, c2, two_mul]
    subst haa
    have : E = E' := by
      ext k
      have h := ek k
      by_cases h1 : k ∈ E <;> by_cases h2 : k ∈ E' <;> simp only [h1, h2, if_true, if_false] at h ⊢ <;> omega
    rw [this]

theorem pack {r : ℕ} (hr : (2 * r) ^ 128 < q ^ S.card) : (zeros S).card * Nat.choose 128 r ≤ 2 * 3 ^ 256 := by
  have h1 := pack_side hr (σ := 1) (.inl rfl)
  have h2 := pack_side hr (σ := -1) (.inr rfl)
  have h3 : (zeros S).card ≤ ((zeros S).filter fun a => 128 ≤ (room 1 a).card).card +
      ((zeros S).filter fun a => 128 ≤ (room (-1) a).card).card := by
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    have : 256 ≤ (room 1 a).card + (room (-1) a).card := by
      refine le_trans (le_of_eq (by simp)) ((card_le_card (s := univ) fun k _ => ?_).trans (card_union_le _ _))
      simp only [mem_union, mem_room]
      omega
    simp only [mem_union, mem_filter, ha, true_and]
    omega
  calc _ ≤ _ := Nat.mul_le_mul_right _ h3
    _ ≤ 3 ^ 256 + 3 ^ 256 := by rw [add_mul]; exact add_le_add h1 h2
    _ = _ := (two_mul _).symm
end Gyre.Async.Base.Bind
