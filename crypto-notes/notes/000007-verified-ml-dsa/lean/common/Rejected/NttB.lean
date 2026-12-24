import Rejected.NttA
open Finset Real
namespace Rejected
noncomputable section
open Classical

namespace Ntt
def supp {k : ℕ} (c : Fin k → Poly) : Finset (Fin 256) := univ.filter fun s => ∃ r, c r s ≠ 0

theorem mem_suppIn {T : Finset (Fin 256)} {d : Poly} : d ∈ suppIn T ↔ ∀ s, s ∉ T → d s = 0 := by
  unfold suppIn; simp only [mem_filter, mem_univ, true_and]

theorem card_suppIn (T : Finset (Fin 256)) : (suppIn T).card = q ^ T.card := by
  have : suppIn T = Fintype.piFinset fun s => if s ∈ T then (univ : Finset Zq) else {0} := by
    ext d
    rw [mem_suppIn, Fintype.mem_piFinset]
    refine forall_congr' fun s => ?_
    by_cases h : s ∈ T
    · rw [if_pos h]; exact ⟨fun _ => mem_univ _, fun _ h' => absurd h h'⟩
    · rw [if_neg h, mem_singleton]; exact ⟨fun h' => h' h, fun h' _ => h'⟩
  rw [this, Fintype.card_piFinset]
  have h2 : ∀ s : Fin 256, (if s ∈ T then (univ : Finset Zq) else {0}).card = if s ∈ T then q else 1 := by
    intro s; split_ifs
    · rw [card_univ, ZMod.card]
    · exact card_singleton _
  rw [prod_congr rfl fun s _ => h2 s, Fintype.prod_ite_mem, prod_const]

theorem lin_mem {k : ℕ} (c x : Fin k → Poly) : lin c x ∈ suppIn (supp c) := by
  rw [mem_suppIn]
  intro s hs
  unfold lin
  refine sum_eq_zero fun r _ => ?_
  have : c r s = 0 := by
    by_contra h
    exact hs (mem_filter.2 ⟨mem_univ _, r, h⟩)
  rw [this, mul_zero]

theorem lin_add {k : ℕ} (c x x' : Fin k → Poly) : lin c (x + x') = lin c x + lin c x' := by
  funext s
  show ∑ r, (x r s + x' r s) * c r s = ∑ r, x r s * c r s + ∑ r, x' r s * c r s
  rw [← sum_add_distrib]; exact sum_congr rfl fun r _ => add_mul _ _ _

theorem lin_onto {k : ℕ} (c : Fin k → Poly) (d : Poly) (hd : d ∈ suppIn (supp c)) : ∃ x, lin c x = d := by
  rw [mem_suppIn] at hd
  have : ∀ s, ∃ y : Fin k → Zq, ∑ r, y r * c r s = d s := by
    intro s
    by_cases h : s ∈ supp c
    · obtain ⟨r0, hr0⟩ := (mem_filter.1 h).2
      refine ⟨fun r => if r = r0 then d s / c r0 s else 0, ?_⟩
      rw [sum_eq_single r0]
      · beta_reduce; rw [if_pos rfl, div_mul_cancel₀ _ hr0]
      · intro r _ hr; beta_reduce; rw [if_neg hr, zero_mul]
      · intro h; exact absurd (mem_univ _) h
    · exact ⟨0, by rw [hd s h]; exact sum_eq_zero fun r _ => zero_mul _⟩
  choose y hy using this
  exact ⟨fun r s => y s r, funext hy⟩

theorem sum_hom {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] (L : G → H)
    (hadd : ∀ x y, L (x + y) = L x + L y) (S : Finset H) (hmem : ∀ x, L x ∈ S)
    (honto : ∀ d ∈ S, ∃ x, L x = d) (h1 : ∀ d ∈ S, ∀ e ∈ S, d + e ∈ S) (h2 : ∀ d ∈ S, ∀ e ∈ S, d - e ∈ S)
    (F : H → ℝ) : (S.card : ℝ) * ∑ x, F (L x) = Fintype.card G * ∑ d ∈ S, F d := by
  have a1 : ∀ d ∈ S, ∑ x, F (L x) = ∑ x, F (L x + d) := by
    intro d hd
    obtain ⟨x0, hx0⟩ := honto d hd
    refine (Fintype.sum_equiv (Equiv.addRight x0) _ _ fun x => ?_).symm
    show _ = F (L (x + x0))
    rw [hadd, hx0]
  have a2 : ∀ x, ∑ d ∈ S, F (L x + d) = ∑ d ∈ S, F d := by
    intro x
    refine sum_nbij' (fun d => L x + d) (fun d => d - L x) ?_ ?_ ?_ ?_ ?_
    · intro d hd; exact h1 _ (hmem x) _ hd
    · intro d hd; exact h2 _ hd _ (hmem x)
    · intro d _; exact add_sub_cancel_left _ _
    · intro d _; exact add_sub_cancel _ _
    · intro d _; rfl
  calc (S.card : ℝ) * ∑ x, F (L x) = ∑ d ∈ S, ∑ x, F (L x) := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ d ∈ S, ∑ x, F (L x + d) := sum_congr rfl a1
    _ = ∑ x, ∑ d ∈ S, F (L x + d) := sum_comm
    _ = ∑ x : G, ∑ d ∈ S, F d := sum_congr rfl fun x _ => a2 x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

attribute [local irreducible] suppIn supp lin in
theorem sum_lin {k : ℕ} (c : Fin k → Poly) (F : Poly → ℝ) :
    (q : ℝ) ^ (supp c).card * ∑ x : Fin k → Poly, F (lin c x)
      = Fintype.card (Fin k → Poly) * ∑ d ∈ suppIn (supp c), F d := by
  have := sum_hom (lin c) (lin_add c) (suppIn (supp c)) (lin_mem c) (lin_onto c) ?_ ?_ F
  · rw [card_suppIn, Nat.cast_pow] at this; exact this
  · intro d hd e he
    rw [mem_suppIn] at hd he ⊢
    intro s hs
    show d s + e s = 0
    rw [hd s hs, he s hs, add_zero]
  · intro d hd e he
    rw [mem_suppIn] at hd he ⊢
    intro s hs
    show d s - e s = 0
    rw [hd s hs, he s hs, sub_zero]

theorem q_pos : (0 : ℝ) < q := by rw [q_val]; norm_num

theorem sum_col {k : ℕ} (b : ℝ) (c : Fin k → Poly) :
    ∑ x : Fin k → Poly, Wp b (lin c fun r => ev (x r))
      = Fintype.card (Fin k → Poly) * (Ssum b (supp c) / (q : ℝ) ^ (supp c).card) := by
  have hb : Function.Bijective (fun (x : Fin k → Poly) r => ev (x r)) := by
    apply Finite.injective_iff_bijective.1
    intro x x' h
    funext r
    exact ev_injective (congrFun h r)
  rw [Fintype.sum_bijective _ hb _ (fun x => Wp b (lin c x)) (fun _ => rfl)]
  have := sum_lin c (Wp b)
  have hq : (q : ℝ) ^ (supp c).card ≠ 0 := pow_ne_zero _ q_pos.ne'
  rw [← mul_div_assoc, eq_div_iff hq, mul_comm]
  exact this

theorem sum_mat {k l : ℕ} (G : (Fin k → Poly) → ℝ) :
    ∑ A : Mat k l, ∏ col : Fin l, G (fun r => A r col) = (∑ x, G x) ^ l := by
  have h := Fintype.prod_sum (fun (_ : Fin l) (x : Fin k → Poly) => G x)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  rw [h]
  refine Fintype.sum_bijective (fun (A : Mat k l) col r => A r col) ?_ _ _ (fun _ => rfl)
  constructor
  · intro A A' h; funext r col; exact congrFun (congrFun h col) r
  · intro B; exact ⟨fun r col => B col r, rfl⟩

theorem card_mat (k l : ℕ) : (Fintype.card (Mat k l) : ℝ) = (Fintype.card (Fin k → Poly) : ℝ) ^ l := by
  have := sum_mat (k := k) (l := l) (fun _ => 1)
  simp only [prod_const_one, sum_const, card_univ, nsmul_eq_mul, mul_one] at this
  exact this

theorem mean_W {k l : ℕ} (b : ℝ) (c : Fin k → Poly) :
    ∑ A : Mat k l, W b (app (fun i j => flat A j i) (Phi c))
      = Fintype.card (Mat k l) * (Ssum b (supp c) / (q : ℝ) ^ (supp c).card) ^ l := by
  simp only [app_Phi, W_Phi]
  rw [sum_mat (fun x => Wp b (lin c fun r => ev (x r))), sum_col, mul_pow, card_mat]
end Ntt

end
end Rejected
