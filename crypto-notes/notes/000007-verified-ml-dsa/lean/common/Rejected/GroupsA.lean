import Rejected.Norm
import Rejected.Packing
import Rejected.NttB
open Finset Real
namespace Rejected
noncomputable section
open Classical
attribute [local irreducible] q suppIn
namespace Groups

def cls (e : ℕ) (s : Fin 256) : Zq := root s ^ 2 ^ (8 - e)

theorem gm {e : ℕ} (he : e ≤ 8) : 2 ^ (8 - e) * 2 ^ e = 256 := by
  rw [← pow_add, Nat.sub_add_cancel he]; norm_num

theorem cls_pow {e : ℕ} (he : e ≤ 8) (s : Fin 256) : cls e s ^ 2 ^ e = -1 := by
  unfold cls; rw [← pow_mul, gm he, root_pow_256]

theorem node_pow {e : ℕ} (he : e ≤ 8) (s : ℕ) : ((zeta ^ 2 ^ (8 - e)) ^ (2 * s + 1)) ^ 2 ^ e = -1 := by
  rw [← pow_mul, mul_comm (2 * s + 1), pow_mul, ← pow_mul zeta, gm he, zeta_pow_256, pow_succ, pow_mul,
    neg_one_sq, one_pow, one_mul]

theorem node_inj {e : ℕ} (he : e ≤ 8) {s t : ℕ} (hs : s < 2 ^ e) (ht : t < 2 ^ e)
    (h : (zeta ^ 2 ^ (8 - e)) ^ (2 * s + 1) = (zeta ^ 2 ^ (8 - e)) ^ (2 * t + 1)) : s = t := by
  rw [← pow_mul, ← pow_mul] at h
  have hg := gm he
  have hpos : 0 < 2 ^ (8 - e) := Nat.pow_pos (by omega)
  have key : ∀ u, u < 2 ^ e → 2 ^ (8 - e) * (2 * u + 1) < 512 := by
    intro u hu
    have : 2 ^ (8 - e) * (2 * u + 1) < 2 ^ (8 - e) * (2 * 2 ^ e) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
    rw [Nat.mul_left_comm, hg] at this
    omega
  have := Roots.zeta_pow_inj (key s hs) (key t ht) h
  have := Nat.eq_of_mul_eq_mul_left hpos this
  omega

theorem sepC (e : ℕ) (he : e ≤ 8) (T : Finset (Fin 256)) (R : Finset Zq) (hR : ∀ s ∈ T, cls e s ∈ R)
    (r : ℕ) (hr : R.card ≤ r) (d : Poly) (j B : ℕ) (U : ℕ → ℤ)
    (hU : ∀ t < 2 ^ e, (U t : Zq) = ∑ s ∈ T, d s * root s ^ (j + 2 ^ (8 - e) * t))
    (hB : ∀ t < 2 ^ e, |U t| ≤ B) (h : (2 ^ e * B ^ 2) ^ 2 ^ e < q ^ (2 * (2 ^ e - r))) :
    ∀ t < 2 ^ e, U t = 0 := by
  let y : ℕ → Zq := fun s => (zeta ^ 2 ^ (8 - e)) ^ (2 * s + 1)
  let p : ℕ → Prop := fun s => ∀ x ∈ R, x * y s ≠ 1
  have hc : ((range (2 ^ e)).filter fun s => ¬ p s).card ≤ R.card := by
    apply card_le_card_of_injOn (fun s => (y s)⁻¹)
    · intro s hs
      have h1 := (mem_filter.1 (mem_coe.1 hs)).2
      have h2 : ∃ x ∈ R, x * y s = 1 := by
        by_contra hn
        exact h1 fun x hx hxy => hn ⟨x, hx, hxy⟩
      obtain ⟨x, hx, hxy⟩ := h2
      have : (y s)⁻¹ = x := (eq_inv_of_mul_eq_one_left hxy).symm
      show (y s)⁻¹ ∈ (R : Set Zq)
      rw [this]; exact mem_coe.2 hx
    · intro s hs t ht hst
      exact node_inj he (mem_range.1 (mem_filter.1 (mem_coe.1 hs)).1) (mem_range.1 (mem_filter.1 (mem_coe.1 ht)).1)
        (inv_injective hst)
  have hsum := card_filter_add_card_filter_not (s := range (2 ^ e)) p
  rw [card_range] at hsum
  have hq : 0 < q := by rw [q_val]; omega
  refine sepNorm e he B U ((range (2 ^ e)).filter p) (filter_subset _ _) ?_ hB
    (lt_of_lt_of_le h (Nat.pow_le_pow_right hq (by omega)))
  intro s' hs'
  have hp : p s' := (mem_filter.1 hs').2
  have h1 : ∑ t ∈ range (2 ^ e), (U t : Zq) * y s' ^ t
      = ∑ t ∈ range (2 ^ e), ∑ s ∈ T, d s * root s ^ j * (cls e s * y s') ^ t := by
    refine sum_congr rfl fun t ht => ?_
    rw [hU t (mem_range.1 ht), sum_mul]
    refine sum_congr rfl fun s _ => ?_
    unfold cls
    rw [pow_add, pow_mul, mul_pow, mul_assoc, mul_assoc, mul_assoc]
  show ∑ t ∈ range (2 ^ e), (U t : Zq) * y s' ^ t = 0
  rw [h1, sum_comm]
  refine sum_eq_zero fun s hs => ?_
  rw [← mul_sum]
  have h2 := mul_geom_sum (cls e s * y s') (2 ^ e)
  have h3 : (cls e s * y s') ^ 2 ^ e = 1 := by
    rw [mul_pow, cls_pow he, node_pow he, neg_mul_neg, one_mul]
  rw [h3, sub_self] at h2
  rcases mul_eq_zero.1 h2 with h4 | h4
  · exact absurd (sub_eq_zero.1 h4) (hp _ (hR s hs))
  · rw [h4, mul_zero]

theorem prod_le_factor {ι : Type} (s : Finset ι) (f : ι → ℝ) (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1)
    {i : ι} (hi : i ∈ s) : ∏ j ∈ s, f j ≤ f i := by
  rw [← mul_prod_erase s f hi]
  exact mul_le_of_le_one_right (h0 i) (prod_le_one₀ (fun j _ => h0 j) fun j _ => h1 j)

theorem sum_le_of_pointwise {a : ℝ} (ha : 0 < a) (T : Finset (Fin 256)) (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (h : ∀ d ∈ suppIn T, d ≠ 0 → ∏ i : Fin 256, w a (synth d i) ≤ Ω) :
    Ssum a T ≤ 1 + (q : ℝ) ^ T.card * Ω := by
  have h0 : (0 : Poly) ∈ suppIn T := Window.mem_suppIn.2 fun _ _ => rfl
  unfold Ssum
  rw [← add_sum_erase _ _ h0]
  apply add_le_add
  · exact prod_le_one₀ (fun i _ => w_nonneg ha _) (fun i _ => w_le_one a _)
  · refine le_trans (sum_le_sum (g := fun _ => Ω) fun c hc =>
      h c (mem_of_mem_erase hc) (ne_of_mem_erase hc)) ?_
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hΩ
    have h1 : ((suppIn T).erase 0).card ≤ q ^ T.card := by
      rw [← Ntt.card_suppIn]; exact card_erase_le
    exact_mod_cast h1

end Groups
end
end Rejected
