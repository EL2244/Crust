import Aggregate.Circuit.Proof.Verifier.Ntt
import Aggregate.Unregistered.Statement.Key.Lg

open Finset

namespace Aggregate.Circuit.Unregistered.Lg

open Aggregate.Circuit.Ring Aggregate.Circuit.Unregistered

theorem zeta_order : orderOf (1753 : F) = 2 ^ 9 := by
  apply orderOf_eq_prime_pow
  · rw [show (2 : ℕ) ^ 8 = 256 from rfl, zeta_256]; decide
  · rw [show (2 : ℕ) ^ (8 + 1) = 512 from rfl]; exact zeta_512

theorem zeta_pow_ne_one (e : ℕ) (h0 : 0 < e) (h1 : e < 512) : (1753 : F) ^ e ≠ 1 :=
  pow_ne_one_of_lt_orderOf h0.ne' (by rw [zeta_order]; norm_num; exact h1)

theorem bitRev8_invol : ∀ u < 256, bitRev8 (bitRev8 u) = u ∧ bitRev8 u < 256 := by
  simp only [bitRev8]; decide +kernel

theorem sum_zeta (m : ℕ) : ∑ u ∈ range 256, zetaAt u ^ m = ∑ t ∈ range 256, (1753 : F) ^ ((2 * t + 1) * m) := by
  refine Finset.sum_nbij' bitRev8 bitRev8 (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu => ?_)
  · rw [Finset.mem_range] at hu ⊢; exact (bitRev8_invol u hu).2
  · rw [Finset.mem_range] at hu ⊢; exact (bitRev8_invol u hu).2
  · rw [Finset.mem_range] at hu; exact (bitRev8_invol u hu).1
  · rw [Finset.mem_range] at hu; exact (bitRev8_invol u hu).1
  · rw [zetaAt, ← pow_mul]

theorem geom_zero (w : F) (h256 : w ^ 256 = 1) (h1 : w ≠ 1) : ∑ t ∈ range 256, w ^ t = 0 := by
  have := geom_sum_mul w 256
  rw [h256, sub_self] at this
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)

theorem orth (j k : ℕ) (hj : j < 256) (hk : k < 256) :
    ∑ u ∈ range 256, zetaAt u ^ j * (zetaAt u)⁻¹ ^ k = if j = k then 256 else 0 := by
  have hinv : ∀ u, (zetaAt u)⁻¹ = zetaAt u ^ 511 := fun u => by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', zetaAt, ← pow_mul, mul_comm, pow_mul, zeta_512, one_pow]
  have e : ∀ u, zetaAt u ^ j * (zetaAt u)⁻¹ ^ k = zetaAt u ^ (j + 511 * k) := fun u => by
    rw [hinv, ← pow_mul, ← pow_add]
  simp_rw [e]
  rw [sum_zeta]
  split_ifs with hjk
  · subst hjk
    have : ∀ t, (1753 : F) ^ ((2 * t + 1) * (j + 511 * j)) = 1 := fun t => by
      rw [show (2 * t + 1) * (j + 511 * j) = 512 * ((2 * t + 1) * j) by ring, pow_mul, zeta_512, one_pow]
    simp_rw [this]; simp
  · have hsplit : ∀ t, (1753 : F) ^ ((2 * t + 1) * (j + 511 * k)) =
        (1753 : F) ^ (j + 511 * k) * ((1753 : F) ^ (2 * (j + 511 * k))) ^ t := fun t => by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, geom_zero, mul_zero]
    · rw [← pow_mul, show 2 * (j + 511 * k) * 256 = 512 * (j + 511 * k) by ring, pow_mul, zeta_512, one_pow]
    · rw [pow_eq_pow_mod _ zeta_512]
      apply zeta_pow_ne_one
      · have : (2 * (j + 511 * k)) % 512 ≠ 0 := by omega
        omega
      · exact Nat.mod_lt _ (by norm_num)

theorem prod_geom {R : Type} [CommRing R] (y : R) : ∀ n, ∏ i ∈ range n, (1 + y ^ 2 ^ i) = ∑ k ∈ range (2 ^ n), y ^ k
  | 0 => by simp
  | n + 1 => by
    rw [Finset.prod_range_succ, prod_geom y n, pow_succ, mul_two, Finset.sum_range_add, mul_add, mul_one,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_add, add_comm]

section
variable {R : Type} [CommRing R] [Algebra F R]

theorem lg_expand (r : R) (u : ℕ) :
    lg r u = algebraMap F R (256 : F)⁻¹ * ∑ k ∈ range 256, r ^ k * algebraMap F R ((zetaAt u)⁻¹ ^ k) := by
  rw [lg, prod_geom]
  simp_rw [mul_pow, map_pow]
  rfl

theorem coef_eq (a : V) (u : Fin 256) : a u = ∑ j : Fin 256, intt a j * zetaAt u ^ (j : ℕ) := by
  conv_lhs => rw [← ntt_intt a]
  rw [ntt_eq_eval]
  rfl

theorem inv256 : (256 : F)⁻¹ * 256 = 1 := by
  apply inv_mul_cancel₀; decide

theorem lg_weights (r : R) (a : V) :
    ∑ u : Fin 256, lg r u * algebraMap F R (a u) = valueAt r (intt a) := by
  have step : ∀ u : Fin 256, lg r u * algebraMap F R (a u) =
      algebraMap F R (256 : F)⁻¹ * ∑ k ∈ range 256, ∑ j : Fin 256,
        r ^ k * algebraMap F R (intt a j) * algebraMap F R (zetaAt u ^ (j : ℕ) * (zetaAt u)⁻¹ ^ k) := by
    intro u
    rw [lg_expand, coef_eq a u, map_sum, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_mul]; ring
  simp_rw [step]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have inner : ∀ k ∈ range 256, ∑ u : Fin 256, ∑ j : Fin 256,
      r ^ k * algebraMap F R (intt a j) * algebraMap F R (zetaAt u ^ (j : ℕ) * (zetaAt u)⁻¹ ^ k) =
      ∑ j : Fin 256, r ^ k * algebraMap F R (intt a j) * algebraMap F R (if (j : ℕ) = k then 256 else 0) := by
    intro k hk
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← map_sum, ← orth j k j.isLt (Finset.mem_range.1 hk),
      Finset.sum_range (fun u => zetaAt u ^ (j : ℕ) * (zetaAt u)⁻¹ ^ k)]
  rw [Finset.sum_congr rfl inner, Finset.sum_comm]
  have single : ∀ j : Fin 256, ∑ k ∈ range 256,
      r ^ k * algebraMap F R (intt a j) * algebraMap F R (if (j : ℕ) = k then 256 else 0) =
      r ^ (j : ℕ) * algebraMap F R (intt a j) * algebraMap F R 256 := by
    intro j
    rw [Finset.sum_eq_single (j : ℕ)]
    · rw [if_pos rfl]
    · intro k _ hk; rw [if_neg (Ne.symm hk), map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 j.isLt) h
  simp_rw [single]
  rw [valueAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : algebraMap F R (256 : F)⁻¹ * algebraMap F R 256 = 1 := by rw [← map_mul, inv256, map_one]
  linear_combination (r ^ (j : ℕ) * algebraMap F R (intt a j)) * this

theorem lg_linear (r : R) (n : ℕ) (ea : ℕ → R) (a : ℕ → V) :
    ∑ u : Fin 256, lg r u * ∑ x ∈ range n, ea x * algebraMap F R (a x u) =
      ∑ x ∈ range n, ea x * valueAt r (intt (a x)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← lg_weights r (a x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

theorem tree_exp : ∀ d < 8, ∀ u < 256, ((2 * bitRev8 u + 1) * 2 ^ (7 - d)) % 512 =
    ((2 * bitRev8 (u / 2 ^ (7 - d) / 2 * 2 ^ (8 - d)) + 1) * 2 ^ (7 - d) +
      if u / 2 ^ (7 - d) % 2 = 0 then 0 else 256) % 512 := by
  simp only [bitRev8]; decide +kernel

theorem tree_sign (d : ℕ) (hd : d < 8) (u : ℕ) (hu : u < 256) :
    (zetaAt u)⁻¹ ^ 2 ^ (7 - d) = (if u / 2 ^ (7 - d) % 2 = 0 then 1 else -1) *
      (zetaAt (u / 2 ^ (7 - d) / 2 * 2 ^ (8 - d)))⁻¹ ^ 2 ^ (7 - d) := by
  have h : zetaAt u ^ 2 ^ (7 - d) = (if u / 2 ^ (7 - d) % 2 = 0 then 1 else -1) *
      zetaAt (u / 2 ^ (7 - d) / 2 * 2 ^ (8 - d)) ^ 2 ^ (7 - d) := by
    rw [zetaAt, zetaAt, ← pow_mul, ← pow_mul, pow_eq_pow_mod _ zeta_512, tree_exp d hd u hu,
      ← pow_eq_pow_mod _ zeta_512, pow_add]
    split_ifs
    · ring
    · rw [zeta_256]; ring
  rw [inv_pow, inv_pow, h, mul_inv]
  split_ifs
  · rw [inv_one]
  · rw [inv_neg, inv_one]

theorem tree_level (r : R) (u : ℕ) (hu : u < 256) : ∀ d ≤ 8, lgTree r d (u / 2 ^ (8 - d)) =
    algebraMap F R (256 : F)⁻¹ * ∏ i ∈ Ico (8 - d) 8, (1 + (r * algebraMap F R (zetaAt u)⁻¹) ^ 2 ^ i)
  | 0, _ => by simp [lgTree]
  | d + 1, hd => by
    have ih := tree_level r u hu d (by omega)
    have e1 : 8 - (d + 1) = 7 - d := by omega
    have e2 : u / 2 ^ (7 - d) / 2 = u / 2 ^ (8 - d) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; congr 2; omega
    have e3 : ∏ i ∈ Ico (7 - d) 8, (1 + (r * algebraMap F R (zetaAt u)⁻¹) ^ 2 ^ i) =
        (1 + (r * algebraMap F R (zetaAt u)⁻¹) ^ 2 ^ (7 - d)) *
          ∏ i ∈ Ico (8 - d) 8, (1 + (r * algebraMap F R (zetaAt u)⁻¹) ^ 2 ^ i) := by
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega), show 7 - d + 1 = 8 - d by omega]
    have hs := congrArg (algebraMap F R) (tree_sign d (by omega) u hu)
    rw [e1, e3, mul_pow, ← map_pow, hs]
    simp only [lgTree]
    rw [e2] at *
    rw [ih]
    split_ifs
    · rw [one_mul]; ring
    · rw [map_mul, map_neg, map_one]; ring

theorem lg_tree (r : R) (u : ℕ) (hu : u < 256) : lgTree r 8 u = lg r u := by
  have := tree_level r u hu 8 le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one, ← Finset.range_eq_Ico] at this
  exact this

end

theorem lg_weights_all : LgWeights := fun _ _ _ r => ⟨lg_weights r, lg_tree r, lg_linear r⟩

end Aggregate.Circuit.Unregistered.Lg
