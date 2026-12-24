import Refine.RimeWider.Proof.Sums
/-! # The masks cancel -/
noncomputable section
namespace Refine.RimeWider.Session
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set slice_index vec_index fill_list slice_range vec_range vec_range_mut range_get drop_get splice_get replicate_get word_lt)
open AllLive.Tie.Steer (vec_put vec_put' rows_spec copy_spec)

open Finset
theorem scale_sum {ι : Type} (c : Rime.Challenge) (S : Finset ι) (v : ι → Vec 5 Fq) : ∑ i ∈ S, scale c (v i) = scale c (∑ i ∈ S, v i) := by
  funext p
  simp only [Finset.sum_apply, scale, ringMul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
theorem scale_sub (c : Rime.Challenge) (u v : Vec 5 Fq) : scale c u - scale c v = scale c (u - v) := by
  funext p
  simp only [Pi.sub_apply, scale, ringMul, ← Finset.sum_sub_distrib, mul_sub]
/-- Masks that the two parties of each pair share, added by the lesser and taken off by the greater, add up to zero. -/
theorem masks_cancel (S : Parties) (M : ℕ → ℕ → Vec 5 Fq) (h : ∀ i ∈ S, ∀ j ∈ S, M i j = M j i) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, (if i < j then 1 else -1 : ℤ) • M i j = 0 := by
  have e (i : ℕ) (hi : i ∈ S) : ∑ j ∈ S.erase i, (if i < j then 1 else -1 : ℤ) • M i j =
      ∑ j ∈ S, (if i < j then M i j else 0) - ∑ j ∈ S, if j < i then M j i else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase (a := i) S (by simp)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have ⟨h1, h2⟩ := Finset.mem_erase.1 hj
    by_cases c : i < j
    · rw [if_pos c, if_pos c, if_neg (by omega), one_smul, sub_zero]
    · rw [if_neg c, if_neg c, if_pos (by omega), h j h2 i hi, neg_smul, one_smul, zero_sub]
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_comm, sub_self]
theorem unit_of {n : ℕ} (h : 1 ≤ n) (h' : n < q) : (n : Fq)⁻¹ * n = 1 := by
  refine ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime n q).2 ?_)
  exact ((Nat.coprime_of_lt_prime (by omega) h' (by unfold q; norm_num))).symm
theorem cancels : Cancels := by
  intro φ g hρ hF S hS p a f lb k c σ h hf
  have ⟨l1, l2, _⟩ := (tame hρ).L
  have two : 2 ^ g.ρ.grid ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by rcases (tame hρ).grid with c | c <;> omega)
  have pos : 1 ≤ 2 ^ g.ρ.grid := Nat.one_le_two_pow
  have uD := unit_of (n := g.ρ.D) (Nat.mul_pos pos l1) ((Nat.mul_le_mul two l2).trans_lt (by unfold q; norm_num))
  have u2 := unit_of pos (two.trans_lt (by unfold q; norm_num))
  have r (i : ℕ) (hi : i ∈ S) : (a i).response φ (f i) k c = modq ((f i).y k).1 + scale c (f i).x +
      ∑ j ∈ S.erase i, (if i < j then 1 else -1 : ℤ) • tens 5 (φ.H "mask" [(a i).key j, lb, le 2 k] 12800) 0 := by
    obtain ⟨h1, h2, h3, -⟩ := h i hi
    rw [Signer.response, h1, h2, h3]
  rw [Finset.sum_congr rfl r, Finset.sum_add_distrib, Finset.sum_add_distrib,
    masks_cancel S (fun i j => tens 5 (φ.H "mask" [(a i).key j, lb, le 2 k] 12800) 0) (fun i hi j hj => by rw [(h i hi).2.2.2.2 j hj]),
    add_zero, scale_sum, add_sub_assoc, scale_sub, hf]
  refine congrArg (fun v => _ + scale c v) (funext fun x => ?_)
  have s : ∑ i ∈ S, (share φ g.ρ p i S).1 x = g.ρ.L * σ x := by
    have := congrArg (fun y : Pair => y.1 x) (adds φ g.ρ hρ hF S hS p)
    simpa only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] using this
  have t : (∑ i ∈ S, (f i).x) x = (g.ρ.D : Fq)⁻¹ * ((g.ρ.L * σ x : ℤ) : Fq) := by
    rw [Finset.sum_apply, ← s, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).2.2.2.1]; rfl
  have d : ((σ x : ℤ) : Fq) = 2 ^ g.ρ.grid * ((σ x / 2 ^ g.ρ.grid : ℤ) : Fq) + ((σ x % 2 ^ g.ρ.grid : ℤ) : Fq) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod (σ x) (2 ^ g.ρ.grid)]
    push_cast; rfl
  rw [Pi.sub_apply, t, Pi.smul_apply, smul_eq_mul, modq, modq]
  rw [Row.D] at uD ⊢
  push_cast at uD u2 ⊢
  rw [d]
  generalize ((2 : Fq) ^ g.ρ.grid * (g.ρ.L : Fq))⁻¹ = A at uD ⊢
  generalize ((2 : Fq) ^ g.ρ.grid)⁻¹ = B at u2 ⊢
  generalize ((σ x / 2 ^ g.ρ.grid : ℤ) : Fq) = u, ((σ x % 2 ^ g.ρ.grid : ℤ) : Fq) = v, (2 : Fq) ^ g.ρ.grid = t, (g.ρ.L : Fq) = l at uD u2 ⊢
  linear_combination (u + B * v) * uD - A * l * v * u2
end Refine.RimeWider.Session
