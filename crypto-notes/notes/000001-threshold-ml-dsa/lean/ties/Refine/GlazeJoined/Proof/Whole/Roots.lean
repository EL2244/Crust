import Refine.GlazeJoined.Proof.Whole.Columns
import Refine.GlazeJoined.Proof.Roots
import Refine.GlazeJoined.Proof.Prove.Text
/-! # Sums over the roots of X^256 + 1 -/
noncomputable section
namespace Refine.GlazeJoined.Whole
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange part bits element octet many sample)

def ev (a : ℕ → ℤ) (x : F) : F := ∑ t ∈ range 256, (a t : F) * x ^ t
theorem ev_list (l : List ℤ) (h : l.length = 256) (x : F) : eval (residues l) x = ev (l[·]!) x := by
  rw [eval, residues, List.length_map, h]
  refine sum_congr rfl fun t m => ?_
  have := mem_range.1 m
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; omega), List.getElem_map]
  simp only [getElem!_pos l t (by omega)]
theorem zeta_ne (j : ℕ) : zeta j ≠ 0 := fun e => by
  have := zeta_pow j
  rw [e, zero_pow (by norm_num)] at this
  exact absurd this (by decide +kernel)
theorem inv_pow' {x : F} (h : x ^ 256 = -1) : x⁻¹ ^ 256 = -1 := by rw [inv_pow, h, inv_neg, inv_one]
theorem orth {s t : ℕ} (hs : s < 256) (ht : t < 256) : ∑ j ∈ range 256, zeta j ^ s * (zeta j)⁻¹ ^ t = if s = t then 256 else 0 := by
  split_ifs with e
  · rw [sum_congr rfl fun j _ => by rw [e, ← mul_pow, mul_inv_cancel₀ (zeta_ne j), one_pow]]; simp
  · have pr : IsPrimitiveRoot (Rel.psi ^ 2) 256 := by
      have := root_primitive.pow (by norm_num) (show 2 ^ 17 = 512 * 256 by norm_num)
      rwa [Rel.psi, ← pow_mul]
    have iv (j : ℕ) : (zeta j)⁻¹ = zeta j ^ 511 := (eq_inv_of_mul_eq_one_left (by
      rw [← pow_succ, show 511 + 1 = 256 * 2 by norm_num, pow_mul, zeta_pow]; norm_num)).symm
    have one (j : ℕ) : zeta j ^ s * (zeta j)⁻¹ ^ t = Rel.psi ^ (s + 511 * t) * ((Rel.psi ^ 2) ^ (s + 511 * t)) ^ j := by
      rw [iv, ← pow_mul, ← pow_add, show zeta j = Rel.psi ^ (2 * j + 1) from rfl, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have ne : (Rel.psi ^ 2) ^ (s + 511 * t) - 1 ≠ 0 := sub_ne_zero.2 fun q => e (by have := (pr.pow_eq_one_iff_dvd _).1 q; omega)
    have := geom_sum_mul ((Rel.psi ^ 2) ^ (s + 511 * t)) 256
    rw [pow_right_comm _ _ 256, pr.pow_eq_one, one_pow, sub_self] at this
    simp only [one, ← mul_sum, (mul_eq_zero.1 this).resolve_right ne, mul_zero]
theorem parseval (a b : ℕ → ℤ) : ∑ j ∈ range 256, ev a (zeta j) * ev b (zeta j)⁻¹ = 256 * ∑ t ∈ range 256, (a t : F) * b t := by
  simp only [ev, sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm, sum_congr rfl fun t ht => by
    rw [sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _, ← mul_sum, orth (mem_range.1 hs) (mem_range.1 ht), mul_ite, mul_zero], sum_ite_eq, if_pos hs, mul_comm]
theorem ev_fin (a : Fips204.R) (x : F) : ev (a.toList[·]!) x = ∑ k : Fin 256, ((a[k] : ℤ) : F) * x ^ k.val := by
  rw [ev, sum_range]
  exact sum_congr rfl fun k _ => by rw [getElem!_pos _ _ (by rw [Vector.length_toList]; exact k.isLt), Vector.getElem_toList]; rfl
theorem ev_product (a b : Fips204.R) {x : F} (h : x ^ 256 = -1) : ev ((Mldsa.intProduct a b).toList[·]!) x = ev (a.toList[·]!) x * ev (b.toList[·]!) x := by
  simp only [ev_fin, Mldsa.intProduct, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => (sum_equiv (Equiv.addRight e) (by simp) fun d _ => ?_).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have := d.isLt; have := e.isLt
  by_cases q : d.val + e.val < 256
  · rw [if_pos (by rw [Fin.le_def, Fin.val_add]; omega), Fin.val_add, Nat.mod_eq_of_lt q, pow_add]; ring
  · have v : (d + e).val = d.val + e.val - 256 := by rw [Fin.val_add]; omega
    have : x ^ d.val * x ^ e.val = -x ^ (d + e).val := by rw [← pow_add, v, ← neg_one_mul, ← h, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [if_neg (by rw [Fin.le_def]; omega), Int.cast_neg, mul_mul_mul_comm, this]; ring
theorem ev_adjoined (k : List ℤ) {x : F} (h : x ^ 256 = -1) :
    ev ((adjoined k).toList[·]!) x = (k[0]! : ℤ) + ∑ t ∈ Ico 1 128, (x ^ t + x⁻¹ ^ t) * (k[t]! : ℤ) := by
  have x0 : x ≠ 0 := fun e => by rw [e, zero_pow (by norm_num)] at h; exact absurd h (by decide +kernel)
  have get (t : ℕ) (ht : t < 256) : (adjoined k).toList[t]! = if t < 128 then k[t]! else if t = 128 then 0 else -k[256 - t]! := by
    rw [getElem!_pos _ _ (by rw [Vector.length_toList]; exact ht), Vector.getElem_toList, adjoined, Vector.getElem_ofFn]
  rw [ev, sum_congr rfl fun t m => by rw [get t (mem_range.1 m)], range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 129 by omega) (by omega),
    sum_Ico_succ_top (show 0 ≤ 128 by omega), sum_eq_sum_Ico_succ_bot (show 0 < 128 by omega), if_pos (by omega), if_neg (by omega), if_pos rfl]
  simp only [add_mul, sum_add_distrib, pow_zero, mul_one, Int.cast_zero, zero_mul, add_zero, zero_add, add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) (sum_congr rfl fun t m => by rw [if_pos (mem_Ico.1 m).2, mul_comm]) ?_)
  refine sum_bij' (fun t _ => 256 - t) (fun t _ => 256 - t) (fun t m => ?_) (fun t m => ?_) (fun t m => ?_) (fun t m => ?_) fun t m => ?_
  all_goals have := mem_Ico.1 m
  · exact mem_Ico.2 (by omega)
  · exact mem_Ico.2 (by omega)
  · show 256 - (256 - t) = t; omega
  · show 256 - (256 - t) = t; omega
  · have : x ^ t = -x⁻¹ ^ (256 - t) := by
      rw [inv_pow, ← neg_one_mul, ← h, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ x0), ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [if_neg (by omega), if_neg (by omega), this, Int.cast_neg]; ring
theorem hat_get (k : List ℤ) {j : ℕ} (h : j < 128) : (hat k).getD j 0 = ev ((adjoined k).toList[·]!) (zeta j) := by
  rw [hat, getD_rng _ _ h, ev_list _ (Vector.length_toList ..)]
theorem two_five_six : (256 : F) ≠ 0 := by decide +kernel
/-- The inner product of kappa c with f, from the values at 128 roots. -/
theorem half_parseval (k : List ℤ) (c : Fips204.R) (f : ℕ → ℤ) : let C := ev (c.toList[·]!)
    ∑ j ∈ range 128, (hat k).getD j 0 * ((C (zeta j) * ev f (zeta j)⁻¹ + C (zeta j)⁻¹ * ev f (zeta j)) / 256) =
      ∑ t ∈ range 256, (((Mldsa.intProduct (adjoined k) c).toList[t]! : ℤ) : F) * f t := by
  intro C
  apply mul_left_cancel₀ two_five_six
  rw [← parseval, mul_sum, show range 256 = range (128 + 128) from rfl, sum_range_add, ← sum_range_reflect (fun j => _ * ev f (zeta (128 + j))⁻¹) 128, ← sum_add_distrib]
  refine sum_congr rfl fun j m => ?_
  have m := mem_range.1 m
  have z := zeta_pow j
  rw [show 128 + (128 - 1 - j) = 255 - j by omega, zeta_inv j (by omega), inv_inv, ev_product _ _ z, ev_product _ _ (inv_pow' z), hat_get k m,
    ev_adjoined k (inv_pow' z), ev_adjoined k z, inv_inv, mul_left_comm, mul_div_cancel₀ _ two_five_six]
  simp only [add_comm ((zeta j)⁻¹ ^ _), C]; ring
theorem sq_cast (l : List ℤ) (n : ℕ) (h : l.length = n) : ((Glaze.sq l : ℤ) : F) = ∑ t ∈ range n, ((l[t]! : ℤ) : F) * (l[t]! : ℤ) := by
  rw [Glaze.sq, sum_list l 0, h, Int.cast_sum]
  exact sum_congr rfl fun t m => by rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD, Int.cast_pow, sq]; rfl
theorem pad_sum (k : List ℤ) (c : Fips204.R) : let C := ev (c.toList[·]!)
    ∑ j ∈ range 128, C (zeta j) * C (zeta j)⁻¹ / 128 * ((hat k).getD j 0 * (hat k).getD j 0) = (Glaze.sq (Mldsa.intProduct (adjoined k) c).toList : ℤ) := by
  intro C
  rw [sq_cast _ 256 (Vector.length_toList ..), ← half_parseval]
  refine sum_congr rfl fun j m => ?_
  have z := zeta_pow j
  have two : (2 : F) ≠ 0 := by decide +kernel
  rw [ev_product _ _ z, ev_product _ _ (inv_pow' z), hat_get k (mem_range.1 m), ev_adjoined k (inv_pow' z), ev_adjoined k z, inv_inv,
    show (256 : F) = 2 * 128 by norm_num, ← div_div]
  simp only [add_comm ((zeta j)⁻¹ ^ _), C]
  generalize (128 : F) = u
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination (-(ev (c.toList[·]!) (zeta j) * ev (c.toList[·]!) (zeta j)⁻¹ * u⁻¹ * ((k[0]! : ℤ) + ∑ t ∈ Ico 1 128, (zeta j ^ t + (zeta j)⁻¹ ^ t) * (k[t]! : ℤ)) ^ 2)) *
    mul_inv_cancel₀ two
/-- What split takes, and what it leaves, add up to the value. -/
theorem split_sum (R n : ℕ) (x : ℤ) : ∑ i ∈ range n, (weight R i : ℤ) * ((split R n x).1[i]! : ℕ) + (split R n x).2 = x := by
  induction n with
  | zero => simp [split]
  | succ n ih =>
    have l := (Prover.split_length R n x).1
    unfold split at ih l ⊢
    rw [List.range_succ, List.foldl_concat, sum_range_succ]
    generalize List.foldl _ _ _ = p at ih l ⊢
    obtain ⟨u, v⟩ := p
    dsimp only at ih l ⊢
    have old (b : ℕ) : ∑ i ∈ range n, (weight R i : ℤ) * ((u ++ [b])[i]! : ℕ) = ∑ i ∈ range n, (weight R i : ℤ) * (u[i]! : ℕ) :=
      sum_congr rfl fun i m => by simp [List.getElem?_append_left (l ▸ mem_range.1 m)]
    split <;> simp only [old] <;> simp [← l] <;> simp only [l] <;> simp at ih <;> linarith
theorem split_cast {R n : ℕ} {x : ℤ} (h : (split R n x).2 = 0) : ∑ i ∈ range n, (weight R i : F) * ((split R n x).1[i]! : ℕ) = x := by
  have := congrArg (Int.cast : ℤ → F) (split_sum R n x)
  rwa [h, add_zero, Int.cast_sum, sum_congr rfl fun i _ => by rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]] at this

end Refine.GlazeJoined.Whole
