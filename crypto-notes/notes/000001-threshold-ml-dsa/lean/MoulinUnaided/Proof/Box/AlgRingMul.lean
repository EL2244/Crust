import Common.Tools.RingConj
import MoulinUnaided.Proof.Box.AlgRingRoot
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Alg
open Finset Shared.Games
open Shared.Gauss (times conj)
variable {n : ℕ}

theorem divNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, e))
theorem modNat_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, e))
theorem pair_div_mod (i : Fin (n * 256)) : finProdFinEquiv (i.divNat, i.modNat) = i :=
  finProdFinEquiv.apply_symm_apply i

section
variable {S : Type} [AddCommGroup S] [Module Fp S]
theorem ntt_add (a b : Fin 256 → S) : ntt (a + b) = ntt a + ntt b := by
  funext k; simp only [ntt, Pi.add_apply, smul_add, sum_add_distrib]
theorem ntt_smul (c : Fp) (a : Fin 256 → S) : ntt (c • a) = c • ntt a := by
  funext k; simp only [ntt, Pi.smul_apply, smul_sum, smul_comm c]
theorem ntt_sum {ι : Type} (s : Finset ι) (a : ι → Fin 256 → S) : ntt (∑ j ∈ s, a j) = ∑ j ∈ s, ntt (a j) := by
  funext k; simp only [ntt, Finset.sum_apply, smul_sum]; exact sum_comm
theorem poly_ntts (v : Vec n S) (j : Fin n) : poly (ntts v) j = ntt (poly v j) := by
  funext k; simp only [poly, ntts, divNat_pair, modNat_pair]
theorem intts_ntts (v : Vec n S) : intts (ntts v) = v := by
  funext c; rw [intts, poly_ntts, intt_ntt, poly, pair_div_mod]
omit [AddCommGroup S] [Module Fp S] in
theorem turned_pair (v : Vec n S) (j : Fin n) (k : Fin 256) :
    turned v (finProdFinEquiv (j, k)) = poly v j k.rev := by
  simp only [turned, poly, divNat_pair, modNat_pair]
end

theorem slot_pow (k : Fin 256) : (psi ^ (2 * k.val + 1)) ^ 256 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, psi_half]
  exact Odd.neg_one_pow ⟨k, rfl⟩
theorem shift_pow {x : Fp} (hx : x ^ 256 = -1) (y : Fp) (m e : Fin 256) :
    x ^ ((m + e : Fin 256) : ℕ) * (if e ≤ m + e then y else -y) = x ^ (m : ℕ) * y * x ^ (e : ℕ) := by
  have hm := m.isLt
  have he := e.isLt
  rw [mul_right_comm, ← pow_add]
  by_cases h : (m : ℕ) + e < 256
  · have h1 : ((m + e : Fin 256) : ℕ) = m + e := by rw [Fin.val_add]; omega
    rw [if_pos (by rw [Fin.le_def]; omega), h1]
  · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
    rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, hx]
    ring
theorem ntt_mul (a b : Fin 256 → Fp) (k : Fin 256) :
    ntt (fun m => ∑ e, (if e ≤ m then a (m - e) else -a (m - e)) * b e) k = ntt a k * ntt b k := by
  simp only [ntt, smul_eq_mul, pow_mul _ (2 * k.val + 1), mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [← mul_assoc, shift_pow (slot_pow k)]
  ring
theorem ntt_times (a b : Fin 256 → ℤ) (k : Fin 256) :
    ntt (fun m => (times a b m : Fp)) k = ntt (fun m => (a m : Fp)) k * ntt (fun m => (b m : Fp)) k := by
  rw [← ntt_mul]
  simp only [times, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_neg]
theorem ntt_ringMul (a : Fin 256 → ℤ) (v : Vec n ℤ) (j : Fin n) (k : Fin 256) :
    ntt (fun m => ((ringMul a v j m : ℤ) : Fp)) k = ntt (fun m => (a m : Fp)) k * ntt (fun m => (part v j m : Fp)) k :=
  ntt_times a (part v j) k
theorem slot_rev (k : Fin 256) : psi ^ (2 * k.rev.val + 1) = psi⁻¹ ^ (2 * k.val + 1) := by
  have hk := k.2
  rw [inv_pow]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_add, Fin.val_rev, show 2 * (256 - (k.val + 1)) + 1 + (2 * k.val + 1) = 512 by omega, psi_full]
theorem ntt_conj (a : Fin 256 → ℤ) (k : Fin 256) :
    ntt (fun m => (conj a m : Fp)) k = ntt (fun m => (a m : Fp)) k.rev := by
  simp only [ntt, smul_eq_mul, pow_mul _ (2 * _ + 1), slot_rev]
  rw [← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.neg_apply, conj, neg_eq_zero, neg_neg]
  split_ifs with h
  · simp [h]
  · have h1 : (-m).val + m.val = 256 := by
      have := m.2; have : m.val ≠ 0 := fun e => h (Fin.ext e)
      rw [Fin.val_neg, if_neg h]; omega
    have h2 : (psi ^ (2 * k.val + 1)) ^ (-m).val * (psi ^ (2 * k.val + 1)) ^ m.val = -1 := by
      rw [← pow_add, h1, slot_pow]
    have h3 : (psi ^ (2 * k.val + 1)) ^ m.val ≠ 0 := pow_ne_zero _ (pow_ne_zero _ psi_ne)
    rw [inv_pow, inv_pow, eq_div_of_mul_eq h3 h2]
    push_cast; ring

theorem slots_apply (a b : Fp) (x y : Both Fp) (k : Fin 256) : slots a b x y k =
    a * ∑ j, ntt (poly x.1 j) k * ntt (poly y.1 j) k.rev + b * ∑ j, ntt (poly x.2 j) k * ntt (poly y.2 j) k.rev := by
  simp only [slots, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, poly, Pi.mul_apply, turned, ntts,
    divNat_pair, modNat_pair]
theorem _root_.MoulinUnaided.Box.pairs : Pairs := fun a b x s => by
  funext k
  have e : (fun k => (paired a b x s k : Fp)) =
      (a : Fp) • ∑ j, (fun k => (times (part x.1 j) (conj (part s.1 j)) k : Fp)) +
      (b : Fp) • ∑ j, fun k => (times (part x.2 j) (conj (part s.2 j)) k : Fp) := by
    funext k
    simp only [paired, Int.cast_add, Int.cast_mul, Int.cast_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [e, ntt_add, ntt_smul, ntt_smul, ntt_sum, ntt_sum, slots_apply]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ntt_times, ntt_conj]
  rfl
theorem _root_.MoulinUnaided.Box.meets : Meets := fun A s qm j k => by
  have e : poly (opened A s qm) j =
      ∑ e, (fun m => ((ringMul (fun k => (A j e k).valMinAbs) s.1 e m : ℤ) : Fp)) + poly (rest s qm) j := by
    funext m
    simp only [poly, opened, rest, divNat_pair, modNat_pair, Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
      Pi.add_apply, Finset.sum_apply, add_assoc]
  rw [e, ntt_add, ntt_sum, Pi.add_apply, Finset.sum_apply]
  simp only [ntt_ringMul]
  rfl
end MoulinUnaided.Box.Alg
namespace MoulinUnaided.Box
export MoulinUnaided.Box.Alg (divNat_pair modNat_pair pair_div_mod ntt_add ntt_smul ntt_sum intts_ntts turned_pair ntt_times ntt_conj slots_apply)
export Common.Negacyclic (sum_places)
end MoulinUnaided.Box
