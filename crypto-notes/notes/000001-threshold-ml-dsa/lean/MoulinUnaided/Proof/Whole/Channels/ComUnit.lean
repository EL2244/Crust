import Moulin.Proof.Engine.FactsStrandRing
import Moulin.Proof.Engine.FactsUnitCore
import MoulinUnaided.Whole.Commit.Scheme
open Moulin.Engine Moulin.Engine.Facts
noncomputable section
namespace MoulinUnaided.Whole.LatticeCommit
open Classical Finset Moulin.Engine.Facts Moulin.Engine.Facts.Short
variable {K : Type}

theorem prime_p : p.Prime := by norm_num
theorem powers_reach : ∀ k : Fin 128, ∃ t : Fin 128, 509 ^ t.val % 512 = 1 + 4 * k.val := by decide +kernel

theorem zero_of_hom [_root_.Field K] [CharP K p] (f : R 256 →+* K) (y : R 256) (hs : sizeN y ≤ 1) (h0 : f y = 0) : y = 0 := by
  have : Fact p.Prime := ⟨prime_p⟩
  obtain ⟨α, hα⟩ : ∃ α, α = f (rt 256) := ⟨_, rfl⟩
  have h256 : α ^ 256 = -1 := by rw [hα, ← map_pow, rt_pow_n, map_neg, map_one]
  have h512 : α ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, h256, neg_one_sq]
  obtain ⟨ν, hν⟩ : ∃ ν, ν = α ^ 4 := ⟨_, rfl⟩
  have h64 : ν ^ 64 = -1 := by rw [hν, ← pow_mul, h256]
  have h128 : ν ^ 128 = 1 := by rw [hν, ← pow_mul, h512]
  have hne : ν ^ 64 ≠ 1 := fun h => by
    have h2 : ((2 : ℕ) : K) = 0 := by push_cast; linear_combination h64 - h
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff K p _).mp h2)
    norm_num at this
  have hord : orderOf ν = 128 := orderOf_eq_prime_pow (p := 2) (n := 6) hne h128
  have maps (t : ℕ) : ∃ g : R 256 →+* K, g y = 0 ∧ g (rt 256) = α ^ p ^ t := by
    induction t with
    | zero => exact ⟨f, h0, by rw [pow_zero, pow_one, hα]⟩
    | succ t ih =>
      obtain ⟨g, hg, hr⟩ := ih
      exact ⟨(frobenius K p).comp g, by rw [RingHom.comp_apply, hg, map_zero],
        by rw [RingHom.comp_apply, hr, frobenius_def, ← pow_mul, ← pow_succ]⟩
  have turns (k : Fin 128) : ∃ g : R 256 →+* K, g y = 0 ∧ g (rt 256) = α * ν ^ (k : ℕ) := by
    obtain ⟨t, ht⟩ := powers_reach k
    obtain ⟨g, hg, hr⟩ := maps t
    refine ⟨g, hg, ?_⟩
    rw [hr, pow_eq_pow_mod _ h512, Nat.pow_mod, show p % 512 = 509 from rfl, ht, hν, ← pow_mul, pow_add, pow_one]
  have hsum : (fun m : Fin 128 => α ^ (m : ℕ) * ((c y m : K) + c y (128 + m) * α ^ 128)) = 0 := by
    refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun t : Fin 128 => ν ^ (t : ℕ))
      (fun a b h => Fin.ext (pow_injOn_Iio_orderOf (a.isLt.trans_eq hord.symm) (b.isLt.trans_eq hord.symm) h)) fun t => ?_
    obtain ⟨g, hg, hr⟩ := turns t
    rw [hom_apply, hr] at hg
    rw [← hg, (sum_range_mul 128 2 fun i => (c y i : K) * (α * ν ^ (t : ℕ)) ^ i :), sum_range]
    refine sum_congr rfl fun m _ => ?_
    have h1 : (ν ^ (t : ℕ)) ^ 128 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h128, one_pow]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, mul_zero, mul_one, mul_pow, pow_add, h1]
    ring
  have hα0 : α ≠ 0 := fun h => by simp [h] at h256
  have part (m : ℕ) (hm : m < 128) : c y m = 0 ∧ c y (128 + m) = 0 := by
    have h := (mul_eq_zero.mp (congrFun hsum ⟨m, hm⟩)).resolve_left (pow_ne_zero _ hα0)
    have hς : (α ^ 128) ^ 2 = -1 := by rw [← pow_mul, h256]
    have hK : ((c y m ^ 2 + c y (128 + m) ^ 2 : ℤ) : K) = 0 := by
      push_cast
      linear_combination (c y m - c y (128 + m) * α ^ 128 : K) * h + (c y (128 + m) : K) ^ 2 * hς
    have hd := (CharP.intCast_eq_zero_iff K p _).mp hK
    have h1 := (natAbs_le_sizeN y m).trans hs
    have h2 := (natAbs_le_sizeN y (128 + m)).trans hs
    generalize c y m = a at hd h1 ⊢
    generalize c y (128 + m) = b at hd h2 ⊢
    have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | norm_num at hd
  refine Facts.ext fun i hi => ?_
  rw [c_zero]
  rcases lt_or_ge i 128 with h | h
  · exact (part i h).1
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (part m (by omega)).2

theorem unit_256 (y : R 256) (hs : sizeN y ≤ 1) (h0 : y ≠ 0) : ∃ u : R 256, (p : R 256) ∣ y * u - 1 := by
  by_contra hno
  have hI : Ideal.span {y, (p : R 256)} ≠ ⊤ := fun h => by
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (h ▸ Submodule.mem_top : (1 : R 256) ∈ Ideal.span {y, (p : R 256)})
    exact hno ⟨a, -b, by linear_combination hab⟩
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ hI
  let _ : _root_.Field (R 256 ⧸ M) := Ideal.Quotient.field M
  have hz (x : R 256) (hx : x ∈ ({y, (p : R 256)} : Set (R 256))) : Ideal.Quotient.mk M x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span hx))
  have hpK : (p : R 256 ⧸ M) = 0 := by rw [← map_natCast (Ideal.Quotient.mk M)]; exact hz _ (by simp)
  have : CharP (R 256 ⧸ M) p := (CharP.charP_iff_prime_eq_zero prime_p).mpr hpK
  exact h0 (zero_of_hom (Ideal.Quotient.mk M) y hs (hz _ (by simp)))

theorem units (y : O) (hy : In 64 y) (hs : size y ≤ 1) (h0 : y ≠ 0) : ∃ u, In 64 u ∧ (p : O) ∣ y * u - 1 := by
  have h : 256 * 64 = 16384 := by norm_num
  have hd : 64 ∣ 16384 := by norm_num
  obtain ⟨z, hz⟩ : ∃ z : R 256, z = ofCo 256 fun m => co y (64 * m) := ⟨_, rfl⟩
  have hup : Facts.up h z = y := by
    refine Facts.ext fun i hi => ?_
    rw [c_up, hz, c_ofCo, ← co_eq]
    by_cases hi' : 64 ∣ i
    · rw [if_pos hi', if_pos (by omega), Nat.mul_div_cancel' hi']
    · rw [if_neg hi', (In_iff hd).mp hy i hi']
  obtain ⟨u, w, hw⟩ := unit_256 z (sizeN_le_iff.mpr fun i => by
    rw [hz, c_ofCo]
    split_ifs
    · exact (natAbs_le_size _ _).trans hs
    · simp) fun hz0 => h0 (by rw [← hup, hz0, map_zero])
  refine ⟨Facts.up h u, (In_iff hd).mpr fun i hi => by rw [co_eq, c_up, if_neg hi], Facts.up h w, ?_⟩
  rw [← hup, ← map_mul, ← map_one (Facts.up h), ← map_sub, hw, map_mul, map_natCast]
end MoulinUnaided.Whole.LatticeCommit
