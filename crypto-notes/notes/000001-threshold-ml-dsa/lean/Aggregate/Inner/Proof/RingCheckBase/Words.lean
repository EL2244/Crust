import Aggregate.Inner.Proof.Verifier.Reg
import Aggregate.Inner.Statement.RingCheckBase

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

theorem sum_testBit : ∀ (n x : ℕ),
    ∑ z ∈ range n, (if x.testBit z then 2 ^ z else 0) = x % 2 ^ n := fun n x => by
  rw [← sum_set_bits n (x % 2 ^ n) (Nat.mod_lt _ (by positivity))]
  exact sum_congr rfl fun z hz => by simp [Nat.testBit_mod_two_pow, mem_range.1 hz]

theorem eps_le : eps 0 ≤ eps 1 ∧ 10 * eps 1 ≤ 17 * eps 0 := by
  rw [eps_eq, eps_eq]
  norm_num [classSize, prime]

theorem charF (π : Fin 2) : CharP (F π) (prime π) :=
  charP_of_injective_algebraMap (algebraMap (ZMod (prime π)) (F π)).injective _

theorem intCast_eq_zero (π : Fin 2) (z : ℤ) : (z : F π) = 0 ↔ (prime π : ℤ) ∣ z :=
  haveI := charF π
  CharP.intCast_eq_zero_iff (F π) (prime π) z

theorem inv32_mul (π : Fin 2) : 32 * inv32 π = 1 := by
  have h : ((32 * -(((prime π - 1) / 32 : ℕ) : ℤ) - 1 : ℤ) : F π) = 0 :=
    (intCast_eq_zero π _).2 (by fin_cases π <;> norm_num [prime])
  unfold inv32
  rw [← sub_eq_zero, ← h]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_one,
    Int.cast_ofNat]

theorem point_zero {A : Type} [Zero A] {m : ℕ} : point (0 : Fin m → A) = 0 := by
  funext k; simp [point]

theorem point_of_lt {A : Type} [Zero A] {m k : ℕ} (d : Fin m → A) (h : k < m) :
    point d k = d ⟨k, h⟩ := dif_pos h

theorem point_of_le {A : Type} [Zero A] {m k : ℕ} (d : Fin m → A) (h : m ≤ k) : point d k = 0 :=
  dif_neg (by omega)

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem bit_wordOf (x : ℕ) (z : Fin 64) : bit β (wordOf β x) z = if x.testBit z then 1 else 0 := by
  unfold bit wordOf
  rw [map_sum, Finsupp.finsetSum_apply, sum_eq_single z]
  · split <;> simp
  · intro y _ hy; split <;> simp [hy]
  · simp

theorem wordNat_wordOf (x : ℕ) : wordNat β (wordOf β x) = x % 2 ^ 64 := by
  rw [← sum_testBit, ← Fin.sum_univ_eq_sum_range (fun z => if x.testBit z then 2 ^ z else 0)]
  refine sum_congr rfl fun z _ => ?_
  rw [bit_wordOf]; split <;> simp [ZMod.val_one]

theorem wordOf_wordNat (w : K) : wordOf β (wordNat β w) = w :=
  wordNat_injective β (by rw [wordNat_wordOf, Nat.mod_eq_of_lt (wordNat_lt β w)])

theorem wordNat_zero : wordNat β (0 : K) = 0 := by simp [wordNat, bit]

theorem limb_zero (h : ℕ) : limb β (0 : K) h = 0 := by simp [limb, wordNat_zero]

theorem limb_pair {x y : ℕ} (hx : x < 2 ^ 23) (hy : y < 2 ^ 23) :
    limb β (wordOf β (x + 2 ^ 32 * y)) 0 = x ∧ limb β (wordOf β (x + 2 ^ 32 * y)) 1 = y := by
  unfold limb
  rw [wordNat_wordOf]
  constructor <;> omega

theorem readF_zero (π : Fin 2) : readF β π 0 = 0 := by simp [readF, limb_zero]

theorem prime_lt (π : Fin 2) : prime π < 2 ^ 23 := by fin_cases π <;> norm_num [prime]

theorem exists_coords (π : Fin 2) (v : F π) :
    ∃ c : ℕ → ℕ, (∀ t, c t < 2 ^ 23) ∧ v = ∑ t ∈ range 9, (c t : F π) * AdjoinRoot.root _ ^ t := by
  haveI : NeZero (prime π) := ⟨(prime_prime π).ne_zero⟩
  set g := AdjoinRoot.modByMonicHom (modF_monic π) v with hg
  have h1 : AdjoinRoot.mk _ g = v := AdjoinRoot.mk_leftInverse (modF_monic π) v
  have hd : g.natDegree < 9 := by
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective v
    rw [hg, AdjoinRoot.modByMonicHom_mk]
    have h9 : (X ^ 9 - C 2 : (ZMod (prime π))[X]).natDegree = 9 := natDegree_X_pow_sub_C
    have := natDegree_modByMonic_lt f (modF_monic π) (fun e => by rw [e] at h9; simp at h9)
    rwa [h9] at this
  refine ⟨fun t => (g.coeff t).val, fun t => (ZMod.val_lt _).trans (prime_lt π), ?_⟩
  rw [← h1]
  conv_lhs => rw [g.as_sum_range' 9 hd, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  congr 1
  conv_lhs => rw [← ZMod.natCast_zmod_val (g.coeff t), map_natCast]

theorem exists_read (π : Fin 2) (v : F π) : ∃ ws : Fin 5 → K, readF β π (point ws) = v := by
  obtain ⟨c, hc, rfl⟩ := exists_coords π v
  refine ⟨fun w => wordOf β (c (2 * w) + 2 ^ 32 * c (2 * w + 1)), sum_congr rfl fun t ht => ?_⟩
  have ht' := mem_range.1 ht
  rw [point_of_lt _ (by omega : t / 2 < 5)]
  have := limb_pair β (hc (2 * (t / 2))) (hc (2 * (t / 2) + 1))
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [h, this.1, show 2 * (t / 2) = t by omega]
  · rw [h, this.2, show 2 * (t / 2) + 1 = t by omega]

omit [Algebra (ZMod 2) K] in
theorem items_zero {a b : ℕ} (m : Read K a b) (π : Fin 2) {j : ℕ}
    (h : (if π = 0 then a else b) ≤ j) : m.items π j = 0 := by
  unfold Read.items
  split <;> rename_i hπ
  · rw [if_pos hπ] at h; rw [point_of_le _ h, point_zero]
  · rw [if_neg hπ] at h; rw [point_of_le _ h, point_zero]

theorem read_zero {a b : ℕ} (m : Read K a b) (π : Fin 2) {j : ℕ}
    (h : (if π = 0 then a else b) ≤ j) : readF β π (m.items π j) = 0 := by
  rw [items_zero m π h, readF_zero]

theorem exists_Read (a b : ℕ) (v : ∀ π, ℕ → F π) : ∃ m : Read K a b, ∀ π j,
    j < (if π = 0 then a else b) → readF β π (m.items π j) = v π j := by
  choose w hw using exists_read β
  refine ⟨(fun j => w 0 (v 0 j), fun j => w 1 (v 1 j)), fun π j hj => ?_⟩
  fin_cases π
  · have hj' : j < a := by simpa using hj
    show readF β 0 (point (point _ j)) = _
    rw [point_of_lt _ hj', hw]; rfl
  · have hj' : j < b := by simpa using hj
    show readF β 1 (point (point _ j)) = _
    rw [point_of_lt _ hj', hw]; rfl

end Aggregate.Iop.Inner.FrontProof
