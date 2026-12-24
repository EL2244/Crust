import Rime.Proof.Lemmas.Sampler.Bound
import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

noncomputable def wB (n k : ℕ) : ℝ := (n.choose k : ℝ) / 2 ^ n

theorem wB_nonneg (n k : ℕ) : 0 ≤ wB n k := by unfold wB; positivity

theorem sum_wB (n : ℕ) : ∑ k ∈ range (n + 1), wB n k = 1 := by
  unfold wB
  rw [← Finset.sum_div, div_eq_one_iff_eq (by positivity)]
  exact_mod_cast Nat.sum_range_choose n

theorem sum_alt_wB {n : ℕ} (hn : 1 ≤ n) : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * wB n k = 0 := by
  unfold wB
  have h := Int.alternating_sum_range_choose_of_ne (n := n) (by omega)
  have h' : ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) = 0 := by exact_mod_cast h
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, h', zero_div]

section
variable {M : Type*} [AddCommMonoid M] [Module ℝ M]

theorem ex_zero (m : List ℕ) (b : ℕ) (f : ℤ → M) : ex m b 0 f = f 0 := rfl

theorem ex_succ (m : List ℕ) (b D : ℕ) (f : ℤ → M) :
    ex m b (D + 1) f = ex m b D fun u => ∑ k ∈ range (m.getD (b + D) 0 + 1),
      wB (m.getD (b + D) 0) k • f (u + 2 ^ D * (k : ℤ)) := rfl

theorem mu_zero (m : List ℕ) (b : ℕ) : mu m b 0 = 0 := rfl

theorem mu_succ (m : List ℕ) (b D : ℕ) : mu m b (D + 1) = mu m b D + m.getD (b + D) 0 * 2 ^ D := by
  unfold mu; rw [Finset.sum_range_succ]

theorem mu_add (m : List ℕ) (b D1 D2 : ℕ) : mu m b (D1 + D2) = mu m b D1 + 2 ^ D1 * mu m (b + D1) D2 := by
  induction D2 with
  | zero => simp [mu_zero]
  | succ D ih => rw [← Nat.add_assoc, mu_succ, mu_succ, ih, Nat.add_assoc b, pow_add]; ring

theorem ex_map {M' : Type*} [AddCommMonoid M'] [Module ℝ M'] (L : M →ₗ[ℝ] M') (m : List ℕ) (b : ℕ) :
    ∀ (D : ℕ) (f : ℤ → M), L (ex m b D f) = ex m b D fun u => L (f u)
  | 0, _ => rfl
  | D + 1, f => by
    rw [ex_succ, ex_succ, ex_map L m b D]
    simp only [map_sum, map_smul]

theorem ex_add (m : List ℕ) (b : ℕ) :
    ∀ (D : ℕ) (f g : ℤ → M), ex m b D (fun u => f u + g u) = ex m b D f + ex m b D g
  | 0, _, _ => rfl
  | D + 1, f, g => by
    rw [ex_succ, ex_succ, ex_succ, ← ex_add m b D]
    simp only [smul_add, Finset.sum_add_distrib]

theorem ex_smul (m : List ℕ) (b D : ℕ) (c : ℝ) (f : ℤ → M) :
    ex m b D (fun u => c • f u) = c • ex m b D f :=
  (ex_map (c • LinearMap.id : M →ₗ[ℝ] M) m b D f).symm

theorem ex_const (m : List ℕ) (b : ℕ) : ∀ (D : ℕ) (c : M), ex m b D (fun _ => c) = c
  | 0, _ => rfl
  | D + 1, c => by
    rw [ex_succ]
    simp only [← Finset.sum_smul, sum_wB, one_smul]
    exact ex_const m b D c

theorem ex_sum {ι : Type*} (m : List ℕ) (b D : ℕ) (s : Finset ι) (f : ι → ℤ → M) :
    ex m b D (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, ex m b D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ex_const m b D 0
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [ex_add, ih]

theorem ex_congr (m : List ℕ) (b : ℕ) : ∀ (D : ℕ) (f g : ℤ → M),
    (∀ u : ℤ, 0 ≤ u → u ≤ mu m b D → f u = g u) → ex m b D f = ex m b D g
  | 0, _, _, h => h 0 le_rfl (by simp [mu_zero])
  | D + 1, f, g, h => by
    rw [ex_succ, ex_succ]
    refine ex_congr m b D _ _ fun u h0 h1 => Finset.sum_congr rfl fun k hk => ?_
    have hk' : (k : ℤ) ≤ m.getD (b + D) 0 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hp : (0 : ℤ) < 2 ^ D := by positivity
    rw [h _ (by positivity) (by rw [mu_succ]; push_cast; nlinarith)]

theorem ex_split (m : List ℕ) (b D1 : ℕ) : ∀ (D2 : ℕ) (f : ℤ → M),
    ex m b (D1 + D2) f = ex m b D1 fun u => ex m (b + D1) D2 fun v => f (u + 2 ^ D1 * v)
  | 0, f => by simp [ex_zero]
  | D + 1, f => by
    rw [← Nat.add_assoc, ex_succ, ex_split m b D1 D]
    congr 1
    funext u
    rw [ex_succ, Nat.add_assoc b]
    congr 1
    funext v
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    rw [pow_add]; ring

end

theorem ex_sub {M : Type*} [AddCommGroup M] [Module ℝ M] (m : List ℕ) (b D : ℕ) (f g : ℤ → M) :
    ex m b D (fun u => f u - g u) = ex m b D f - ex m b D g := by
  rw [eq_sub_iff_add_eq, ← ex_add]; simp

theorem ex_neg {M : Type*} [AddCommGroup M] [Module ℝ M] (m : List ℕ) (b D : ℕ) (f : ℤ → M) :
    ex m b D (fun u => -f u) = -ex m b D f := by
  have := ex_smul m b D (-1) f
  simpa using this

theorem ex_mul_left {A : Type*} [Semiring A] [Algebra ℝ A] (m : List ℕ) (b D : ℕ) (c : A) (f : ℤ → A) :
    c * ex m b D f = ex m b D fun u => c * f u :=
  ex_map (LinearMap.mulLeft ℝ c) m b D f

theorem ex_mul_right {A : Type*} [Semiring A] [Algebra ℝ A] (m : List ℕ) (b D : ℕ) (c : A) (f : ℤ → A) :
    ex m b D f * c = ex m b D fun u => f u * c :=
  ex_map (LinearMap.mulRight ℝ c) m b D f

theorem ex_coeff (m : List ℕ) (b D n : ℕ) (f : ℤ → PowerSeries ℝ) :
    PowerSeries.coeff n (ex m b D f) = ex m b D fun u => PowerSeries.coeff n (f u) :=
  ex_map (PowerSeries.coeff n) m b D f

theorem ex_mono (m : List ℕ) (b : ℕ) : ∀ (D : ℕ) (f g : ℤ → ℝ),
    (∀ u : ℤ, 0 ≤ u → u ≤ mu m b D → f u ≤ g u) → ex m b D f ≤ ex m b D g
  | 0, _, _, h => h 0 le_rfl (by simp [mu_zero])
  | D + 1, f, g, h => by
    rw [ex_succ, ex_succ]
    refine ex_mono m b D _ _ fun u h0 h1 => Finset.sum_le_sum fun k hk => ?_
    have hk' : (k : ℤ) ≤ m.getD (b + D) 0 := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hp : (0 : ℤ) < 2 ^ D := by positivity
    exact smul_le_smul_of_nonneg_left (h _ (by positivity) (by rw [mu_succ]; push_cast; nlinarith))
      (wB_nonneg _ _)

theorem ex_nonneg (m : List ℕ) (b D : ℕ) (f : ℤ → ℝ) (h : ∀ u : ℤ, 0 ≤ u → u ≤ mu m b D → 0 ≤ f u) :
    0 ≤ ex m b D f := by
  have := ex_mono m b D (fun _ => 0) f h
  rwa [ex_const] at this

theorem abs_ex_le (m : List ℕ) (b D : ℕ) (f : ℤ → ℝ) : |ex m b D f| ≤ ex m b D fun u => |f u| := by
  rw [abs_le]
  refine ⟨?_, ex_mono m b D _ _ fun u _ _ => le_abs_self _⟩
  rw [← ex_neg]
  exact ex_mono m b D _ _ fun u _ _ => neg_abs_le _

theorem two_ind (D : ℕ) (n : ℤ) (k : ℕ) :
    2 * (if (2 : ℤ) ^ (D + 1) ∣ n + 2 ^ D * (k : ℤ) then (1 : ℤ) else 0) =
      (if (2 : ℤ) ^ D ∣ n then 1 else 0) + chiD D n * (-1) ^ k := by
  unfold chiD
  have hp : (2 : ℤ) ^ D ≠ 0 := by positivity
  by_cases h1 : (2 : ℤ) ^ D ∣ n
  · obtain ⟨c, rfl⟩ := h1
    have e1 : ((2 : ℤ) ^ (D + 1) ∣ 2 ^ D * c + 2 ^ D * (k : ℤ)) ↔ (2 : ℤ) ∣ c + k := by
      rw [← mul_add, pow_succ]; exact mul_dvd_mul_iff_left hp
    have e2 : ((2 : ℤ) ^ (D + 1) ∣ 2 ^ D * c) ↔ (2 : ℤ) ∣ c := by
      rw [pow_succ]; exact mul_dvd_mul_iff_left hp
    simp only [e1, e2, dvd_mul_right, if_true]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hk.neg_one_pow]
      obtain ⟨t, rfl⟩ := hk
      push_cast
      split_ifs <;> omega
    · rw [hk.neg_one_pow]
      obtain ⟨t, rfl⟩ := hk
      push_cast
      split_ifs <;> omega
  · have h2 : ¬ (2 : ℤ) ^ (D + 1) ∣ n := fun h => h1 (dvd_trans (pow_dvd_pow 2 (Nat.le_succ D)) h)
    have h3 : ¬ (2 : ℤ) ^ (D + 1) ∣ n + 2 ^ D * (k : ℤ) := fun h => h1 (by
      have := dvd_trans (pow_dvd_pow 2 (Nat.le_succ D)) h
      exact (dvd_add_left (dvd_mul_right _ _)).1 this)
    simp [h1, h2, h3]

theorem ex_uniform (m : List ℕ) (b : ℕ) : ∀ (D : ℕ), (∀ i < D, 1 ≤ m.getD (b + i) 0) → ∀ s : ℤ,
    (2 : ℝ) ^ D * ex m b D (fun u => if (2 : ℤ) ^ D ∣ u - s then (1 : ℝ) else 0) = 1
  | 0, _, s => by simp [ex_zero]
  | D + 1, h, s => by
    have ih := ex_uniform m b D (fun i hi => h i (by omega)) s
    refine Eq.trans ?_ ih
    rw [ex_succ, pow_succ, mul_assoc]
    congr 1
    rw [← smul_eq_mul, ← ex_smul]
    congr 1
    funext u
    have key : ∀ k : ℕ, (2 : ℝ) * (if (2 : ℤ) ^ (D + 1) ∣ u + 2 ^ D * (k : ℤ) - s then (1 : ℝ) else 0) =
        (if (2 : ℤ) ^ D ∣ u - s then 1 else 0) + (chiD D (u - s) : ℝ) * (-1) ^ k := by
      intro k
      have := congrArg (fun z : ℤ => (z : ℝ)) (two_ind D (u - s) k)
      rw [show u + 2 ^ D * (k : ℤ) - s = u - s + 2 ^ D * (k : ℤ) by ring]
      push_cast at this
      exact this
    rw [smul_eq_mul, Finset.mul_sum]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ => show (2 : ℝ) * (wB (m.getD (b + D) 0) k *
        (if (2 : ℤ) ^ (D + 1) ∣ u + 2 ^ D * (k : ℤ) - s then (1 : ℝ) else 0)) =
        (if (2 : ℤ) ^ D ∣ u - s then 1 else 0) * wB (m.getD (b + D) 0) k +
          (chiD D (u - s) : ℝ) * ((-1) ^ k * wB (m.getD (b + D) 0) k) by
      rw [mul_left_comm, key k]; ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_wB,
      sum_alt_wB (h D (Nat.lt_succ_self D))]
    simp

def cnt (m : List ℕ) (b : ℕ) : ℕ → ℤ → ℕ
  | 0, u => if u = 0 then 1 else 0
  | D + 1, u => ∑ k ∈ range (m.getD (b + D) 0 + 1), (m.getD (b + D) 0).choose k * cnt m b D (u - 2 ^ D * (k : ℤ))

def nb (m : List ℕ) (b D : ℕ) : ℕ := ∑ i ∈ range D, m.getD (b + i) 0

theorem ex_ind (m : List ℕ) (b : ℕ) : ∀ (D : ℕ) (z : ℤ),
    ex m b D (fun u => if u = z then (1 : ℝ) else 0) = (cnt m b D z : ℝ) / 2 ^ nb m b D
  | 0, z => by
    simp only [ex_zero, cnt, nb, Finset.range_zero, Finset.sum_empty, pow_zero, div_one]
    by_cases h : z = 0
    · simp [h]
    · simp [h, Ne.symm h]
  | D + 1, z => by
    rw [ex_succ, ex_sum]
    simp only [ex_smul]
    have e : ∀ k : ℕ, (fun u : ℤ => if u + 2 ^ D * (k : ℤ) = z then (1 : ℝ) else 0) =
        fun u : ℤ => if u = z - 2 ^ D * (k : ℤ) then (1 : ℝ) else 0 := by
      intro k; funext u; simp only [eq_sub_iff_add_eq]
    simp only [e, ex_ind m b D, cnt, nb, Finset.sum_range_succ _ D, smul_eq_mul, wB]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; field_simp

theorem ex_eq_sum {M : Type*} [AddCommMonoid M] [Module ℝ M] (m : List ℕ) (b D : ℕ) (f : ℤ → M) :
    ex m b D f = ∑ z ∈ range (mu m b D + 1), ((cnt m b D (z : ℤ) : ℝ) / 2 ^ nb m b D) • f (z : ℤ) := by
  have h1 : ex m b D f = ex m b D fun u => ∑ z ∈ range (mu m b D + 1),
      (if u = (z : ℤ) then (1 : ℝ) else 0) • f (z : ℤ) := by
    refine ex_congr m b D _ _ fun u h0 h1 => ?_
    obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rw [Finset.sum_eq_single t]
    · simp
    · intro z _ hz
      rw [if_neg (by exact_mod_cast Ne.symm hz), zero_smul]
    · intro ht
      exact absurd (Finset.mem_range.2 (by exact_mod_cast Int.lt_add_one_of_le h1)) ht
  rw [h1, ex_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← ex_ind]
  exact (ex_map (LinearMap.toSpanSingleton ℝ M (f z)) m b D _).symm

theorem mu_eq_ladTot (m : List ℕ) : (mu m 0 m.length : ℤ) = ladTot m := by
  unfold mu ladTot
  generalize m.length = j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ← ih]
    simp

theorem two_half (m : List ℕ) (h : 2 ∣ m.getD 0 0) : 2 * half m = (mu m 0 m.length : ℤ) := by
  rw [mu_eq_ladTot]
  apply half_eq
  cases m with
  | nil => simp [ladTot]
  | cons a r => exact ladTot_even_of_head a r (by simpa using Nat.mod_eq_zero_of_dvd h)

end Rime.Lemmas.Sampler.S
