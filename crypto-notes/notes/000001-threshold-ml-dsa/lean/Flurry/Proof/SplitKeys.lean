import Flurry.Proof.Plan
import Flurry.Proof.LineProof
import Common.MLDSA
import Common.Dist
import Common.Prog
import Common.Tools.Mean
/-! # Split: two honest parties seldom hold one own key -/
noncomputable section
open Common
namespace Flurry.Cut
open Classical Finset Function
open scoped ENNReal

/-- A shift of one entry of a table of keys, as a permutation of tables. -/
def shiftAt {n : ℕ} (i : Fin n) (s : PairKey) : (Fin n → Fin n → PairKey) ≃ (Fin n → Fin n → PairKey) where
  toFun p := update p i (update (p i) i (p i i + s))
  invFun p := update p i (update (p i) i (p i i - s))
  left_inv p := by funext a b; by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
  right_inv p := by funext a b; by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]

theorem card_seed : (Fintype.card Seed : ℝ≥0∞) = 2 ^ 384 := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem card_key : (Fintype.card PairKey : ℝ≥0∞) = 2 ^ 256 := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (256 : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]

theorem mean_shift_invariant {n : ℕ} (i : Fin n) (s : PairKey) (f : (Fin n → Fin n → PairKey) → ℝ≥0∞) :
    mean (unif _) (fun p => f (shiftAt i s p)) = mean (unif _) f := by
  have h := unif_map_equiv (shiftAt i s) f
  have e1 := mean_map' (unif (Fin n → Fin n → PairKey)) f id
  have e2 := mean_map' (unif (Fin n → Fin n → PairKey)) (fun p => f (shiftAt i s p)) id
  simp only [id] at e1 e2
  rw [← e1, ← e2, h]

theorem diag_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    mean (unif (Fin n → Fin n → PairKey)) (fun p => ind (p i i = p j j)) = 1 / 2 ^ 256 := by
  have key : ∀ s : PairKey, mean (unif (Fin n → Fin n → PairKey)) (fun p => ind (p i i = p j j)) =
      mean (unif (Fin n → Fin n → PairKey)) (fun p => ind (p i i + s = p j j)) := by
    intro s
    rw [← mean_shift_invariant i s (fun p => ind (p i i = p j j))]
    congr 1; funext p
    simp [shiftAt, hij.symm]
  have hsum : ∀ p : Fin n → Fin n → PairKey, ∑ s : PairKey, ind (p i i + s = p j j) = 1 := by
    intro p
    rw [Finset.sum_eq_single (p j j - p i i)]
    · simp [ind]
    · intro b _ hb; simp only [ind]; rw [if_neg]; intro h; exact hb (by rw [← h]; abel)
    · simp
  have htot : ∑ s : PairKey, mean (unif (Fin n → Fin n → PairKey)) (fun p => ind (p i i + s = p j j)) = 1 := by
    rw [← mean_sum]; simp only [hsum, mean_const]
  have hc : (Fintype.card PairKey : ℝ≥0∞) * mean (unif (Fin n → Fin n → PairKey)) (fun p => ind (p i i = p j j)) = 1 := by
    rw [← htot, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun s _ => key s
  rw [card_key] at hc
  exact (ENNReal.eq_div_iff (by positivity) (by simp)).2 hc

/-- Some two honest parties hold one own key with probability at most N^2/2^256. -/
theorem keys_apart_le (G : Setting) :
    mean (unif (Party G → Party G → PairKey)) (fun p => ind (¬ ∀ i ∉ G.C, ∀ j ∉ G.C, p i i = p j j → i = j)) ≤
      (G.N : ℝ≥0∞) ^ 2 / 2 ^ 256 := by
  have hle : ∀ p : Party G → Party G → PairKey, ind (¬ ∀ i ∉ G.C, ∀ j ∉ G.C, p i i = p j j → i = j) ≤
      ∑ i : Party G, ∑ j ∈ univ.erase i, ind (p i i = p j j) := by
    intro p
    by_cases h : ∀ i ∉ G.C, ∀ j ∉ G.C, p i i = p j j → i = j
    · have : ¬ ¬ ∀ i ∉ G.C, ∀ j ∉ G.C, p i i = p j j → i = j := not_not.2 h
      simp only [ind, this, if_false]; exact zero_le
    · simp only [not_forall] at h
      obtain ⟨i, -, j, -, he, hne⟩ := h
      refine (ind_le_one _).trans ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ univ.erase i, ind (p i i = p j j))
        (fun _ _ => zero_le) (mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ind (p i i = p j j)) (fun _ _ => zero_le)
        (mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩))
      simp [ind, he]
  refine (mean_mono _ fun p _ => hle p).trans ?_
  rw [mean_sum]
  simp_rw [mean_sum]
  have : ∀ i : Party G, ∑ j ∈ univ.erase i, mean (unif (Party G → Party G → PairKey)) (fun p => ind (p i i = p j j)) ≤
      (G.N : ℝ≥0∞) * (1 / 2 ^ 256) := by
    intro i
    rw [Finset.sum_congr rfl fun j hj => diag_eq (Ne.symm (ne_of_mem_erase hj))]
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two, ← mul_assoc, mul_one_div]
end Flurry.Cut
