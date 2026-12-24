import MoulinHelped.Adaptive.OnBytes.Proof.RingFalls
/-! # Equal ciphertexts -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.KemHyb (hit col col_mean avg_fsum avg_mul_left' avg_at' avg_list_sum)
open MoulinHelped.Linking.Spread (cross_le)
open Shared.Gauss.Tool.Hyb (avg_add avg_mono ind_le avg_le_one)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

/-- The chance that a new ciphertext to the key with seed d equals one of l, summed over l. -/
def meets (d : Dig) (l : List (Capsule G)) : ℝ≥0∞ := (l.map fun c => hit (bare k.K) d c.ct).sum
def clashPot (x : Party G → Dig) (l : List (Capsule G)) : ℝ≥0∞ := indB (decide ¬ (l.map (·.ct)).Nodup) +
  (∑ p ∈ k.pairs, (left k l p : ℝ≥0∞) * meets k (x p.2) l +
    (∑ p ∈ k.pairs, (left k l p : ℝ≥0∞)) * ∑ p ∈ k.pairs, (left k l p : ℝ≥0∞) * col (bare k.K) (x p.2))
variable {k}
theorem clash_new (x : Party G → Dig) (g h : Party G) (l : List (Capsule G)) :
    avg (unif MoulinMajority.Coins) (fun m => indB (decide ¬ ((l ++ [capsule k x g h m]).map (·.ct)).Nodup)) ≤
      indB (decide ¬ (l.map (·.ct)).Nodup) + meets k (x h) l := by
  calc _ ≤ avg (unif MoulinMajority.Coins) (fun m => indB (decide ¬ (l.map (·.ct)).Nodup) +
        (l.map fun e => indB (decide (e.ct = (capsule k x g h m).ct))).sum) := avg_mono _ fun m => by
          by_cases n : (l.map (·.ct)).Nodup
          · by_cases u : ∃ e ∈ l, e.ct = (capsule k x g h m).ct
            · obtain ⟨e, me, q⟩ := u
              refine (ind_le _).trans (le_add_left (le_of_eq_of_le ?_ (List.le_sum_of_mem (List.mem_map.2 ⟨e, me, rfl⟩))))
              simp [indB, q]
            · have : ((l ++ [capsule k x g h m]).map (·.ct)).Nodup := by
                rw [List.map_append]
                refine List.nodup_append.2 ⟨n, List.nodup_singleton _, fun a ma b mb e => u ?_⟩
                obtain ⟨c, mc, rfl⟩ := List.mem_map.1 ma
                exact ⟨c, mc, e.trans (List.mem_singleton.1 mb)⟩
              rw [decide_eq_false (not_not.2 this)]; exact zero_le
          · exact (ind_le _).trans (le_add_right (by simp [n, indB]))
    _ ≤ _ := by rw [avg_add, avg_const, avg_list_sum]; rfl
theorem clashPot_step (s : Ring G) (g h : Party G) (may : s.May k g h) :
    avg (unif MoulinMajority.Coins) (fun m => clashPot k s.seeds (s.made ++ [capsule k s.seeds g h m])) ≤ clashPot k s.seeds s.made := by
  let a (p : Party G × Party G) : ℝ≥0∞ := left k (s.made ++ [capsule k s.seeds g h 0]) p
  have sum (f : Party G × Party G → ℝ≥0∞) : ∑ p ∈ k.pairs, (left k s.made p : ℝ≥0∞) * f p = ∑ p ∈ k.pairs, a p * f p + f (g, h) := by
    simp only [a, left_snoc may 0, Nat.cast_add, add_mul, sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', if_pos may.1]
  have one := sum fun _ => 1
  simp only [mul_one] at one
  have mid : avg (unif MoulinMajority.Coins) (fun m => ∑ p ∈ k.pairs, a p * meets k (s.seeds p.2) (s.made ++ [capsule k s.seeds g h m])) ≤
      ∑ p ∈ k.pairs, a p * meets k (s.seeds p.2) s.made +
        ((∑ p ∈ k.pairs, a p) * col (bare k.K) (s.seeds h) + ∑ p ∈ k.pairs, a p * col (bare k.K) (s.seeds p.2)) := by
    rw [avg_fsum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [avg_mul_left', ← mul_add, ← mul_add]
    refine mul_le_mul' le_rfl ?_
    simp only [meets, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [avg_add, avg_const]
    exact add_le_add le_rfl (cross_le (bare k.K) (s.seeds h) (s.seeds p.2))
  unfold clashPot
  simp only [left_same (k := k) _ 0]
  rw [avg_add, avg_add, avg_const, sum, sum, one]
  refine (add_le_add (clash_new ..) (add_le_add mid le_rfl)).trans ?_
  show _ + (_ + (∑ p ∈ k.pairs, a p) * ∑ p ∈ k.pairs, a p * col (bare k.K) (s.seeds p.2)) ≤ _
  generalize (∑ p ∈ k.pairs, a p * col (bare k.K) (s.seeds p.2)) = S
  generalize (∑ p ∈ k.pairs, a p * meets k (s.seeds p.2) s.made) = W
  generalize (∑ p ∈ k.pairs, a p) = A
  exact le_of_le_of_eq (le_self_add (b := col (bare k.K) (s.seeds h))) (by ring)
theorem clashes : Clashes := fun G k B len fair => by
  have top : avg (unif Dig) (col (bare k.K)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => avg_le_one _ fun _ => avg_le_one _ fun _ => ind_le _)
  have start : avg (unif (Party G → Dig)) (clashPot k · []) = ((#k.pairs * k.r : ℕ) : ℝ≥0∞) ^ 2 * avg (unif Dig) (col (bare k.K)) := by
    simp only [clashPot, meets, List.map_nil, List.nodup_nil, not_true, decide_false, indB, Bool.false_eq_true, if_false, zero_add, left,
      List.countP_nil, Nat.sub_zero, List.sum_nil, mul_zero, sum_const_zero]
    rw [avg_mul_left', avg_fsum]
    simp only [avg_mul_left', avg_at', sum_const, nsmul_eq_mul, Nat.cast_mul]
    ring
  refine (watch_le (clashPot k) (fun _ σ c => le_add_right ?_) clashPot_step len fair
    (start ▸ ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) top)).trans_eq ?_
  · have : ¬ (σ.s.made.map (·.ct)).Nodup := c
    simp [this, indB]
  · rw [start, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, col_mean]; push_cast; rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
