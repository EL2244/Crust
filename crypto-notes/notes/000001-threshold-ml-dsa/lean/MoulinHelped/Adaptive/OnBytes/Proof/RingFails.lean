import MoulinHelped.Adaptive.OnBytes.Proof.RingFalls
/-! # Failed decapsulations -/
open Common.Hop
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Rg
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.KemHyb (miss bad miss_mean avg_fsum avg_mul_left' avg_at')
open Shared.Gauss.Tool.Hyb (avg_add avg_mono ind_le avg_le_one)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def failPot (x : Party G → Dig) (l : List (Capsule G)) : ℝ≥0∞ :=
  indB (decide (Failed k { seeds := x, made := l })) + ∑ p ∈ k.pairs, (left k l p : ℝ≥0∞) * miss (bare k.K) (x p.2)
variable {k}
theorem failPot_step (s : Ring G) (g h : Party G) (may : s.May k g h) :
    avg (unif MoulinMajority.Coins) (fun m => failPot k s.seeds (s.made ++ [capsule k s.seeds g h m])) ≤ failPot k s.seeds s.made := by
  have one (m : MoulinMajority.Coins) : indB (decide (Failed k { seeds := s.seeds, made := s.made ++ [capsule k s.seeds g h m] })) ≤
      indB (decide (Failed k { seeds := s.seeds, made := s.made })) + indB (bad (bare k.K) (s.seeds h) m) := by
    by_cases a : Failed k { seeds := s.seeds, made := s.made ++ [capsule k s.seeds g h m] }
    · obtain ⟨c, mc, e⟩ := a
      refine (ind_le _).trans ?_
      rcases List.mem_append.1 mc with u | u
      · have : Failed k { seeds := s.seeds, made := s.made } := ⟨c, u, e⟩
        simp [this, indB]
      · obtain rfl := List.mem_singleton.1 u
        have : bad (bare k.K) (s.seeds h) m = true := decide_eq_true fun q => e (congrArg List.ofFn q)
        simp [this, indB]
    · simp [a, indB]
  have sum : ∑ p ∈ k.pairs, (left k s.made p : ℝ≥0∞) * miss (bare k.K) (s.seeds p.2) = miss (bare k.K) (s.seeds h) +
      ∑ p ∈ k.pairs, (left k (s.made ++ [capsule k s.seeds g h 0]) p : ℝ≥0∞) * miss (bare k.K) (s.seeds p.2) := by
    simp only [left_snoc may 0, Nat.cast_add, add_mul, sum_add_distrib, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq', if_pos may.1, add_comm]
  unfold failPot
  simp only [left_same (k := k) _ 0]
  rw [avg_add, avg_const, sum, ← add_assoc]
  refine add_le_add ((avg_mono _ one).trans_eq ?_) le_rfl
  rw [avg_add, avg_const]; rfl
theorem fails : Fails := fun G k B len fair => by
  have top : avg (unif Dig) (miss (bare k.K)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ fun _ => avg_le_one _ fun _ => ind_le _)
  have start : avg (unif (Party G → Dig)) (failPot k · []) = (#k.pairs * k.r : ℕ) * avg (unif Dig) (miss (bare k.K)) := by
    have none (x : Party G → Dig) : ¬ Failed k { seeds := x, made := [] } := fun ⟨_, m, _⟩ => nomatch m
    simp only [failPot, none, decide_false, indB, Bool.false_eq_true, if_false, zero_add, left, List.countP_nil, Nat.sub_zero]
    rw [avg_fsum]
    simp only [avg_mul_left', avg_at', sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
  refine (watch_le (failPot k) (fun _ σ c => le_add_right ?_) failPot_step len fair
    (start ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) top)).trans_eq ?_
  · have : Failed k { seeds := σ.s.seeds, made := σ.s.made } := c
    simp [this, indB]
  · rw [start, ENNReal.toReal_mul, ENNReal.toReal_natCast, miss_mean]; push_cast; rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Rg
