import Rejected.NumericC
import Rejected.NumericB
open Finset Real
namespace Rejected
namespace Numeric

theorem min_le {x K : ℝ} {m n : ℕ} (hm : x ≤ (m : ℝ) / K) (hn : x ≤ (n : ℝ) / K) : x ≤ ((min m n : ℕ) : ℝ) / K := by
  rcases Nat.le_total m n with h | h
  · rw [Nat.min_eq_left h]; exact hm
  · rw [Nat.min_eq_right h]; exact hn

theorem winD_le {a : ℝ} (ha : 0 < a) (e s : ℕ) (hs : ∑ x : Zq, w a x ^ (e + 1) ≤ (s : ℝ) / 2 ^ 64)
    (T : Finset (Fin 256)) (h : (e + 1) * T.card ≤ 256) : Ssum a T ≤ (up s T.card : ℝ) / 2 ^ 1024 := by
  refine le_trans (window ha T (e + 1) (by omega) h) (le_trans ?_ (up_le _ _))
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => pow_nonneg (w_nonneg ha x) _) hs _

def chordN (s0 s1 r : ℕ) : ℕ := s1 ^ (256 - r) * s0 ^ (2 * r - 256) * 2 ^ 1024 / (2 ^ 64) ^ r + 1

theorem chordN_le {a : ℝ} (ha : 0 < a) (s0 s1 : ℕ) (h0 : ∑ x : Zq, w a x ≤ (s0 : ℝ) / 2 ^ 64)
    (h1 : ∑ x : Zq, w a x ^ (1 + 1) ≤ (s1 : ℝ) / 2 ^ 64) (T : Finset (Fin 256)) (h : 128 ≤ T.card)
    (h' : T.card ≤ 256) : Ssum a T ≤ (chordN s0 s1 T.card : ℝ) / 2 ^ 1024 := by
  have hK : (0 : ℝ) < 2 ^ 1024 := by positivity
  refine le_trans (chord ha T (256 - T.card) (2 * T.card - 256) (by omega) (by omega)) ?_
  have p0 : 0 ≤ ∑ x : Zq, w a x := Finset.sum_nonneg fun x _ => w_nonneg ha x
  have p1 : 0 ≤ ∑ x : Zq, w a x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  refine le_trans (mul_le_mul (pow_le_pow_left₀ p1 h1 _) (pow_le_pow_left₀ p0 h0 _) (pow_nonneg p0 _)
    (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) _)) ?_
  rw [le_div_iff₀ hK]
  unfold chordN
  refine le_trans (le_of_eq ?_) (ceil_div _ _ (by positivity))
  have e : ((2 : ℝ) ^ 64) ^ T.card = (2 ^ 64) ^ (256 - T.card) * (2 ^ 64) ^ (2 * T.card - 256) := by
    rw [← pow_add, show 256 - T.card + (2 * T.card - 256) = T.card by omega]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, e, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div]

/-- The bound on 2^1024 S_a for r free positions; s e bounds 2^64 times the sum of w_a^(e+1). -/
def bound2 (an ad s0 s1 s3 s7 s15 r : ℕ) : ℕ :=
  if r ≤ 5 then min (packN (ub2 an ad) r) (min (min (min (grp an ad 1 1 r) (grp an ad 1 2 r))
    (min (grp an ad 1 3 r) (grp an ad 2 3 r))) (min (grp an ad 1 4 r) (grp an ad 2 4 r)))
  else if r ≤ 16 then min (packN (ub2 an ad) r) (up s15 r) else if r ≤ 32 then up s7 r else if r ≤ 64 then up s3 r
  else if r ≤ 128 then up s1 r else chordN s0 s1 r

theorem bound2_le (an ad : ℕ) (han : 0 < an) (had : 0 < ad) (D : ℕ) (T : Finset (Fin 256)) (hT : T.Nonempty) :
    Ssum ((an : ℝ) / ad) T ≤ (bound2 an ad (sigmaT an ad D) (sigmaD (ub2 an ad) 32 1) (sigmaD (ub2 an ad) 32 3)
      (sigmaD (ub2 an ad) 32 7) (sigmaD (ub2 an ad) 32 15) T.card : ℝ) / 2 ^ 1024 := by
  have ha : (0 : ℝ) < (an : ℝ) / ad := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have hu := ub2_ok an ad han had
  have hT' : T.card ≤ 256 := by
    have := Finset.card_le_univ T
    rwa [Fintype.card_fin] at this
  have g := fun e1 e h1 h2 => grp_le an ad han had e1 e h1 h2 T hT
  unfold bound2
  split_ifs with h1 h2 h3 h4 h5
  · exact min_le (packN_le ha hu T) (min_le (min_le (min_le (g 1 1 (by omega) (by omega)) (g 1 2 (by omega) (by omega)))
      (min_le (g 1 3 (by omega) (by omega)) (g 2 3 (by omega) (by omega))))
      (min_le (g 1 4 (by omega) (by omega)) (g 2 4 (by omega) (by omega))))
  · exact min_le (packN_le ha hu T) (winD_le ha 15 _ (sigmaD_le ha hu 32 15) T (by omega))
  · exact winD_le ha 7 _ (sigmaD_le ha hu 32 7) T (by omega)
  · exact winD_le ha 3 _ (sigmaD_le ha hu 32 3) T (by omega)
  · exact winD_le ha 1 _ (sigmaD_le ha hu 32 1) T (by omega)
  · exact chordN_le ha _ _ (sigmaT_le an ad D han had) (sigmaD_le ha hu 32 1) T (by omega) hT'

/-- An upper bound on 2^(N+16) times the mean of Δ_{a,b}, a = an / ad and b = bn / bd. -/
def check2 (D k l an ad bn bd N : ℕ) : ℕ :=
  force (sigmaT an ad D) fun a0 => force (sigmaD (ub2 an ad) 32 1) fun a1 =>
  force (sigmaD (ub2 an ad) 32 3) fun a3 => force (sigmaD (ub2 an ad) 32 7) fun a7 =>
  force (sigmaD (ub2 an ad) 32 15) fun a15 =>
  force (sigmaT bn bd D) fun b0 => force (sigmaD (ub2 bn bd) 32 1) fun b1 =>
  force (sigmaD (ub2 bn bd) 32 3) fun b3 => force (sigmaD (ub2 bn bd) 32 7) fun b7 =>
  force (sigmaD (ub2 bn bd) 32 15) fun b15 =>
  total (fun r => term k l N r (bound2 an ad a0 a1 a3 a7 a15 r) (bound2 bn bd b0 b1 b3 b7 b15 r)) 256 0

theorem mean_le_check2 (D k l an ad bn bd N c : ℕ) (han : 0 < an) (had : 0 < ad)
    (hbn : 0 < bn) (hbd : 0 < bd) (h : check2 D k l an ad bn bd N ≤ c) :
    (∑ A : Mat k l, Delta ((an : ℝ) / ad) ((bn : ℝ) / bd) (flat A)) / Fintype.card (Mat k l)
      ≤ (c : ℝ) / 65536 / 2 ^ N := by
  have ha : (0 : ℝ) < (an : ℝ) / ad := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have hb : (0 : ℝ) < (bn : ℝ) / bd := div_pos (by exact_mod_cast hbn) (by exact_mod_cast hbd)
  refine le_trans (mean_le_of k l ha hb
    (fun r => (bound2 an ad (sigmaT an ad D) (sigmaD (ub2 an ad) 32 1) (sigmaD (ub2 an ad) 32 3)
      (sigmaD (ub2 an ad) 32 7) (sigmaD (ub2 an ad) 32 15) r : ℝ) / 2 ^ 1024)
    (fun r => (bound2 bn bd (sigmaT bn bd D) (sigmaD (ub2 bn bd) 32 1) (sigmaD (ub2 bn bd) 32 3)
      (sigmaD (ub2 bn bd) 32 7) (sigmaD (ub2 bn bd) 32 15) r : ℝ) / 2 ^ 1024)
    (fun T hT => bound2_le an ad han had D T hT)
    (fun T hT => bound2_le bn bd hbn hbd D T hT)) ?_
  refine le_trans (Finset.sum_le_sum fun r _ => term_le k l N r _ _) ?_
  unfold check2 at h
  simp only [force_eq] at h
  rw [total_eq, Nat.zero_add] at h
  rw [← Finset.sum_div, ← Nat.cast_sum]
  have h' := (Nat.cast_le (α := ℝ)).2 h
  refine le_trans (div_le_div_of_nonneg_right h' (by positivity)) (le_of_eq ?_)
  rw [pow_add, div_div, mul_comm]
  norm_num

end Numeric
end Rejected
