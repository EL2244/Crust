import Common.Tools.Challenge
import Graupel.Proof.Games.Pass.Fr
import Graupel.Proof.Signer.CGateKey
open Common Common.Spectral
noncomputable section
namespace Graupel.Proof.Sign
open Classical Finset Graupel.Proof.Games Graupel.Proof.Games.Pass

def Ball.word : ℕ := 0x13d09e6918115
def Ball.stream : Out := fun i =>
  .ofNat 256 (if i.val < 8 then Ball.word / 256 ^ i.val else if i.val < 57 then 199 + i.val else 0)
def Ball.chal : Challenge := fun k => if k.val < 207 then 0 else if Ball.word.testBit (k.val - 207) then -1 else 1
namespace Ball
theorem sampled : sampleInBall stream = chal := funext (by decide +kernel)
theorem count : #{k | chal k ≠ 0} = 49 := by decide +kernel
def few (m : Fin 256) : ℤ := ∑ e : Fin 50, let e : Fin 256 := e.castLE (by decide)
  (if e ≤ m then chal (m - e) else -chal (m - e)) * polyConj chal e
theorem times_few : polyMul chal (polyConj chal) = few := funext fun m => by
  have z : ∀ e : Fin 256, 50 ≤ e.val → polyConj chal e = 0 := by decide +kernel
  have l : 50 ≤ 256 := by decide
  refine (Fintype.sum_of_injective (Fin.castLE l) (Fin.castLE_injective l) _ _ (fun e h => ?_) fun _ => rfl).symm
  rw [z e (not_lt.1 fun l => h ⟨⟨e, l⟩, rfl⟩), mul_zero]
theorem filter : SumFilter chal := by unfold SumFilter; rw [times_few]; decide +kernel
theorem small : ∀ k, k ≠ 0 → |autocorrelation chal k| ≤ 12 := by unfold autocorrelation; rw [times_few]; decide +kernel
theorem sizes : ∑ m, |polyMul chal (polyConj chal) m| = 225 := by rw [times_few]; decide +kernel
theorem trit (k) : chal k = -1 ∨ chal k = 0 ∨ chal k = 1 := by unfold chal; split_ifs <;> simp

theorem ev_conj (c : Challenge) {ζ : ℂ} (h : ζ ^ 256 = -1) (n : ‖ζ‖ = 1) :
    ev (toR (polyConj c)) ζ = starRingEnd ℂ (ev (toR c) ζ) := by
  rw [ev, ev, map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun m _ => ?_
  rw [Equiv.neg_apply, map_mul, Complex.conj_ofReal, toR, toR, polyConj]
  by_cases z : m = 0
  · subst z; simp
  · have v : ((-m : Fin 256) : ℕ) + m = 256 := by
      have : m.val ≠ 0 := fun e => z (Fin.ext e)
      rw [Fin.val_neg']; omega
    have a : ζ ^ ((-m : Fin 256) : ℕ) * ζ ^ (m : ℕ) = -1 := by rw [← pow_add, v, h]
    have b : starRingEnd ℂ (ζ ^ (m : ℕ)) * ζ ^ (m : ℕ) = 1 := by
      rw [Complex.conj_mul', norm_pow, n]; simp
    rw [if_neg (neg_ne_zero.2 z), neg_neg]
    push_cast
    linear_combination (-(c m : ℂ) * starRingEnd ℂ (ζ ^ (m : ℕ))) * a - ((c m : ℂ) * ζ ^ ((-m : Fin 256) : ℕ)) * b * (-1)
theorem ev_sq (c : Challenge) (j : ℕ) : ‖ev (toR c) (zz j)‖ ^ 2 ≤ (∑ m, |polyMul c (polyConj c) m| : ℤ) := by
  have e : toR (polyMul c (polyConj c)) = nmul (toR c) (toR (polyConj c)) := funext fun k => by
    simp only [toR, polyMul, nmul]; push_cast; rfl
  have : ‖ev (toR c) (zz j)‖ ^ 2 = ‖ev (toR (polyMul c (polyConj c))) (zz j)‖ := by
    rw [e, ev_nmul _ _ (zz_pow j), ev_conj c (zz_pow j) (zz_norm j), norm_mul, Complex.norm_conj, sq]
  rw [this, ev]; push_cast
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => le_of_eq ?_)
  rw [norm_mul, norm_pow, zz_norm, one_pow, mul_one, Complex.norm_real, toR, Real.norm_eq_abs]
theorem roots (j : Fin 128) : squareAtRoot j chal ≤ 392 * 2 ^ 48 := by
  have a := approx_near_c trit count.le j
  have b : ‖ev (toR chal) (zz j)‖ ≤ 15 := by
    refine (abs_le_of_sq_le_sq' ((ev_sq chal j).trans ?_) (by norm_num)).2
    rw [sizes]; norm_num
  have c : ‖approx j chal‖ ≤ 2 ^ 24 * 15 + 35 := by
    have := norm_sub_norm_le (approx j chal) (2 ^ 24 * ev (toR chal) (zz j))
    rw [norm_two_pow] at this; linarith
  have d : (squareAtRoot j chal : ℝ) ≤ 392 * 2 ^ 48 := by
    rw [fr₁_cast]; exact (pow_le_pow_left₀ (norm_nonneg _) c 2).trans (by norm_num)
  exact_mod_cast d
end Ball
theorem cok_chal : GoodChallenge Ball.chal := ⟨⟨_, Ball.sampled.symm⟩, Ball.filter, Ball.small, Ball.roots, Ball.count⟩
theorem _root_.Graupel.GoodChallenge.auto {c : Challenge} (h : GoodChallenge c) : polyMul c (polyConj c) 0 = 49 := by
  obtain ⟨⟨o, rfl⟩, -, -, -, w⟩ := h
  have e (k) : sampleInBall o k ^ 2 = if sampleInBall o k ≠ 0 then 1 else 0 := by
    rcases sampleInBall_trit o k with h | h | h <;> simp [h]
  rw [Signer.Gate.auto_zero, sum_congr rfl fun k _ => e k, sum_boole, w]; rfl
end Graupel.Proof.Sign
