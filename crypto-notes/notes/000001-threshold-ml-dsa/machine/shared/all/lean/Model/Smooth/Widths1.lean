import Model.Smooth.Mean
import Model.Smooth.Widths0
set_option linter.unusedSectionVars false
namespace Sm.W
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo th G eps exp pI

theorem G_nat {σ : Nat} (h : 0 < σ) : G ((σ * σ : Nat) : ℝ) = (σ : ℝ) * G 1 := by
  have := G_scale (h := (σ : ℝ)) (t := 1) (cast_pos h) OrderedRing.zero_lt_one
  rw [Semiring.mul_one] at this
  rw [cast_mul]; exact this

def Bd (σ m : Nat) (A : ℝ) : Prop := ∀ T, IsSub T → ones 256 T = m →
  (𝐪ₙ : ℝ) ^ m * pI T ((σ * σ : Nat) : ℝ) ≤ A * G ((σ * σ : Nat) : ℝ) ^ 256

theorem M_pos {B : Nat} (hB0 : 0 < B) : 1 ≤ 256 * (B * B) := by have := Nat.mul_pos hB0 hB0; omega

theorem bd_core {σ σ' m B : Nat} {e r : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ σ') (hB0 : 0 < B) (hB : 𝐪ₙ ^ m < (B + 1) ^ 256)
    (he : eps (((σ' * σ' : Nat) : ℝ) / ((256 * (B * B) : Nat) : ℝ)) ≤ e) (he1 : e < 1)
    (hr : (1 + e) * (1 + e) * (σ' : ℝ) ≤ (1 - e) * ((σ : ℝ) * r)) : Bd σ m (r ^ 256) := by
  intro T hT hm
  obtain ⟨x, hx, hI, hn⟩ := exists_short hT B (by rw [hm]; exact hB)
  have hσ1 : 0 < σ' := Nat.lt_of_lt_of_le hσ hσ'
  have t0 : (0 : ℝ) < ((σ * σ : Nat) : ℝ) := cast_pos (Nat.mul_pos hσ hσ)
  have tt : ((σ * σ : Nat) : ℝ) ≤ ((σ' * σ' : Nat) : ℝ) := cast_le (Nat.mul_le_mul hσ' hσ')
  have t1 : (0 : ℝ) < ((σ' * σ' : Nat) : ℝ) := cast_pos (Nat.mul_pos hσ1 hσ1)
  have M1 : ((1 : Nat) : ℝ) ≤ ((256 * (B * B) : Nat) : ℝ) := cast_le (M_pos hB0)
  rw [cast_one] at M1
  have hM : ((NP.ip x x : Int) : ℝ) ≤ ((256 * (B * B) : Nat) : ℝ) := by
    rw [← Ring.intCast_natCast]
    exact intCast_le (by rw [Int.natCast_mul, Int.natCast_mul]; exact hn)
  have sm := pI_smooth hT t1 x hx hI hM he (Std.le_of_lt he1)
  rw [hm] at sm
  have e1 := Std.le_trans (eps_anti (div_pos t1 (pos_of_one_le M1)) (div_le_self (Std.le_of_lt t1) M1)) he
  have e0 := eps_nonneg t1
  have h1 : th ((σ' * σ' : Nat) : ℝ) 0 * (1 + e) ≤ (1 - e) * (r * G ((σ * σ : Nat) : ℝ)) := by
    rw [th_zero t1, G_nat hσ1, G_nat hσ]
    exact core_alg (cast_nonneg σ') (G_pos OrderedRing.zero_lt_one) e0 e1 hr
  have h2 := pow_le_pow_left' (Noise.mul_nonneg' (Std.le_of_lt (th_pos t1 0)) (one_add_nonneg (Std.le_trans e0 e1))) h1 256
  rw [CommSemiring.mul_pow, CommSemiring.mul_pow, CommSemiring.mul_pow] at h2
  have p : (0 : ℝ) < (1 - e) ^ 256 := Noise.pow_pos' (one_sub_pos he1) 256
  have Q : (0 : ℝ) ≤ (𝐪ₙ : ℝ) ^ m := pow_nonneg' (cast_nonneg _) m
  have h4 := Noise.mul_le_left (Noise.mul_nonneg' Q (Std.le_of_lt p)) (pI_mono (T := T) t0 tt)
  exact le_of_mul_le_mul_pos (core_fin sm h2 h4) p

theorem bd_R {σ σ' m B n S : Nat} (hσ : 0 < σ) (hσ' : σ ≤ σ') (hB0 : 0 < B) (hB : 𝐪ₙ ^ m < (B + 1) ^ 256) (hS : 0 < S)
    (h1 : 4 * (256 * (B * B)) ≤ 25 * (σ' * σ')) (h2 : 1287 * σ' * S ≤ n * (1000 * σ)) :
    Bd σ m (((n : ℝ) / (S : ℝ)) ^ 256) := by
  have M0 : (0 : ℝ) < ((256 * (B * B) : Nat) : ℝ) := cast_pos (M_pos hB0)
  have S0 : (0 : ℝ) < (S : ℝ) := cast_pos hS
  refine bd_core (e := (851 : ℝ) / 10000) hσ hσ' hB0 hB (eps_small (le_div M0 ?_)) R_lt ?_
  · have a := cast_le (K := ℝ) h1
    rw [cast_mul 4, cast_mul 25, cast_ofNat 4, cast_ofNat 25] at a
    exact R_alg1 a
  · have a := cast_le (K := ℝ) h2
    rw [cast_mul, cast_mul, cast_mul, cast_mul, cast_ofNat 1287, cast_ofNat 1000] at a
    exact R_alg2 (cast_nonneg σ') S0 (by rw [div_mul _ S0]; exact a)

theorem bd_S {σ m B k : Nat} (hσ : 0 < σ) (hB0 : 0 < B) (hB : 𝐪ₙ ^ m < (B + 1) ^ 256) (hk : 0 < k)
    (h1 : k * (256 * (B * B)) ≤ σ * σ) : Bd σ m ((1 + 4 * ((2 ^ (27 * k) : Nat) : ℝ)⁻¹) ^ 256) := by
  have M0 : (0 : ℝ) < ((256 * (B * B) : Nat) : ℝ) := cast_pos (M_pos hB0)
  have N0 : (0 : ℝ) < ((2 ^ (27 * k) : Nat) : ℝ) := cast_pos (Nat.two_pow_pos _)
  obtain ⟨i0, i1⟩ := inv_two_pow hk
  refine bd_core (e := ((2 ^ (27 * k) : Nat) : ℝ)⁻¹) hσ (Nat.le_refl σ) hB0 hB ?_ (S_lt i0 i1)
    (S_alg (cast_nonneg σ) i0 i1)
  have a := cast_le (K := ℝ) h1
  rw [cast_mul k] at a
  exact le_inv N0 (eps_le_pow k hk (le_div M0 a))

theorem bd_B {σ m b n S S' hi hi' h : Nat} (hσ : 0 < σ) (hb : 0 < b)
    (hbox : 2 * (256 * ((b - 1) * (b - 1))) ^ 256 < 𝐪ₙ ^ (2 * m)) (hS : 0 < S)
    (e1 : (S' : ℝ) * exp (-(((b * b : Nat) : ℝ) / ((8 * (σ * σ) : Nat) : ℝ))) ≤ (hi : ℝ))
    (e2 : (S' : ℝ) * exp (-(((b * b : Nat) : ℝ) / ((σ * σ : Nat) : ℝ))) ≤ (hi' : ℝ))
    (hlt : hi' < S') (hh : 2 * hi * S' ≤ h * (S' - hi'))
    (hn : S * (S' + h) * 100000000 ≤ n * (S' * σ * 250662827)) :
    Bd σ m ((𝐪ₙ : ℝ) ^ m * ((n : ℝ) / (S : ℝ)) ^ 256) := by
  intro T hT hm
  have t0 : (0 : ℝ) < ((σ * σ : Nat) : ℝ) := cast_pos (Nat.mul_pos hσ hσ)
  have b0 : (0 : ℝ) < (b : ℝ) := cast_pos hb
  have S0 : (0 : ℝ) < (S : ℝ) := cast_pos hS
  have S1 : (0 : ℝ) < (S' : ℝ) := cast_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
  have bx := pI_box hT t0 b hb (by rw [hm]; exact hbox)
  have u0 := div_pos t0 (Noise.mul_pos' b0 b0)
  rw [cast_mul b, cast_mul 8, cast_ofNat 8] at e1
  rw [cast_mul b] at e2
  have c2 := cast_le (K := ℝ) hh
  rw [cast_mul, cast_mul, cast_mul, cast_sub (Nat.le_of_lt hlt), cast_ofNat 2] at c2
  have c3 := cast_le (K := ℝ) hn
  rw [cast_mul, cast_mul, cast_mul, cast_mul, cast_mul, cast_add, cast_ofNat 100000000, cast_ofNat 250662827] at c3
  have nar : th (((σ * σ : Nat) : ℝ) / ((b : ℝ) * (b : ℝ))) (1 / 2) ≤ (h : ℝ) / (S' : ℝ) := by
    refine th_half_narrow (e := (hi : ℝ) / (S' : ℝ)) (e' := (hi' : ℝ) / (S' : ℝ)) u0 ?_ ?_ ?_ ?_
    · rw [B_eq1 (ne_of_pos t0) (ne_of_pos b0)]; exact le_div S1 (by rw [CommSemiring.mul_comm]; exact e1)
    · rw [B_eq2 (ne_of_pos t0) (ne_of_pos b0)]; exact le_div S1 (by rw [CommSemiring.mul_comm]; exact e2)
    · apply lt_of_mul_lt_mul_pos _ S1; rw [div_mul _ S1, Semiring.one_mul]; exact cast_lt hlt
    · exact B_alg1 S1 (by rw [div_mul _ S1, div_mul _ S1, div_mul _ S1]; exact c2)
  have fin : 1 + th (((σ * σ : Nat) : ℝ) / ((b : ℝ) * (b : ℝ))) (1 / 2) ≤ (n : ℝ) / (S : ℝ) * G ((σ * σ : Nat) : ℝ) := by
    rw [G_nat hσ]
    exact B_alg2 S0 S1 (div_nonneg (cast_nonneg n) S0) (cast_nonneg σ) nar G_one.1
      (by rw [div_mul _ S1, div_mul _ S0]; exact c3)
  have pw := pow_le_pow_left' (one_add_nonneg (Std.le_of_lt (th_pos u0 (1 / 2)))) fin 256
  rw [CommSemiring.mul_pow] at pw
  have Q : (0 : ℝ) ≤ (𝐪ₙ : ℝ) ^ m := pow_nonneg' (cast_nonneg _) m
  rw [Semiring.mul_assoc]
  exact Noise.mul_le_left Q (Std.le_trans bx pw)

end Sm.W
