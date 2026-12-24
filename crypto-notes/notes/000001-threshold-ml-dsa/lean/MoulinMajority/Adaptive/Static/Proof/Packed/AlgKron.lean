-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.AlgKron`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Plan
open Moulin Moulin.Proof.Nonce
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset Moulin.Proof

def sylSign (k p v : ℕ) : Fp := (-1 : Fp) ^ pop (p &&& v) k
theorem land_div_two' (a b : ℕ) : (a &&& b) / 2 = (a / 2) &&& (b / 2) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [← Nat.testBit_succ, Nat.testBit_land, Nat.testBit_land, Nat.testBit_succ, Nat.testBit_succ]
theorem land_mod_two' (a b : ℕ) : (a &&& b) % 2 = a % 2 * (b % 2) := by
  have h := Nat.testBit_land a b 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hab | hab <;> simp_all
theorem sign_succ (k p v : ℕ) : sylSign (k + 1) p v = (-1 : Fp) ^ (p % 2 * (v % 2)) * sylSign k (p / 2) (v / 2) := by
  rw [sylSign, sylSign, pop, pow_add, land_mod_two', land_div_two']
theorem sum_range_two_mul (f : ℕ → Fp) (n : ℕ) : ∑ v ∈ range (2 * n), f v = ∑ v ∈ range n, (f (2 * v) + f (2 * v + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring
theorem sum_sylSign (k : ℕ) : ∀ p w : ℕ, ∑ v ∈ range (2 ^ k), sylSign k p v * sylSign k v w =
    if p % 2 ^ k = w % 2 ^ k then (2 ^ k : Fp) else 0 := by
  induction k with
  | zero => intro p w; simp [sylSign, pop, Nat.mod_one]
  | succ k ih =>
    intro p w
    rw [pow_succ', sum_range_two_mul]
    have e : ∀ v : ℕ, sylSign (k + 1) p (2 * v) * sylSign (k + 1) (2 * v) w + sylSign (k + 1) p (2 * v + 1) * sylSign (k + 1) (2 * v + 1) w =
        (1 + (-1 : Fp) ^ (p % 2 + w % 2)) * (sylSign k (p / 2) v * sylSign k v (w / 2)) := by
      intro v
      have h0 : (2 * v) % 2 = 0 := by omega
      have h1 : (2 * v + 1) % 2 = 1 := by omega
      have d0 : (2 * v) / 2 = v := by omega
      have d1 : (2 * v + 1) / 2 = v := by omega
      simp only [sign_succ, h0, h1, d0, d1, mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_add]
      ring
    rw [sum_congr rfl fun v _ => e v, ← mul_sum, ih, Nat.mod_mul (a := 2), Nat.mod_mul (x := w) (a := 2)]
    rcases Nat.mod_two_eq_zero_or_one p with hp | hp <;> rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
      simp only [hp, hw] <;> split_ifs <;> first | omega | ring
theorem sum_sylSign8 {p w : ℕ} (hp : p < 256) (hw : w < 256) :
    ∑ v ∈ range 256, sylSign 8 p v * sylSign 8 v w = if p = w then 256 else 0 := by
  have h := sum_sylSign 8 p w
  norm_num [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hw] at h
  exact h
theorem two56_ne : (256 : Fp) ≠ 0 := by decide +kernel

theorem mix_mix (x : ℕ → Fp) {p : ℕ} (hp : p < 256) : mix (mix x) p = 256 * x p := by
  have e : ∀ v ∈ range 256, (-1 : Fp) ^ pop (p &&& v) 8 • mix x v =
      ∑ w ∈ range 256, sylSign 8 p v * sylSign 8 v w * x w := by
    intro v hv
    rw [mix, if_pos (mem_range.1 hv), smul_eq_mul, mul_sum]
    exact sum_congr rfl fun w _ => by rw [smul_eq_mul, sylSign, sylSign]; ring
  rw [mix, if_pos hp, sum_congr rfl e, sum_comm,
    sum_congr rfl fun w hw => by rw [← sum_mul, sum_sylSign8 hp (mem_range.1 hw)]]
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.2 hp)]
theorem unmix_mix (x : ℕ → Fp) (p : ℕ) : unmix (mix x) p = x p ∧ mix (unmix x) p = x p := by
  by_cases hp : p < 256
  · refine ⟨?_, ?_⟩
    · rw [unmix, if_pos hp, mix_mix x hp, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two56_ne, one_mul]
    · have h1 : mix (unmix x) p = (256 : Fp)⁻¹ * mix (mix x) p := by
        have l : mix (mix x) p = ∑ v ∈ range 256, (-1 : Fp) ^ pop (p &&& v) 8 • mix x v := if_pos hp
        have r : mix (unmix x) p = ∑ v ∈ range 256, (-1 : Fp) ^ pop (p &&& v) 8 • unmix x v := if_pos hp
        rw [l, r, mul_sum]
        exact sum_congr rfl fun v hv => by
          rw [show unmix x v = (256 : Fp)⁻¹ • mix x v from if_pos (mem_range.1 hv), smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring
      rw [h1, mix_mix x hp, ← mul_assoc, inv_mul_cancel₀ two56_ne, one_mul]
  · exact ⟨(if_neg hp).trans (if_neg hp), (if_neg hp).trans (if_neg hp)⟩

theorem sum_units (f : ℕ → Fp) (m n : ℕ) : ∑ h ∈ range (m * n), f h = ∑ b ∈ range n, ∑ j ∈ range m, f (m * b + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
theorem cast_sign (n : ℕ) : (((if n % 2 = 0 then 1 else -1 : ℤ)) : Fp) = (-1 : Fp) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [if_pos (Nat.even_iff.1 h), h.neg_one_pow, Int.cast_one]
  · rw [if_neg (by rw [Nat.odd_iff.1 h]; omega), h.neg_one_pow, Int.cast_neg, Int.cast_one]
theorem hd_eq (x : ℕ → Fp) (g : Fin 11264) : ∑ h : Fin 11264, (Hd g h : Fp) * x h =
    ∑ e ∈ range 44, (Pal (g / 256) e : Fp) * mix (fun v => x (256 * e + v)) (g % 256) := by
  let F (h : ℕ) : Fp := ((Pal (g.val / 256) (h / 256) *
    (if pop (g.val % 256 &&& h % 256) 8 % 2 = 0 then 1 else -1) : ℤ) : Fp) * x h
  have : ∑ h : Fin 11264, (Hd g h : Fp) * x h = ∑ h : Fin 11264, F h := rfl
  rw [this, Fin.sum_univ_eq_sum_range F 11264, show range 11264 = range (256 * 44) from rfl, sum_units]
  refine sum_congr rfl fun e he => ?_
  have hg : g.val % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [show mix (fun v => x (256 * e + v)) (g % 256) = ∑ v ∈ range 256, (-1 : Fp) ^ pop (g % 256 &&& v) 8 • x (256 * e + v)
    from if_pos hg, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_range] at he hv
  have h1 : (256 * e + v) / 256 = e := by omega
  have h2 : (256 * e + v) % 256 = v := by omega
  simp only [F, h1, h2, Int.cast_mul, cast_sign, smul_eq_mul]
  ring
theorem kron : Kron := ⟨unmix_mix, hd_eq⟩
end MoulinMajority.Adaptive.Packed
