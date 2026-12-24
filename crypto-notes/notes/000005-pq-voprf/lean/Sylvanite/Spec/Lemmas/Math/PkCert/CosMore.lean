import Sylvanite.Spec.Math.PkCert.Cos
/-!
Error bounds for `c1`, `cosPair` and `cosFix` relative to `sc * c2`, using `mul_step` to bound error growth in scaled
integer products divided by `sc`.
-/
namespace Sylvanite.Math.PkCert
open Real

theorem c1_spec : |(c1 : ℝ) - sc * c2 1| ≤ 1 := by
  have h1 := lo_le 8 ((c1 - 1) / sc) (by decide +kernel)
  have h2 := le_hi 8 ((c1 + 1) / sc) (by decide +kernel)
  have hs : (0 : ℝ) < sc := by norm_num [sc]
  have e : c2 1 = 2 * cos (π / 2 ^ (8 + 1)) := by rw [c2]; norm_num
  push_cast at h1 h2
  rw [div_le_iff₀ hs] at h1
  rw [le_div_iff₀ hs] at h2
  rw [e, abs_le]; constructor <;> linarith

theorem mul_step {a b : ℤ} {x y E : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hE : E ≤ sc)
    (ha : |a - sc * x| ≤ E) (hb : |b - sc * y| ≤ E) :
    |((a * b / sc : ℤ) : ℝ) - sc * (x * y)| ≤ 5 * E + 1 := by
  have hs : (0 : ℝ) < sc := by norm_num [sc]
  have hs' : (0 : ℤ) < sc := by norm_num [sc]
  have hE0 : 0 ≤ E := (abs_nonneg _).trans ha
  have h1 : (sc : ℝ) * ((a * b / sc : ℤ) : ℝ) + ((a * b % sc : ℤ) : ℝ) = a * b := by
    exact_mod_cast Int.mul_ediv_add_emod (a * b) sc
  have h2 : (0 : ℝ) ≤ ((a * b % sc : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg _ hs'.ne'
  have h3 : ((a * b % sc : ℤ) : ℝ) ≤ sc := by exact_mod_cast (Int.emod_lt_of_pos _ hs').le
  set α := a - sc * x
  set β := b - sc * y
  have e : (sc : ℝ) * (((a * b / sc : ℤ) : ℝ) - sc * (x * y))
      = sc * (x * β) + sc * (y * α) + α * β - ((a * b % sc : ℤ) : ℝ) := by
    simp only [α, β]; linarith
  have i1 : |x * β| ≤ 2 * E := by rw [abs_mul]; gcongr
  have i2 : |y * α| ≤ 2 * E := by rw [abs_mul]; gcongr
  have i3 : |α * β| ≤ sc * E := by rw [abs_mul]; exact mul_le_mul (ha.trans hE) hb (abs_nonneg _) hs.le
  rw [abs_le] at i1 i2 i3 ⊢
  constructor <;> refine le_of_mul_le_mul_left ?_ hs <;> rw [e] <;> nlinarith [i1.1, i1.2, i2.1, i2.2]

theorem cosPair_spec (k u : ℕ) (hk : k ≤ 10) (hu : u < 2 ^ k) :
    |((cosPair k u).1 : ℝ) - sc * c2 u| ≤ 7 ^ k ∧ |((cosPair k u).2 : ℝ) - sc * c2 (u + 1)| ≤ 7 ^ k := by
  induction k generalizing u with
  | zero =>
    obtain rfl : u = 0 := by simpa using hu
    exact ⟨by simp [cosPair, c2, mul_comm], by simpa [cosPair] using c1_spec⟩
  | succ k ih =>
    obtain ⟨ha, hb⟩ := ih (u / 2) (by omega) (by rw [pow_succ] at hu; omega)
    have hE : (7 : ℝ) ^ k ≤ sc := (pow_le_pow_right₀ (by norm_num) (by omega : k ≤ 10)).trans
      (by norm_num [sc])
    have h1 : (1 : ℝ) ≤ 7 ^ k := one_le_pow₀ (by norm_num)
    have haa := mul_step (abs_c2 _) (abs_c2 _) hE ha ha
    have hab := mul_step (abs_c2 _) (abs_c2 _) hE ha hb
    have hbb := mul_step (abs_c2 _) (abs_c2 _) hE hb hb
    have hc := c1_spec
    have e0 : c2 0 = 2 := by simp [c2]
    have f0 := c2_add (u / 2) 0
    have f1 := c2_add (u / 2) 1
    have f2 := c2_add (u / 2 + 1) 0
    rw [cosPair]
    generalize cosPair k (u / 2) = p at *
    obtain ⟨a, b⟩ := p
    simp only [add_zero, e0] at *
    rw [abs_le] at haa hab hbb hc
    split_ifs with hp
    · rw [show 2 * (u / 2) = u by omega] at f0 f1
      rw [f0, f1, abs_le, abs_le, pow_succ]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [haa.1, haa.2, hab.1, hab.2, hc.1, hc.2]
    · rw [show 2 * (u / 2) + 1 = u by omega] at f1
      rw [show 2 * (u / 2 + 1) = u + 1 by omega] at f2
      rw [f1, f2, abs_le, abs_le, pow_succ]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hbb.1, hbb.2, hab.1, hab.2, hc.1, hc.2]

theorem cosFix_spec (u : ℕ) : |(cosFix u : ℝ) - sc * c2 u| ≤ 7 ^ 10 := by
  have h := (cosPair_spec 10 (u % 1024) le_rfl (Nat.mod_lt _ (by norm_num))).1
  have := cos_mod (N := 512) u
  simp only [c2] at h ⊢
  norm_num at this h ⊢
  rwa [← this]

end Sylvanite.Math.PkCert
