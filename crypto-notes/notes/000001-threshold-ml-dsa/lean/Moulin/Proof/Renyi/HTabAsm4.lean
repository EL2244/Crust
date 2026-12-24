import Moulin.Proof.Renyi.HTabExp

open Finset

namespace Moulin.Proof.Renyi.H.Asm
open Moulin.Proof.Renyi.H.Htab

def up (x : ℚ) : ℚ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60
def dn (x : ℚ) : ℚ := 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24

def zz (y : ℚ) : ℚ := y * (160 / 161)
def aa (y : ℚ) : ℚ := zz y / ((1 + zz y) * V)
def gg (y : ℚ) : ℚ := zz y / ((1 - zz y ^ 2) * V)

structure PtOK (y : ℚ) (D dG r0 q s0 qg cnum : ℕ) : Prop where
  y0 : 0 ≤ y
  y1 : y ≤ 1
  a1 : 2 * aa y ≤ 1
  g1 : 2 * gg y ≤ 1
  r0 : up (aa y) * 2 ^ 64 ≤ r0
  q : up (2 * aa y) * 2 ^ 64 ≤ q
  s0 : dn (gg y) * 2 ^ 64 ≤ s0
  qg : dn (2 * gg y) * 2 ^ 64 ≤ qg
  c : 2 ^ 240 ≤ (cnum : ℚ) ^ 2 * (1 - zz y ^ 2)
  dG : 2 * D + 1 ≤ 2 ^ dG

lemma zz_lt {y : ℚ} (h1 : y ≤ 1) : zz y < 1 := by unfold zz; linarith
lemma zz_nonneg {y : ℚ} (h0 : 0 ≤ y) : 0 ≤ zz y := by unfold zz; positivity

lemma aa_nonneg {y : ℚ} (h0 : 0 ≤ y) : 0 ≤ aa y := by
  unfold aa; have := zz_nonneg h0; unfold V Htab.V; positivity

lemma gg_nonneg {y : ℚ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 ≤ gg y := by
  unfold gg
  have h := zz_nonneg h0; have h' := zz_lt h1
  have : 0 < 1 - zz y ^ 2 := by nlinarith
  unfold V Htab.V; positivity

lemma exp_up {x : ℚ} {r : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : up x * 2 ^ 64 ≤ r) :
    Real.exp (x : ℝ) * 2 ^ 64 ≤ (r : ℝ) := by
  have ht := (specTaylor (x : ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1)).1
  have h' : ((up x * 2 ^ 64 : ℚ) : ℝ) ≤ ((r : ℚ) : ℝ) := by exact_mod_cast h
  unfold up at h'; push_cast at h'
  nlinarith [Real.exp_pos (x : ℝ)]

lemma exp_dn {x : ℚ} {r : ℕ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h : dn x * 2 ^ 64 ≤ r) :
    Real.exp (-(x : ℝ)) * 2 ^ 64 ≤ (r : ℝ) := by
  have ht := (specTaylor (x : ℝ) (by exact_mod_cast h0) (by exact_mod_cast h1)).2
  have h' : ((dn x * 2 ^ 64 : ℚ) : ℝ) ≤ ((r : ℚ) : ℝ) := by exact_mod_cast h
  unfold dn at h'; push_cast at h'
  nlinarith [Real.exp_pos (-(x : ℝ))]

lemma c_le {z : ℝ} {cnum : ℕ} (hz0 : 0 ≤ z) (hz1 : z < 1) (h : 2 ^ 240 ≤ (cnum : ℝ) ^ 2 * (1 - z ^ 2)) :
    (√(1 - z ^ 2))⁻¹ ≤ (cnum : ℝ) / 2 ^ 120 := by
  have hp : 0 < 1 - z ^ 2 := by nlinarith
  have hs : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 hp
  rw [inv_le_iff_one_le_mul₀ hs]
  have h2 : (2 : ℝ) ^ 120 ≤ cnum * √(1 - z ^ 2) := by
    have : ((2 : ℝ) ^ 120) ^ 2 ≤ (cnum * √(1 - z ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp.le]; nlinarith
    have hc : 0 ≤ (cnum : ℝ) * √(1 - z ^ 2) := by positivity
    nlinarith [sq_nonneg ((2 : ℝ) ^ 120 - cnum * √(1 - z ^ 2)), sq_nonneg ((2 : ℝ) ^ 120 + cnum * √(1 - z ^ 2))]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

end Moulin.Proof.Renyi.H.Asm
