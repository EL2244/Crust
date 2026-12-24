import Rime.Mldsa87.Proof.Lemmas.NwPivot
import Rime.Mldsa87.Proof.Lemmas.Spec
open Rime.Mldsa87
noncomputable section
namespace Rime.Lemmas.OneRound.Lat.Nw
open Finset Function Rime.Mldsa87
open Rime.Lemmas.Binding.Ring (om om_prim om_256 om_conj om_ne zz ev cR slotM SpecOk)
open scoped ComplexConjugate

theorem om_pow (e : ℕ) : om ^ e = ⟨Real.cos (Real.pi * e / 256), Real.cos (Real.pi * (e + 384 : ℕ) / 256)⟩ := by
  have h : om ^ e = Complex.exp (((Real.pi * e / 256 : ℝ) : ℂ) * Complex.I) := by
    rw [om, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have s : Real.cos (Real.pi * (e + 384 : ℕ) / 256) = Real.sin (Real.pi * e / 256) := by
    rw [← Real.cos_sub_pi_div_two, ← Real.cos_add_two_pi (Real.pi * e / 256 - Real.pi / 2)]
    congr 1; push_cast; ring
  rw [h, s]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

theorem cs_gap (e : ℕ) : ‖cx (cs e, cs (e + 384)) - ((2 ^ 14 : ℝ) : ℂ) * om ^ e‖ ≤ 1.4143 * (1 / 2) := by
  refine norm_le_of_parts ?_ ?_
  · rw [Complex.sub_re, Complex.re_ofReal_mul, om_pow, abs_sub_comm]; exact abs_sub_round _
  · rw [Complex.sub_im, Complex.im_ofReal_mul, om_pow, abs_sub_comm]; exact abs_sub_round _

theorem atRoot_gap (s : Fin 128) (f : Fin 256 → ℤ) {b : ℝ} (h : ∀ p, |(f p : ℝ)| ≤ b / 2) :
    ‖cx (atRoot s f) - ((2 ^ 14 : ℝ) : ℂ) * ev (cR f) (zz s)‖ ≤ 2 ^ 14 * 0.005525 * b := by
  have hb : 0 ≤ b := by have := (abs_nonneg _).trans (h 0); linarith
  have e : cx (atRoot s f) - ((2 ^ 14 : ℝ) : ℂ) * ev (cR f) (zz s) = ∑ p : Fin 256, ((f p : ℝ) : ℂ) *
      (cx (cs (p * (2 * s + 1)), cs (p * (2 * s + 1) + 384)) - ((2 ^ 14 : ℝ) : ℂ) * om ^ (p.val * (2 * s.val + 1))) := by
    have a : cx (atRoot s f) = ∑ p : Fin 256, ((f p : ℝ) : ℂ) * cx (cs (p * (2 * s + 1)), cs (p * (2 * s + 1) + 384)) := by
      apply Complex.ext
      · rw [Complex.re_sum]; simp only [Complex.re_ofReal_mul, cx, atRoot, Int.cast_sum, Int.cast_mul]
      · rw [Complex.im_sum]; simp only [Complex.im_ofReal_mul, cx, atRoot, Int.cast_sum, Int.cast_mul]
    rw [a, ev, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [zz, ← pow_mul, mul_comm (2 * s.val + 1), cR]; ring
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (b / 2 * (1.4143 * (1 / 2))) fun p _ => ?_).trans ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (h p) (cs_gap _) (norm_nonneg _) (by linarith)
  · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; nlinarith

theorem root_cases {ζ : ℂ} (h : ζ ^ 256 = -1) : ∃ s : Fin 128, ζ = zz s ∨ ζ = conj (zz s) := by
  have h1 : ζ ^ 512 = 1 := by rw [show 512 = 256 * 2 from rfl, pow_mul, h]; norm_num
  obtain ⟨i, hi, rfl⟩ := om_prim.eq_pow_of_pow_eq_one h1
  rw [← pow_mul, mul_comm, pow_mul, om_256] at h
  rcases Nat.even_or_odd i with e | ⟨j, rfl⟩
  · rw [e.neg_one_pow] at h; norm_num at h
  by_cases c : j < 128
  · exact ⟨⟨j, c⟩, .inl rfl⟩
  · refine ⟨⟨255 - j, by omega⟩, .inr ?_⟩
    rw [zz, map_pow, om_conj, inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, show 2 * j + 1 + (2 * (255 - j) + 1) = 512 by omega]
    exact om_prim.pow_eq_one

theorem ev_conj (x : Fin 256 → ℝ) (ζ : ℂ) : ev x (conj ζ) = conj (ev x ζ) := by
  simp only [ev, map_sum, map_mul, map_pow, Complex.conj_ofReal]

theorem poly_le {ρ : Mldsa87.Row} (u : Digits ρ) (a : Fin ρ.m) (p : Fin 256) : |(u.poly a p : ℝ)| ≤ (ρ.bases[a] : ℝ) / 2 := by
  have h1 := (u a p).2
  have h2 : ((ρ.bases[a] / 2 : ℕ) : ℝ) ≤ (ρ.bases[a] : ℝ) / 2 := Nat.cast_div_le
  have h3 : ((u a p).val : ℝ) ≤ 2 * ((ρ.bases[a] / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 h1
  have h4 : (0 : ℝ) ≤ (u a p).val := Nat.cast_nonneg _
  have h5 : (u.poly a p : ℝ) = ((u a p).val : ℝ) - ((ρ.bases[a] / 2 : ℕ) : ℝ) := by
    rw [Digits.poly, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  rw [h5, abs_le]; constructor <;> linarith

theorem sum_squares (l : List ℕ) : ((l.map fun b : ℕ => (b : ℝ) ^ 2).sum : ℝ) = ∑ a : Fin l.length, (l[a] : ℝ) ^ 2 :=
  (Fin.sum_univ_fun_getElem l fun b : ℕ => (b : ℝ) ^ 2).symm

theorem stretch_root (ρ : Mldsa87.Row) (u : Fin ρ.K → Digits ρ) (hl : ρ.lam < 2 ^ 19) (h : narrow u = true) (s : Fin 128) :
    Stretch (fun a k => ev (cR ((u k).poly a)) (zz s))
      (√(ρ.lam + (min ρ.K ρ.m : ℝ) * (3.5 * (min ρ.K ρ.m : ℝ) + 3) / 2 ^ 11) +
        0.005525 * √(ρ.K * (ρ.bases.map fun b : ℕ => (b : ℝ) ^ 2).sum)) := by
  have hs := of_decide_eq_true h s
  have hW : Stretch (fun a k => cx (atRoot s ((u k).poly a)))
      (2 ^ 14 * √(ρ.lam + (min ρ.K ρ.m : ℝ) * (3.5 * (min ρ.K ρ.m : ℝ) + 3) / 2 ^ 11)) := by
    by_cases c : ρ.K ≤ ρ.m
    · rw [if_pos c] at hs
      rw [min_eq_left (by exact_mod_cast c)]
      exact (stretch_of_narrowAt hl hs).swap (by positivity)
    · rw [if_neg c] at hs
      rw [min_eq_right (by exact_mod_cast (not_le.1 c).le)]
      exact stretch_of_narrowAt hl hs
  have hB := sum_squares ρ.bases
  have hE : Stretch (fun a k => cx (atRoot s ((u k).poly a)) - ((2 ^ 14 : ℝ) : ℂ) * ev (cR ((u k).poly a)) (zz s))
      (2 ^ 14 * (0.005525 * √(ρ.K * (ρ.bases.map fun b : ℕ => (b : ℝ) ^ 2).sum))) := by
    refine stretch_of_entries (by positivity) ?_
    rw [hB, mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun a _ => (sum_le_card_nsmul _ _ ((2 ^ 14 * 0.005525 * (ρ.bases[a] : ℝ)) ^ 2) fun k _ => ?_).trans ?_
    · exact pow_le_pow_left₀ (norm_nonneg _) (atRoot_gap s _ (poly_le (u k) a)) 2
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; exact le_of_eq (by ring)
  have := hW.near (S := fun a k => ev (cR ((u k).poly a)) (zz s)) (c := 2 ^ 14) (by positivity) hE fun a k => by ring
  rwa [← mul_add, mul_div_cancel_left₀ _ (by positivity)] at this
end Rime.Lemmas.OneRound.Lat.Nw

namespace Rime.Lemmas.OneRound.Lat
open Rime.Lemmas.OneRound.Lat.Nw Rime.Lemmas.Binding.Ring
theorem narrows : Narrows := by
  intro ρ u hl h ζ hζ
  obtain ⟨s, rfl | rfl⟩ := root_cases hζ
  · have := Stretch.posSemidef (S := slotM (fun k a => (u k).poly a) (zz s)) (stretch_root ρ u hl h s)
    convert this
    rfl
  · have a := (stretch_root ρ u hl h s).conj
    simp only [← ev_conj] at a
    have := Stretch.posSemidef (S := slotM (fun k a => (u k).poly a) (starRingEnd ℂ (zz s))) a
    convert this
    rfl
end Rime.Lemmas.OneRound.Lat
