import Model.Smooth.ThetaNum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G eps exp rho

noncomputable def DG (t c : ℝ) (k : Int) : ℝ := rho t ((k : ℝ) - c) / th t c

variable {s t c : ℝ}

theorem kn_div_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Field.div_eq_mul_inv]; exact Noise.mul_pos' ha (Noise.inv_pos' hb)

theorem kn_div_le {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) : a / b ≤ c / d := by
  apply Noise.le_of_mul_le (Noise.mul_pos' hb hd)
  have e1 : b * d * (a / b) = a * d := by have : b ≠ 0 := by grind
                                          grind
  have e2 : b * d * (c / d) = c * b := by have : d ≠ 0 := by grind
                                          grind
  rw [e1, e2]; exact h

theorem kn_div_eq {x y w : ℝ} (hy : y ≠ 0) (h : x = w * y) : x / y = w := by
  rw [h]; grind

theorem DG_pos (ht : 0 < t) (c : ℝ) (k : Int) : 0 < DG t c k := kn_div_pos (rho_pos _ _) (th_pos ht c)

theorem kn_DG_mul_th (ht : 0 < t) (c : ℝ) (k : Int) : DG t c k * th t c = rho t ((k : ℝ) - c) := by
  have p := th_pos ht c
  unfold DG; exact Field.div_mul_cancel (by grind)

theorem DG_hasSum (ht : 0 < t) (c : ℝ) : HasSum All (DG t c) 1 := by
  have p := th_pos ht c
  have h := (th_hasSum ht c).mul_right (c := (th t c)⁻¹) (Std.le_of_lt (Noise.inv_pos' p))
  rw [Field.mul_inv_cancel (by grind)] at h
  exact h.congr (fun _ => Iff.rfl) (fun k _ => by unfold DG; rw [Field.div_eq_mul_inv])

theorem kn_DG_le_one (ht : 0 < t) (c : ℝ) (k : Int) : DG t c k ≤ 1 := (DG_hasSum ht c).term_le (a := k) trivial

theorem DG_shift (ht : 0 < t) (c : ℝ) (k n : Int) : DG t (c + n) (k + n) = DG t c k := by
  unfold DG
  rw [th_add_int ht, Ring.intCast_add, show (k : ℝ) + (n : ℝ) - (c + n) = (k : ℝ) - c by grind]

theorem kn_DG_neg (t : ℝ) (k : Int) : DG t 0 (-k) = DG t 0 k := by
  unfold DG
  rw [Ring.intCast_neg, show -(k : ℝ) - 0 = -((k : ℝ) - 0) by grind, rho_neg]

theorem DG_le (ht : 0 < t) (he : eps t < 1) (c : ℝ) (k : Int) : DG t c k * (G t * (1 - eps t)) ≤ rho t ((k : ℝ) - c) := by
  rw [← kn_DG_mul_th ht c k]
  exact Noise.mul_le_left (Std.le_of_lt (DG_pos ht c k)) (le_th ht c)

theorem le_DG (ht : 0 < t) (c : ℝ) (k : Int) : rho t ((k : ℝ) - c) ≤ DG t c k * (G t * (1 + eps t)) := by
  rw [← kn_DG_mul_th ht c k]
  exact Noise.mul_le_left (Std.le_of_lt (DG_pos ht c k)) (th_le ht c)

theorem kn_DG_zero_le (ht : 0 < t) (k : Int) : DG t 0 k * G t ≤ rho t ((k : ℝ) - 0) := by
  rw [← kn_DG_mul_th ht 0 k, th_zero ht]
  have a := eps_nonneg ht
  have b := G_pos ht
  have c := Noise.mul_nonneg' (Std.le_of_lt b) a
  exact Noise.mul_le_left (Std.le_of_lt (DG_pos ht 0 k)) (by grind)

theorem DG_mgf (ht : 0 < t) (c μ : ℝ) :
    HasSum All (fun k : Int => DG t c k * exp (μ * ((k : ℝ) - c))) (exp (μ * μ * t / 2) * th t (c + μ * t) / th t c) := by
  have p := th_pos ht c
  have h := (th_hasSum ht (c + μ * t)).mul_left (c := exp (μ * μ * t / 2) * (th t c)⁻¹)
    (Std.le_of_lt (Noise.mul_pos' (exp_pos _) (Noise.inv_pos' p)))
  have e : exp (μ * μ * t / 2) * (th t c)⁻¹ * th t (c + μ * t) = exp (μ * μ * t / 2) * th t (c + μ * t) / th t c := by
    rw [Field.div_eq_mul_inv]; grind
  rw [e] at h
  refine h.congr (fun _ => Iff.rfl) (fun k _ => ?_)
  have r := rho_tilt ht μ ((k : ℝ) - c)
  rw [show (k : ℝ) - c - μ * t = (k : ℝ) - (c + μ * t) by grind] at r
  unfold DG; rw [Field.div_eq_mul_inv (rho _ _)]
  generalize (th t c)⁻¹ = j at *
  grind

theorem kn_th_ratio (ht : 0 < t) (he : eps t < 1) (c c' : ℝ) : th t c' / th t c ≤ (1 + eps t) / (1 - eps t) := by
  apply kn_div_le (th_pos ht c) (by grind)
  have a := Noise.mul_le_right (c := 1 - eps t) (by grind) (th_le ht c')
  have e0 := eps_nonneg ht
  have b := Noise.mul_le_left (c := 1 + eps t) (by grind) (le_th ht c)
  grind

theorem kn_tail_half (ht : 0 < t) (he : eps t < 1) (c μ r : ℝ) :
    SumLe (fun k : Int => 0 ≤ μ * ((k : ℝ) - c) - r) (DG t c)
      (exp (μ * μ * t / 2 - r) * ((1 + eps t) / (1 - eps t))) := by
  have h := ((DG_mgf ht c μ).ub.mul_left (c := exp (-r)) (Std.le_of_lt (exp_pos _)))
  have b : exp (-r) * (exp (μ * μ * t / 2) * th t (c + μ * t) / th t c)
      ≤ exp (μ * μ * t / 2 - r) * ((1 + eps t) / (1 - eps t)) := by
    have e1 : exp (μ * μ * t / 2 - r) = exp (-r) * exp (μ * μ * t / 2) := by rw [← exp_add]; congr 1; grind
    have e2 := Noise.mul_le_left (c := exp (μ * μ * t / 2 - r)) (Std.le_of_lt (exp_pos _)) (kn_th_ratio ht he c (c + μ * t))
    rw [← Field.mul_div]
    rw [e1] at e2 ⊢
    generalize th t (c + μ * t) / th t c = u at *
    grind
  refine (h.trans b).mono (fun _ _ => trivial) (fun k hk => ?_)
  have e1 : exp (-r) * exp (μ * ((k : ℝ) - c)) = exp (μ * ((k : ℝ) - c) - r) := by rw [← exp_add]; congr 1; grind
  have e2 := add_one_le_exp (μ * ((k : ℝ) - c) - r)
  have e3 := Noise.mul_le_left (c := DG t c k) (Std.le_of_lt (DG_pos ht c k))
    (show 1 ≤ exp (-r) * exp (μ * ((k : ℝ) - c)) by rw [e1]; grind)
  grind

theorem DG_tail (ht : 0 < t) (he : eps t < 1) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    SumLe (fun k : Int => r ≤ (k : ℝ) - c ∨ (k : ℝ) - c ≤ -r) (DG t c) (2 * rho t r * ((1 + eps t) / (1 - eps t))) := by
  have t0 : t ≠ 0 := by grind
  have h1 := kn_tail_half ht he c (r / t) (r * r / t)
  have h2 := kn_tail_half ht he c (-(r / t)) (r * r / t)
  have e1 : r / t * (r / t) * t / 2 - r * r / t = -(r * r / (2 * t)) := by grind
  have e2 : -(r / t) * -(r / t) * t / 2 - r * r / t = -(r * r / (2 * t)) := by grind
  have m : 0 ≤ r / t := by
    rw [Field.div_eq_mul_inv]; exact Noise.mul_nonneg' hr (Std.le_of_lt (Noise.inv_pos' ht))
  rw [e1] at h1; rw [e2] at h2
  have e3 : 2 * rho t r * ((1 + eps t) / (1 - eps t)) = exp (-(r * r / (2 * t))) * ((1 + eps t) / (1 - eps t))
      + exp (-(r * r / (2 * t))) * ((1 + eps t) / (1 - eps t)) := by
    unfold rho; generalize (1 + eps t) / (1 - eps t) = u; grind
  rw [e3]
  refine h1.union h2 (fun k hk => ?_)
  have e4 : r * r / t = r / t * r := by grind
  rw [e4]
  rcases hk with hk | hk
  · left; have := Noise.mul_nonneg' m (show 0 ≤ (k : ℝ) - c - r by grind); grind
  · right; have := Noise.mul_nonneg' m (show 0 ≤ -r - ((k : ℝ) - c) by grind); grind

noncomputable def blurThen (s t h c : ℝ) (k : Int) : ℝ :=
  tsum All (fun j : Int => DG (s / (h * h)) 0 j * DG t (c + h * (j : ℝ)) k)

theorem blurThen_hasSum (hs : 0 < s) (ht : 0 < t) {h : ℝ} (hh : 0 < h) (c : ℝ) (k : Int) :
    HasSum All (fun j : Int => DG (s / (h * h)) 0 j * DG t (c + h * (j : ℝ)) k) (blurThen s t h c k) := by
  have hs' := kn_div_pos hs (Noise.mul_pos' hh hh)
  unfold blurThen
  refine (DG_hasSum hs' 0).sub (fun _ _ => trivial)
    (fun j _ => Std.le_of_lt (Noise.mul_pos' (DG_pos hs' 0 j) (DG_pos ht _ k))) (fun j _ => ?_)
  have := Noise.mul_le_left (Std.le_of_lt (DG_pos hs' 0 j)) (kn_DG_le_one ht (c + h * (j : ℝ)) k)
  grind

theorem kn_blur_facts (hs : 0 < s) (ht : 0 < t) {h : ℝ} (hh : 0 < h) (c : ℝ) (k : Int) :
    0 < s / (h * h) ∧ 0 < s * t / (s + t) ∧ 0 < s * t / (s + t) / (h * h) ∧
    eps (s / (h * h)) ≤ eps (s * t / (s + t) / (h * h)) ∧ eps (s + t) ≤ eps t ∧
    G (s / (h * h)) * G t = G (s * t / (s + t) / (h * h)) * G (s + t) ∧
    ∀ j : Int, rho (s / (h * h)) ((j : ℝ) - 0) * rho t ((k : ℝ) - (c + h * (j : ℝ)))
      = rho (s + t) ((k : ℝ) - c) * rho (s * t / (s + t)) (h * (j : ℝ) - ((k : ℝ) - c) * s / (s + t)) := by
  have h2 := Noise.mul_pos' hh hh
  have hst : 0 < s + t := by grind
  have a := kn_div_pos hs h2
  have b := kn_div_pos (Noise.mul_pos' hs ht) hst
  have d := kn_div_pos b h2
  have n1 : h ≠ 0 := by grind
  have n2 : s + t ≠ 0 := by grind
  have n3 : h * h ≠ 0 := by grind
  have le1 : s * t / (s + t) ≤ s := by
    have := kn_div_le (a := s * t) (b := s + t) (c := s) (d := 1) hst (by grind)
      (by have := Noise.mul_pos' hs hs; grind)
    rwa [show s / 1 = s by grind] at this
  refine ⟨a, b, d, eps_anti d (kn_div_le h2 h2 (Noise.mul_le_right (Std.le_of_lt h2) le1)), eps_anti ht (by grind),
    G_mul a ht d hst (by grind), fun j => ?_⟩
  have r := rho_mul hs ht 0 (h * (j : ℝ)) ((k : ℝ) - c)
  have sc := rho_scale n1 a ((j : ℝ) - 0)
  rw [show h * h * (s / (h * h)) = s by grind, show h * ((j : ℝ) - 0) = h * (j : ℝ) - 0 by grind] at sc
  rw [sc, show (k : ℝ) - c - h * (j : ℝ) = (k : ℝ) - (c + h * (j : ℝ)) by grind, show (k : ℝ) - c - 0 = (k : ℝ) - c by grind,
    show 0 + ((k : ℝ) - c) * s / (s + t) = ((k : ℝ) - c) * s / (s + t) by grind] at r
  exact r

theorem DG_le_blur (hs : 0 < s) (ht : 0 < t) {h e : ℝ} (hh : 0 < h) (he1 : e < 1) (h1 : eps t ≤ e)
    (h2 : eps (s * t / (s + t) / (h * h)) ≤ e) (c : ℝ) (k : Int) :
    DG (s + t) c k * ((1 - e) * (1 - e)) ≤ (1 + e) * (1 + e) * blurThen s t h c k := by
  obtain ⟨a, b, d, e1, e2, gm, rr⟩ := kn_blur_facts hs ht hh c k
  have hst : 0 < s + t := by grind
  have e0 : 0 ≤ e := Std.le_trans (eps_nonneg ht) h1
  have g1 := G_pos a
  have g2 := G_pos ht
  have g3 := G_pos d
  have g4 := G_pos hst
  have K0 : 0 ≤ G (s / (h * h)) * (1 + e) * (G t * (1 + e)) :=
    Noise.mul_nonneg' (Noise.mul_nonneg' (by grind) (by grind)) (Noise.mul_nonneg' (by grind) (by grind))
  have L := (grid_hasSum b (show h ≠ 0 by grind) (((k : ℝ) - c) * s / (s + t))).mul_left
    (c := rho (s + t) ((k : ℝ) - c)) (Std.le_of_lt (rho_pos _ _))
  have R := (blurThen_hasSum hs ht hh c k).mul_left K0
  have key := L.le R.ub (fun _ _ => trivial) (fun j _ => by
    rw [← rr j]
    have u1 := Std.le_trans (le_DG a 0 j) (Noise.mul_le_left (Std.le_of_lt (DG_pos a 0 j))
      (Noise.mul_le_left (Std.le_of_lt g1) (show 1 + eps (s / (h * h)) ≤ 1 + e by grind)))
    have u2 := Std.le_trans (le_DG ht (c + h * (j : ℝ)) k) (Noise.mul_le_left (Std.le_of_lt (DG_pos ht _ k))
      (Noise.mul_le_left (Std.le_of_lt g2) (show 1 + eps t ≤ 1 + e by grind)))
    have u3 := Noise.mul_le_mul4 (Std.le_of_lt (rho_pos _ _)) u1 (Std.le_of_lt (rho_pos _ _)) u2
    refine Std.le_trans u3 (Std.le_of_eq ?_)
    grind)
  have l1 := Std.le_trans (Noise.mul_le_left (Std.le_of_lt g3)
    (show 1 - e ≤ 1 - eps (s * t / (s + t) / (h * h)) by grind)) (le_th d (((k : ℝ) - c) * s / (s + t) / h))
  have l2 := Noise.mul_le_left (Std.le_of_lt (rho_pos (s + t) ((k : ℝ) - c))) l1
  have l3 := Std.le_trans (Noise.mul_le_left (Std.le_of_lt (DG_pos hst c k))
    (Noise.mul_le_left (Std.le_of_lt g4) (show 1 - e ≤ 1 - eps (s + t) by grind))) (DG_le hst (by grind) c k)
  have l4 := Noise.mul_le_right (c := G (s * t / (s + t) / (h * h)) * (1 - e))
    (Noise.mul_nonneg' (by grind) (by grind)) l3
  apply Noise.le_of_mul_le (Noise.mul_pos' g3 g4)
  have l5 := Std.le_trans l4 (Std.le_trans l2 key)
  have f1 : G (s / (h * h)) * (1 + e) * (G t * (1 + e)) * blurThen s t h c k
      = G (s / (h * h)) * G t * ((1 + e) * (1 + e) * blurThen s t h c k) := by grind
  rw [f1, gm] at l5
  refine Std.le_trans (Std.le_of_eq ?_) l5
  grind

theorem blur_le_DG (hs : 0 < s) (ht : 0 < t) {h e : ℝ} (hh : 0 < h) (he1 : e < 1) (h1 : eps t ≤ e)
    (h2 : eps (s * t / (s + t) / (h * h)) ≤ e) (c : ℝ) (k : Int) :
    blurThen s t h c k * (1 - e) ≤ (1 + e) * (1 + e) * DG (s + t) c k := by
  obtain ⟨a, b, d, e1, e2, gm, rr⟩ := kn_blur_facts hs ht hh c k
  have hst : 0 < s + t := by grind
  have e0 : 0 ≤ e := Std.le_trans (eps_nonneg ht) h1
  have g1 := G_pos a
  have g2 := G_pos ht
  have g3 := G_pos d
  have g4 := G_pos hst
  have K0 : 0 ≤ G (s / (h * h)) * (G t * (1 - e)) :=
    Noise.mul_nonneg' (by grind) (Noise.mul_nonneg' (by grind) (by grind))
  have R := (grid_hasSum b (show h ≠ 0 by grind) (((k : ℝ) - c) * s / (s + t))).mul_left
    (c := rho (s + t) ((k : ℝ) - c)) (Std.le_of_lt (rho_pos _ _))
  have L := (blurThen_hasSum hs ht hh c k).mul_left K0
  have key := L.le R.ub (fun _ _ => trivial) (fun j _ => by
    rw [← rr j]
    have u1 := kn_DG_zero_le a j
    have u2 := Std.le_trans (Noise.mul_le_left (Std.le_of_lt (DG_pos ht (c + h * (j : ℝ)) k))
      (Noise.mul_le_left (Std.le_of_lt g2) (show 1 - e ≤ 1 - eps t by grind))) (DG_le ht (by grind) (c + h * (j : ℝ)) k)
    have u3 := Noise.mul_le_mul4 (Std.le_of_lt (Noise.mul_pos' (DG_pos a 0 j) g1)) u1
      (Noise.mul_nonneg' (Std.le_of_lt (DG_pos ht (c + h * (j : ℝ)) k))
        (Noise.mul_nonneg' (Std.le_of_lt g2) (show 0 ≤ 1 - e by grind))) u2
    refine Std.le_trans (Std.le_of_eq ?_) u3
    grind)
  have l1 := Std.le_trans (th_le d (((k : ℝ) - c) * s / (s + t) / h)) (Noise.mul_le_left (Std.le_of_lt g3)
    (show 1 + eps (s * t / (s + t) / (h * h)) ≤ 1 + e by grind))
  have l2 := Noise.mul_le_left (Std.le_of_lt (rho_pos (s + t) ((k : ℝ) - c))) l1
  have l3 := Std.le_trans (le_DG hst c k) (Noise.mul_le_left (Std.le_of_lt (DG_pos hst c k))
    (Noise.mul_le_left (Std.le_of_lt g4) (show 1 + eps (s + t) ≤ 1 + e by grind)))
  have l4 := Noise.mul_le_right (c := G (s * t / (s + t) / (h * h)) * (1 + e))
    (Noise.mul_nonneg' (by grind) (by grind)) l3
  apply Noise.le_of_mul_le (Noise.mul_pos' g3 g4)
  have l5 := Std.le_trans key (Std.le_trans l2 l4)
  have f1 : G (s / (h * h)) * (G t * (1 - e)) * blurThen s t h c k
      = G (s / (h * h)) * G t * (blurThen s t h c k * (1 - e)) := by grind
  rw [f1, gm] at l5
  refine Std.le_trans l5 (Std.le_of_eq ?_)
  grind

theorem kn_rho_pow (t x : ℝ) (n : Nat) : rho t x ^ n = exp ((n : ℝ) * -(x * x / (2 * t))) := by
  unfold rho; rw [exp_nat_mul]

theorem DG_renyi (ht : 0 < t) (b : Nat) (a : Int) :
    HasSum All (fun k : Int => DG t 0 (k - a) ^ (b + 1) / DG t 0 k ^ b)
      (exp (((b : ℝ) + 1) * b * ((a : ℝ) * a) / (2 * t))) := by
  have p := th_pos ht 0
  have h := (th_hasSum ht (0 + ((((b : Int) + 1) * a : Int) : ℝ))).mul_left
    (c := exp (((b : ℝ) + 1) * b * ((a : ℝ) * a) / (2 * t)) * (th t 0)⁻¹)
    (Std.le_of_lt (Noise.mul_pos' (exp_pos _) (Noise.inv_pos' p)))
  rw [th_add_int ht, Semiring.mul_assoc (exp _), Field.inv_mul_cancel (show th t 0 ≠ 0 by grind), Semiring.mul_one] at h
  refine h.congr (fun _ => Iff.rfl) (fun k _ => ?_)
  symm
  apply kn_div_eq (by have := Noise.pow_pos' (DG_pos ht 0 k) b; grind)
  have ca : ((((b : Int) + 1) * a : Int) : ℝ) = ((b : ℝ) + 1) * a := by
    rw [Ring.intCast_mul, Ring.intCast_add, Ring.intCast_one, Ring.intCast_natCast]
  have ex : rho t (((k - a : Int) : ℝ) - 0) ^ (b + 1) = exp (((b : ℝ) + 1) * b * ((a : ℝ) * a) / (2 * t))
      * rho t ((k : ℝ) - (0 + ((b : ℝ) + 1) * a)) * rho t ((k : ℝ) - 0) ^ b := by
    rw [kn_rho_pow, kn_rho_pow, Ring.intCast_sub, Noise.cast_add, Noise.cast_one]
    unfold rho
    rw [← exp_add, ← exp_add]; congr 1
    simp only [Field.div_eq_mul_inv]
    generalize (2 * t)⁻¹ = j
    grind
  unfold DG
  rw [ca, Field.div_eq_mul_inv (rho t (((k - a : Int) : ℝ) - 0)), Field.div_eq_mul_inv (rho t ((k : ℝ) - 0)),
    CommSemiring.mul_pow, CommSemiring.mul_pow, ex, Semiring.pow_succ ((th t 0)⁻¹)]
  generalize (th t 0)⁻¹ ^ b = A
  generalize rho t ((k : ℝ) - 0) ^ b = B
  grind

end Sm
