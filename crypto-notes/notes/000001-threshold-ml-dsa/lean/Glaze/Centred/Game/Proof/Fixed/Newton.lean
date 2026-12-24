import Glaze.Game.Proof.Fixed.NewtonRoot
import Glaze.Centred.Game.Proof.Fixed.SeriesPlan
import Glaze.Centred.Game.Proof.Fixed.Centre
import Glaze.Centred.Game.Proof.Fixed.Sharp
import Glaze.Centred.Game.Proof.Fixed.ScoreProgram
-- A copy of `Glaze.Game.Proof.Fixed.Newton` for lists of rows, files and three widths.
/-! # The Newton steps of the reference code are sharp -/
noncomputable section
namespace Glaze.Game.Fixed
open Finset Real Matrix Common.Negacyclic Glaze.Proof Pingo.Scores.Fixed Centre
open Common (Pair)
open JointTest (polyMul conjugate)
open Pingo.Squares (value_conj value_gram)

namespace Newton
/-- The value of an element at 96 bits. -/
def at96 (a : Fin 256 → ℤ) : Fin 256 → ℂ := value fun t => a t / 2 ^ 96
variable {a : Fin 256 → ℤ} {reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ}

theorem at96_eq (a : Fin 256 → ℤ) : at96 a = value (scaled (2 ^ 96)⁻¹ a) := congrArg value (funext fun _ => div_eq_inv_mul ..)

theorem at96_near {g : Elt} {b : ℝ} (h : ∀ t, |a t - 2 ^ 96 * g t| ≤ b) (j : Fin 256) : ‖at96 a j - value g j‖ ≤ b / 2 ^ 88 := by
  rw [at96, ← value_sub]
  refine (value_le (b := b / 2 ^ 96) (fun t => ?_) j).trans_eq (by ring)
  have := abs_le.1 (h t)
  exact abs_le.2 ⟨by rw [Pi.sub_apply]; linarith [this.1], by rw [Pi.sub_apply]; linarith [this.2]⟩

theorem at96_wide (a b : Fin 256 → ℤ) (j : Fin 256) : ‖at96 (Spec.wide a b) j - at96 a j * at96 b j‖ ≤ 2⁻¹ ^ 81 := by
  rw [mul_comm, at96_eq a, at96_eq b, ← value_times]
  refine (at96_near (b := 128) (fun t => ?_) j).trans (by norm_num)
  rw [times_scaled]
  exact (congrArg (|_ - ·|) (by ring)).trans_le (wide_near a b t)

theorem at96_less (n : ℤ) (a : Fin 256 → ℤ) (j : Fin 256) : at96 (Spec.less n a) j = n - at96 a j := by
  simp [at96, value, Spec.less, sub_div, sub_mul, ite_div, apply_ite Complex.ofReal]; ring

theorem at96_neg (a : Fin 256 → ℤ) (j : Fin 256) : at96 (-a) j = -at96 a j := by simp [at96, value, neg_div]

theorem at96_half (a : Fin 256 → ℤ) (j : Fin 256) : ‖at96 (fun t => a t / 2) j - 2⁻¹ * at96 a j‖ ≤ 2⁻¹ ^ 81 := by
  rw [show (2⁻¹ : ℂ) = (2⁻¹ : ℝ) by norm_num, show at96 a j = value _ j from rfl, ← value_smul]
  refine (at96_near (b := 1) (fun t => ?_) j).trans (by norm_num)
  have h1 : ((a t / 2 : ℤ) : ℝ) * 2 ≤ a t := by exact_mod_cast Int.ediv_mul_le (a t) two_ne_zero
  have h2 : (a t : ℝ) < ((a t / 2 : ℤ) + 1) * 2 := by exact_mod_cast Int.lt_ediv_add_one_mul_self (a t) two_pos
  rw [Pi.smul_apply, smul_eq_mul, abs_le]
  constructor <;> linarith

theorem starts (h : Starts reciprocal root) (ha : ∀ j, 2⁻¹ ^ 11 ≤ (at96 a j).re ∧ (at96 a j).re ≤ 2.5 ∧ |(at96 a j).im| ≤ 2⁻¹ ^ 60)
    (j : Fin 256) : ‖(at96 a j).re * at96 (reciprocal a) j - 1‖ ≤ 2⁻¹ ^ 21 ∧ ‖√(at96 a j).re * at96 (root a) j - 1‖ ≤ 2⁻¹ ^ 21 := h a ha j

theorem inverted_near (h : Starts reciprocal root) {M : Fin 256 → ℝ} {d : ℝ} (hd : d ≤ 2⁻¹ ^ 62)
    (hM : ∀ j, 2⁻¹ ^ 10 ≤ M j ∧ M j ≤ 2 ∧ ‖at96 a j - M j‖ ≤ M j * d) (j : Fin 256) :
    ‖M j * at96 (Spec.inverted a (reciprocal a)) j - 1‖ ≤ 1.001 * d + 5.1 * 2⁻¹ ^ 81 := by
  have part (j) : |(at96 a j).re - M j| ≤ M j * 2⁻¹ ^ 62 ∧ |(at96 a j).im| ≤ M j * 2⁻¹ ^ 62 := by
    obtain ⟨m0, -, c⟩ := hM j
    have c := c.trans (mul_le_mul_of_nonneg_left hd (le_trans (by positivity) m0))
    exact ⟨by simpa using (Complex.abs_re_le_norm _).trans c, by simpa using (Complex.abs_im_le_norm _).trans c⟩
  have start := (starts h (a := a) (fun j => by
    obtain ⟨m0, m2, -⟩ := hM j
    obtain ⟨p1, p2⟩ := part j
    exact ⟨by linarith [(abs_le.1 p1).1], by linarith [(abs_le.1 p1).2], by linarith⟩) j).1
  obtain ⟨m0, m2, c⟩ := hM j
  have mp : 0 < M j := lt_of_lt_of_le (by positivity) m0
  obtain ⟨δ, e, b⟩ := relative mp (at96 a j)
  have s : ‖δ‖ ≤ d := le_of_mul_le_mul_left (b.trans_le c) mp
  have step (x) {r} (hx : ‖M j * at96 x j - 1‖ ≤ r) := inv_step mp.le m2 s hx (e ▸ at96_wide a x j)
    (by simpa only [at96_less, Int.cast_ofNat] using at96_wide x (Spec.less 2 (Spec.wide a x)) j)
  have p := abs_le.1 (part j).1
  have r0 := start_near (m := M j) (by linarith [p.1]) (abs_le.2 ⟨by linarith [p.1, p.2], by linarith [p.1, p.2]⟩) start
  have d0 := (norm_nonneg _).trans s
  exact (step _ ((step _ r0).trans (show _ ≤ 1.001 * 2⁻¹ ^ 40 by linarith))).trans (by linarith)

theorem rooted_near (h : Starts reciprocal root) {S : Fin 256 → ℝ}
    (hS : ∀ j, 0.128 ≤ S j ∧ S j ≤ 1 ∧ ‖at96 a j - (S j ^ 2 : ℝ)‖ ≤ 16414 * 2⁻¹ ^ 81) (j : Fin 256) :
    ‖at96 (Spec.less 1 (-Spec.wide a (Spec.rooted a (root a)))) j - (1 + S j : ℝ)‖ ≤ 64300 * 2⁻¹ ^ 81 := by
  have part (j) : 0.128 ^ 2 ≤ S j ^ 2 ∧ S j ^ 2 ≤ 1 ∧ |(at96 a j).re - S j ^ 2| ≤ 16414 * 2⁻¹ ^ 81 ∧ |(at96 a j).im| ≤ 16414 * 2⁻¹ ^ 81 := by
    obtain ⟨s0, s1, c⟩ := hS j
    exact ⟨pow_le_pow_left₀ (by norm_num) s0 2, pow_le_one₀ (by linarith) s1, (Complex.abs_re_le_norm _).trans c,
      by simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using (Complex.abs_im_le_norm _).trans c⟩
  have start := (starts h (a := a) (fun j => by
    obtain ⟨q0, q1, p1, p2⟩ := part j
    exact ⟨by linarith [(abs_le.1 p1).1], by linarith [(abs_le.1 p1).2], by linarith⟩) j).2
  obtain ⟨s0, s1, c⟩ := hS j
  obtain ⟨q0, q1, p, -⟩ := part j
  have sp : 0 < S j := by linarith
  obtain ⟨δ, e, b⟩ := relative (pow_pos sp 2) (at96 a j)
  have n := norm_nonneg δ
  have s : ‖δ‖ ≤ 2⁻¹ ^ 61 := by linarith [mul_le_mul_of_nonneg_right q0 n]
  have s' : S j * ‖δ‖ ≤ 128300 * 2⁻¹ ^ 81 := by linarith [mul_le_mul_of_nonneg_right s0 (mul_nonneg sp.le n)]
  have prod (x) := at96_wide a x j
  rw [e] at prod
  have step (x) {r} (hr : r ≤ 2⁻¹ ^ 20) (hx : ‖S j * at96 x j - 1‖ ≤ r) := root_step sp.le s1 s hr hx (at96_wide x x j) (prod _)
    (by simpa only [at96_less, Int.cast_ofNat] using at96_wide x (Spec.less 3 (Spec.wide a (Spec.wide x x))) j) (at96_half _ j)
  have p := abs_le.1 p
  have low : 1 / 8 ≤ √(at96 a j).re := le_sqrt_of_sq_le (by linarith [p.1])
  have sq := sq_sqrt (show 0 ≤ (at96 a j).re by linarith [p.1])
  have gap : |S j - √(at96 a j).re| ≤ 2⁻¹ ^ 22 * √(at96 a j).re := by
    obtain ⟨p1, p2⟩ := p
    generalize √(at96 a j).re = y, S j = z, (at96 a j).re = β at *
    exact abs_le.2 ⟨by nlinarith only [s0, low, sq, p2], by nlinarith only [s0, low, sq, p1]⟩
  have r0 := start_near (by linarith) gap start
  have r1 := (norm_le_add_norm_add _ _).trans (add_le_add (step _ le_rfl r0) (norm_mul_le_of_le (show ‖(2⁻¹ : ℂ)‖ ≤ 1 by norm_num) s))
  have r2 := (step _ (by norm_num) (r1.trans (show _ ≤ 2⁻¹ ^ 38 by norm_num))).trans (show _ ≤ 71 * 2⁻¹ ^ 81 by norm_num)
  rw [at96_less, at96_neg, Int.cast_one]
  exact (root_last sp.le s1 s s' r2 (prod _)).trans (by norm_num)

theorem scaled_near {D : ℕ} (D0 : 0 < D) (D1 : D ≤ 2520) {m r : ℝ} {j : Fin 256} (m0 : 0 ≤ m) (h : ‖m * at96 a j - 1‖ ≤ r) :
    ‖m * value (fun t => D * (if D = 1 then a t else Spec.nearest (a t * (2 ^ 96 / D)) 96 : ℤ) / 2 ^ 96) j - 1‖ ≤
      r + (m * 9.85 + 0.08) * 2⁻¹ ^ 81 := by
  split_ifs with c
  · simp only [c, Nat.cast_one, one_mul]; exact h.trans (le_add_of_nonneg_right (by positivity))
  have D' : (0 : ℤ) < D := by exact_mod_cast D0
  have h1 := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (2 ^ 96) D'.ne')
  have h2 := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (2 ^ 96) D')
  have D1 : (D : ℝ) ≤ 2520 := by exact_mod_cast D1
  generalize (2 ^ 96 / D : ℤ) = F at *
  push_cast at h1 h2
  have near := at96_near (a := fun t => Spec.nearest (a t * F) 96) (g := (F / 2 ^ 96 : ℝ) • fun t => (a t / 2 ^ 96 : ℝ))
    (fun t => (congrArg (|_ - ·|) (by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring)).trans_le (nearest_near (a t * F) 95)) j
  have e : value (fun t => D * (Spec.nearest (a t * F) 96 : ℤ) / 2 ^ 96) j = (D : ℝ) * at96 (fun t => Spec.nearest (a t * F) 96) j := by
    rw [at96, ← value_smul]; exact congrArg (value · j) (funext fun t => mul_div_assoc ..)
  rw [value_smul, show value _ j = at96 a j from rfl] at near
  rw [e]
  generalize at96 (fun t => Spec.nearest (a t * F) 96) j = y, at96 a j = x at *
  rw [show m * ((D : ℝ) * y) - 1 = (m * D : ℝ) * (y - (F / 2 ^ 96 : ℝ) * x) + (F * D / 2 ^ 96 : ℝ) * (m * x - 1) -
    (1 - F * D / 2 ^ 96 : ℝ) by push_cast; ring]
  refine (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le ((Complex.norm_of_nonneg (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left D1 m0)) near) (norm_mul_le_of_le (r₁ := 1) ((Complex.norm_of_nonneg (by linarith)).trans_le (by linarith)) h))
    (Complex.norm_of_nonneg (by linarith)).le).trans (by linarith)

variable {ρ : Row} {x : Pair} {κ : Fin 128 → ℤ}
theorem kappa_near (h : ρ ∈ rows) (short : Short κ) (j : Fin 256) : ‖at96 (fun t => Spec.nearest (selfAdjoint κ t * 2 ^ 40 *
    (58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6))) 70) j - value (ρ.checked x κ).kappa j‖ ≤ 2⁻¹ ^ 88 := by
  refine (at96_near (b := 1) (fun t => ?_) j).trans (by norm_num)
  have b (t) : |κ t| ≤ 29524 := (short t).trans (by split_ifs <;> norm_num)
  have c : |(selfAdjoint κ t : ℝ)| ≤ 29524 := by
    rw [selfAdjoint]; split_ifs
    · exact_mod_cast b _
    · norm_num
    · rw [Int.cast_neg, abs_neg]; exact_mod_cast b _
  have m := abs_le.1 (Score.mul_le' c (Score.sizes h).2.2.2)
  have n := abs_le.1 (nearest_near (selfAdjoint κ t * 2 ^ 40 * (58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6))) 69)
  rw [show (ρ.checked x κ).kappa t = selfAdjoint κ t * (1 / ρ.scale) from div_eq_mul_one_div ..]
  generalize (58966440806378323534486035691038621100 * ρ.m₀ / (9 ^ 6 * 6) : ℤ) = I at *
  rw [show 69 + 1 = 70 from rfl, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at n
  exact abs_le.2 ⟨by linarith [m.1, n.1], by linarith [m.2, n.2]⟩

theorem geo (j : Fin 256) (k l : ℕ) (e : 256 = 2 * k * l) : ∑ t : Fin 256, ((Glaze.root j ^ (t : ℕ)) ^ (2 * k)).re = 0 := by
  have a := root_pow j
  generalize Glaze.root j = ζ at a ⊢
  have b : ζ ^ (2 * k) ≠ 1 := fun c => by
    rw [e, pow_mul, c, one_pow] at a
    norm_num at a
  rw [← Complex.re_sum, sum_congr rfl fun t _ => pow_right_comm .., Fin.sum_univ_eq_sum_range fun t => (ζ ^ (2 * k)) ^ t, geom_sum_eq b,
    pow_right_comm, a, pow_mul, neg_one_sq, one_pow, sub_self, zero_div, Complex.zero_re]
theorem re_le (z : ℂ) (h : ‖z‖ = 1) : |z.re| ≤ 2 / 3 + 7 / 18 * (z ^ (2 * 1)).re - 1 / 18 * (z ^ (2 * 2)).re := by
  have e : z.im ^ 2 = 1 - |z.re| ^ 2 := by rw [sq_abs, ← Complex.sq_norm_sub_sq_re, h, one_pow]
  have r2 : (z ^ (2 * 1)).re = |z.re| ^ 2 - z.im ^ 2 := by simp [pow_succ]
  have r4 : (z ^ (2 * 2)).re = (|z.re| ^ 2 - z.im ^ 2) ^ 2 - 4 * |z.re| ^ 2 * z.im ^ 2 := by rw [sq_abs]; simp [pow_succ]; ring
  have s1 := (Complex.abs_re_le_norm z).trans_eq h
  have s0 := abs_nonneg z.re
  rw [r2, r4, e]
  generalize |z.re| = s at *
  linarith [mul_nonneg (sq_nonneg (s - 1 / 2)) (mul_nonneg (sub_nonneg.2 s1) (add_nonneg s0 zero_le_two))]
/-- The real parts of the powers of a root have a mean size of at most `2/3`. -/
theorem cos_sum (j : Fin 256) : ∑ t : Fin 256, |(Glaze.root j ^ (t : ℕ)).re| ≤ 512 / 3 := by
  refine (sum_le_sum fun t _ => re_le _ (by rw [norm_pow, norm_root, one_pow])).trans_eq ?_
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, geo j 1 128 rfl, geo j 2 64 rfl, sum_const, card_fin]
  norm_num

/-- Cuts toward zero keep `Γ` self-adjoint, so that its error at a root is real. -/
theorem load_near (h : ρ ∈ rows) (j : Fin 256) : ‖at96 (Spec.weighed ρ x (Spec.flat x) (ρ.D ^ 2)) j - (ρ.checked x κ).load j‖ ≤ 2⁻¹ ^ 87 := by
  obtain ⟨-, -, -, D0, -⟩ := rows_var ρ h
  have cut := weighed_cut (x := x) (κ := κ) h (Spec.flat x) (d := ρ.D ^ 2) (by positivity)
  have odd (m : Fin 256) (hm : m ≠ 0) : Spec.weighed ρ x (Spec.flat x) (ρ.D ^ 2) (-m) = -Spec.weighed ρ x (Spec.flat x) (ρ.D ^ 2) m := by
    have (a : Fin 256 → ℤ) : polyMul (conjugate a) a (-m) = -polyMul (conjugate a) a m := by
      have := congrFun (conj_mul_conj a) m
      rw [conj, if_neg hm, Common.Negacyclic.mul_comm' a] at this
      exact neg_eq_iff_eq_neg.1 this
    simp only [Spec.weighed, this, sum_neg_distrib, neg_mul, Int.neg_tdiv]
  generalize Spec.weighed ρ x (Spec.flat x) (ρ.D ^ 2) = w at *
  have real : (at96 w j).im = 0 := Complex.conj_eq_iff_im.1 ((value_conj _ j).symm.trans (congrArg (value · j) (funext fun m => by
    rw [conj]; split_ifs with c
    · rw [c]
    · rw [odd m c]; push_cast; ring)))
  set K := ρ.checked x κ
  have e : value (∑ p, (K.dev p ^ 2)⁻¹ • mul (K.poly p) (conj (K.poly p))) j = K.load j := by
    simp only [value_sum, value_smul, value_gram, Checked.load, div_eq_inv_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [← Complex.abs_re_eq_norm.2 (by rw [Complex.sub_im, real, Complex.ofReal_im, sub_zero]), ← e, at96, ← value_sub, value, Complex.re_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun t : Fin 256 => 3 / 2 ^ 96 * |(Glaze.root j ^ (t : ℕ)).re|) fun t _ => ?_).trans ?_)
  · rw [Complex.re_ofReal_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have a := abs_le.1 (cut t)
    have b : (∑ p, (K.dev p ^ 2)⁻¹ • mul (K.poly p) (conj (K.poly p))) t = ∑ p, polyMul (conjugate (Spec.poly (Spec.flat x) p))
        (Spec.poly (Spec.flat x) p) t / (K.dev p ^ 2 * (ρ.D ^ 2 : ℤ)) := by
      rw [Finset.sum_apply]
      refine sum_congr rfl fun p _ => ?_
      rw [Pi.smul_apply, Common.Negacyclic.mul_comm' (K.poly p), conj_poly, poly_eq, smul_eq_mul,
        show mul (Centre.scaled _ _) (Centre.scaled _ _) t = _ from times_scaled .., show polyMul _ _ t = mul _ _ t from rfl]
      push_cast; ring
    rw [Pi.sub_apply, b, abs_le]
    constructor <;> linarith [a.1, a.2]
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (cos_sum j) (by positivity)).trans (by norm_num)

theorem reserve_ge (h : ρ ∈ rows) : 0.128 ^ 2 ≤ (ρ.checked x κ).reserve := by
  have v := (by decide +kernel : ∀ ρ ∈ rows, (Spec.variance ρ (Spec.part ρ 6)).1 ≤ 9317 ^ 2 * (Spec.variance ρ (Spec.part ρ 6)).2 ∨
    (Spec.variance ρ (Spec.part ρ 0)).1 ≤ 52000 ^ 2 * (Spec.variance ρ (Spec.part ρ 0)).2) ρ h
  have p := (Prem.inRange (x := x) (κ := κ) h).1
  have e (p : Fin 11) (c : ℕ) (l : (Spec.variance ρ (Spec.part ρ p)).1 ≤ c ^ 2 * (Spec.variance ρ (Spec.part ρ p)).2) : (ρ.checked x κ).dev p ^ 2 ≤ c ^ 2 := by
    rw [dev_eq h, div_le_iff₀ (Nat.cast_pos.2 (variance_pos h _).2)]
    exact_mod_cast l
  exact v.elim (fun v => le_max_of_le_left (le_trans (by norm_num) (div_le_div_of_nonneg_left (by norm_num) (pow_pos (p 6) 2) (e 6 _ v))))
    fun v => le_max_of_le_right (le_trans (by norm_num) (div_le_div_of_nonneg_left (by norm_num) (pow_pos (p 0) 2) (e 0 _ v)))
end Newton
open Newton

theorem newtonSteps : NewtonSteps := by
  intro ρ hρ reciprocal root h x κ pass
  obtain ⟨-, -, -, D0, D1, -⟩ := rows_var ρ hρ
  have range := Prem.inRange (x := x) (κ := κ) hρ
  obtain ⟨_, _, -, -, exact⟩ := roots range pass.2 (len_mem hρ).2
  have hk := kappa_near (x := x) hρ pass.1
  have hl := load_near (x := x) (κ := κ) hρ
  have ω := reserve_ge (x := x) (κ := κ) hρ
  have room := pass.2.2.2.1
  simp only [Spec.shape]
  generalize ρ.checked x κ = K at *
  set k := fun j => (value K.kappa j).re
  have key (j) : 2⁻¹ ^ 10 ≤ k j ∧ k j ≤ 0.27 ∧ K.load j ≤ k j ^ 2 ∧ value K.kappa j = k j := by
    obtain ⟨k', e, a, b, c, -⟩ := exact j
    obtain rfl : k j = k' := (congrArg Complex.re e).trans (Complex.ofReal_re k')
    exact ⟨a, b, c, e⟩
  have kp (j) : 0 < k j := lt_of_lt_of_le (by positivity) (key j).1
  have k1 (j) : k j ≤ 1 := (key j).2.1.trans (by norm_num)
  have h1 (j) := (inverted_near h (d := 2⁻¹ ^ 78) (by norm_num) (fun j => ⟨(key j).1, by linarith [(key j).2.1],
    ((key j).2.2.2 ▸ hk j).trans (by linarith [(key j).1])⟩) j).trans (show _ ≤ 13.2 * 2⁻¹ ^ 81 by norm_num)
  have h2 (j) := (product (mul_pos (kp j) (kp j)).le (mul_le_one₀ (k1 j) (kp j).le (k1 j)) (h1 j) (h1 j)
    (at96_wide _ _ j)).trans (show _ ≤ 28 * 2⁻¹ ^ 81 by norm_num)
  have s0 (j) : 0.128 ^ 2 ≤ 1 - K.load j / k j ^ 2 := by
    have := (div_le_iff₀' (pow_pos (kp j) 2)).2 ((div_le_iff₀ (sub_pos.2 range.2.2.1)).1 (room j))
    linarith
  have s1 (j) : √(1 - K.load j / k j ^ 2) ≤ 1 := sqrt_le_one.2 (sub_le_self _ (div_nonneg (load_nonneg _ j) (sq_nonneg _)))
  have h3 := rooted_near h (S := fun j => √(1 - K.load j / k j ^ 2)) fun j => ⟨le_sqrt_of_sq_le (s0 j), s1 j, by
    rw [sq_sqrt (le_trans (by norm_num) (s0 j))]
    exact (at96_less 1 _ j).symm ▸ Int.cast_one (R := ℂ) ▸
      rest_near (key j).1 (load_nonneg _ j) (key j).2.2.1 (hl j) (h2 j) (at96_wide _ _ j)⟩
  have h4 := inverted_near h (d := 64300 * 2⁻¹ ^ 81) (by norm_num) fun j => ⟨by linarith [sqrt_nonneg (1 - K.load j / k j ^ 2)],
    by linarith [s1 j], (h3 j).trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sqrt_nonneg _)))⟩
  intro j
  have m2 : k j ^ 2 * (1 + √(1 - K.load j / k j ^ 2)) ≤ 2 :=
    (mul_le_mul (pow_le_one₀ (kp j).le (k1 j)) (add_le_add le_rfl (s1 j)) (by positivity) zero_le_one).trans (by norm_num)
  exact ⟨(scaled_near D0 D1 (kp j).le (h1 j)).trans (by linarith only [(key j).2.1]), (scaled_near D0 D1 (by positivity)
    (product (by positivity) m2 (sq (k j) ▸ h2 j) (h4 j) (at96_wide _ _ j))).trans (by linarith only [m2])⟩

theorem startsExist : StartsExist := by
  have near (f : ℝ → ℝ) : ∃ g : (Fin 256 → ℤ) → Fin 256 → ℤ, ∀ a j, 0 < f (at96 a j).re → f (at96 a j).re ≤ 2.5 →
      ‖f (at96 a j).re * at96 (g a) j - 1‖ ≤ 2⁻¹ ^ 21 := by
    choose ι _ key using fun a => exists_self (F := fun j => (f (at96 a j).re)⁻¹) fun j => by rw [at96, value_rev, Complex.conj_re]
    refine ⟨fun a t => round (2 ^ 96 * ι a t), fun a j f0 f1 => ?_⟩
    rw [show (1 : ℂ) = f (at96 a j).re * value (ι a) j by rw [key, ← Complex.ofReal_mul, mul_inv_cancel₀ f0.ne', Complex.ofReal_one],
      ← mul_sub]
    exact (norm_mul_le_of_le ((Complex.norm_of_nonneg f0.le).trans_le f1)
      (at96_near (fun t => (abs_sub_comm ..).trans_le (abs_sub_round _)) j)).trans (by norm_num)
  obtain ⟨g, hg⟩ := near id
  obtain ⟨g', hg'⟩ := near sqrt
  refine ⟨g, g', fun a h j => ?_⟩
  have p : 0 < (at96 a j).re := lt_of_lt_of_le (by positivity) (h j).1
  exact ⟨hg a j p (h j).2.1, hg' a j (sqrt_pos.2 p) (sqrt_le_iff.2 ⟨by norm_num, (h j).2.1.trans (by norm_num)⟩)⟩

end Glaze.Game.Fixed
