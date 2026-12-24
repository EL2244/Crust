import QuantumEngine.SelectionBound
import QuantumRewinding.OracleCells
/-! Keys for abstract blocks: bounds for Amp, the outputs of Seek and Seek', and the collision bounds with one key and with no key. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section scalar
open Real
theorem odd_sq (m : ℕ) : ∑ j ∈ range m, (2 * (j : ℝ) + 1) ^ 2 = (m : ℝ) * ((4 * m ^ 2 - 1) / 3) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
theorem g1_sin (m : ℕ) (θ : ℝ) : g1 m (sin θ ^ 2) * sin θ ^ 2 = (∑ j ∈ range m, sin ((2 * j + 1) * θ) ^ 2) / m := by
  rw [g1, div_mul_eq_mul_div, sum_mul]
  exact congrArg (· / _) (sum_congr rfl fun j _ => by rw [← mul_pow, (rotc_trig1 θ j).2])
theorem g1_up {m : ℕ} (hm : 0 < m) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : g1 m σ * σ ≤ (4 * m ^ 2 - 1) / 3 * σ := by
  obtain ⟨θ, -, -, rfl⟩ := exists_angle h0 h1
  rw [g1_sin, div_le_iff₀' (by positivity), ← mul_assoc, ← odd_sq, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have a := pow_le_pow_left₀ (abs_nonneg _) (sin_mul_le θ (2 * j + 1)) 2
  rw [mul_pow, sq_abs, sq_abs] at a
  exact_mod_cast a
theorem small_angle {m : ℕ} (hm : 0 < m) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ π / 2) (h : 2 * sin θ ^ 2 * m ^ 2 ≤ 1) :
    ∀ j ∈ range m, (2 * (j : ℝ) + 1) * θ ≤ π / 2 := fun j hj => by
  have p := pi_pos
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have jm : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hj
  have a := pow_le_pow_left₀ (abs_nonneg _) (sin_mul_le (π / 4 / m) m) 2
  rw [mul_div_cancel₀ _ (by positivity), sin_pi_div_four, mul_pow, sq_abs, sq_abs, div_pow, sq_sqrt two_pos.le] at a
  have b : θ ≤ π / 4 / m := angle_le t0 t1 (by positivity) ((div_le_self (by positivity) m1).trans (by linarith))
    (le_of_mul_le_mul_left (a := (m : ℝ) ^ 2) (by linarith) (by positivity))
  rw [le_div_iff₀ (by positivity)] at b
  nlinarith
/-- The small-angle bound for Amp. -/
theorem g1_small {m : ℕ} (hm : 0 < m) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (h : 2 * σ * m ^ 2 ≤ 1) :
    0.4 * m ^ 2 * σ ≤ g1 m σ * σ := by
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0 h1
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p := pi_pos
  rw [g1_sin, le_div_iff₀' (by positivity)]
  refine le_trans ?_ (sum_le_sum (f := fun j : ℕ => (2 * (j : ℝ) + 1) ^ 2 * (0.4 * sin θ ^ 2)) fun j hj => ?_)
  · rw [← sum_mul, odd_sq]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ m by linarith) h0) (show 0 ≤ (m : ℝ) ^ 2 - 1 by nlinarith)]
  · refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (mul_le_sin (by positivity) (small_angle hm t0 t1 h j hj)) 2)
    rw [mul_left_comm (2 / π), mul_pow, mul_pow]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ sin_sq_le_sq h0 (by positivity)) (sq_nonneg _)
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith [pi_lt_d2]
theorem sin_sq_low {y : ℝ} (y0 : 0 ≤ y) (y1 : y ^ 2 ≤ 1) : y ^ 2 * (1 - y ^ 2 / 6) ^ 2 ≤ sin y ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg y0 (by linarith)) (le_of_eq_of_le (by ring) (sin_ge_sub_cube y0)) 2
theorem amp_try_scalar {m : ℕ} (hm : 0 < m) {σ c a : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (c0 : 0 < c) (e : a * c = (4 * m ^ 2 - 1) / 3)
    (a1 : a ≤ 1 / 4) : a * (1 - 1.1 * a) * min 1 (c * σ) ≤ g1 m σ * σ ∧ g1 m σ * σ ≤ a * (c * σ) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have p := pi_pos
  have ac : 1 ≤ a * c := by rw [e]; nlinarith
  have a0 : 0 < a := by by_contra k; push Not at k; nlinarith
  have c4 : 4 ≤ c := by nlinarith
  refine ⟨?_, by rw [← mul_assoc, e]; exact g1_up hm h0 h1⟩
  have low : ∀ θ, 0 ≤ θ → θ ≤ π / 2 → c * sin θ ^ 2 ≤ 1 →
      a * (1 - 1.1 * a) * (c * sin θ ^ 2) ≤ (∑ j ∈ range m, sin ((2 * j + 1) * θ) ^ 2) / m := fun θ t0 t1 h => by
    have t6 : θ ≤ π / 6 := angle_le t0 t1 (by positivity) (by linarith) (by rw [sin_pi_div_six]; nlinarith [sq_nonneg (sin θ)])
    have t7 : θ ^ 2 ≤ 0.2757 := by nlinarith [pi_lt_d2]
    have s1 : θ ^ 2 ≤ 1.1 * sin θ ^ 2 := by
      have := sin_sq_low t0 (by linarith)
      have k : 0.91 ≤ (1 - θ ^ 2 / 6) ^ 2 := by nlinarith [sq_nonneg θ]
      nlinarith [mul_le_mul_of_nonneg_left k (sq_nonneg θ)]
    rw [le_div_iff₀' (by positivity)]
    refine le_of_eq_of_le (b := ∑ j ∈ range m, (2 * (j : ℝ) + 1) ^ 2 * (sin θ ^ 2 * (1 - 1.1 * a)))
      (by rw [← sum_mul, odd_sq, ← e]; ring) (sum_le_sum fun j hj => ?_)
    have jm : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hj
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have y1 : ((2 * (j : ℝ) + 1) * θ) ^ 2 ≤ 3.3 * a := by
      rw [mul_pow]
      refine (mul_le_mul (show _ ≤ 3 * (a * c) by rw [e]; nlinarith) s1 (sq_nonneg _) (by positivity)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_left h a0.le]
    refine le_trans ?_ (sin_sq_low (by positivity) (by linarith))
    rw [← mul_assoc, mul_pow]
    refine mul_le_mul (mul_le_mul_of_nonneg_left sin_sq_le_sq (sq_nonneg _)) ?_ (by linarith) (by positivity)
    rw [← mul_pow]; nlinarith [sq_nonneg (((2 * (j : ℝ) + 1) * θ) ^ 2)]
  rcases le_total 1 (2 * σ * m ^ 2) with k | k
  · refine le_trans ?_ (g1_low h1 k)
    exact (mul_le_of_le_one_right (by nlinarith) (min_le_left _ _)).trans (by nlinarith)
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0 h1
  rw [g1_sin]
  rcases le_total (c * sin θ ^ 2) 1 with l | l
  · rw [min_eq_right l]; exact low θ t0 t1 l
  · obtain ⟨θ0, u0, u1, e0⟩ := exists_angle (σ := c⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have := low θ0 u0 u1 (by rw [← e0, mul_inv_cancel₀ c0.ne'])
    rw [← e0, mul_inv_cancel₀ c0.ne'] at this
    have le : θ0 ≤ θ := angle_le u0 u1 t0 t1 (by rw [← e0, inv_le_iff_one_le_mul₀' c0]; exact l)
    rw [min_eq_left l]
    refine this.trans (div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (by positivity))
    have b := small_angle hm t0 t1 k j hj
    have b2 : (2 * (j : ℝ) + 1) * θ0 ≤ (2 * j + 1) * θ := by gcongr
    have b0 : 0 ≤ (2 * (j : ℝ) + 1) * θ0 := by positivity
    exact pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi b0 (by linarith))
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith) b b2) 2
end scalar

open Classical
theorem proj_piso {P : E →ₗ[ℂ] E} (h : Proj P) : PIso P := piso_of (Θ := P) (by rw [sym_adj h.sym]; exact h.idem) h.idem
theorem unit_of {x : E} (h : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
section search
variable {Ky : Type} [Fintype Ky]
/-- The amplitude of the extra qubit for j turns. -/
def tq (Ky : Type) [Fintype Ky] (j : ℕ) : ℝ := √(Fintype.card Ky) * Real.sin (Real.pi / (2 * (2 * j + 1)))
/-- A uniform string and a rotated qubit. -/
def st (j : ℕ) : Reg (Ky × Bool) ℂ :=
  WithLp.toLp 2 fun a => (((√(Fintype.card Ky))⁻¹ * if a.2 then tq Ky j else √(1 - tq Ky j ^ 2) : ℝ) : ℂ)
/-- Seek: j turns towards (key, 1).  It outputs a.1 if a.2 = 1 and a.1 is a key, else ⊥. -/
def dec (key : Ky → Prop) (j : ℕ) : Reg (Ky × Bool) ℂ :=
  (Rot (ket (st j)) (pj (fun a : Ky × Bool => a.2 = true ∧ key a.1) ∘ₗ (pj fun a : Ky × Bool => a.2 = true ∧ key a.1)†) ^ j) (st j)
def uni : Reg Ky ℂ := WithLp.toLp 2 fun _ => (((√(Fintype.card Ky))⁻¹ : ℝ) : ℂ)
/-- Seek': one try of Amp towards the strings in p, then a measurement. -/
def sec (p : Ky → Prop) (m : ℕ) : Prog ℂ ℂ Ky := (ampP uni (pj p) m 1).bind fun _ => Prog.meas (fun k => k) QuantumRewinding.cmp
theorem tq_ex : tq Ky ⌈Real.pi / 4 * √(Fintype.card Ky)⌉₊ ^ 2 ≤ 1 := by
  have c := Nat.le_ceil (Real.pi / 4 * √(Fintype.card Ky))
  have p := Real.pi_pos
  rw [tq, mul_pow]
  refine (mul_le_mul_of_nonneg_left Real.sin_sq_le_sq (sq_nonneg _)).trans ?_
  rw [← mul_pow]
  refine pow_le_one₀ (by positivity) ?_
  rw [← mul_div_assoc, div_le_one (by positivity)]; linarith
variable [Nonempty Ky] {j : ℕ} (hj : tq Ky j ^ 2 ≤ 1)
theorem uni_unit : ‖(uni : Reg Ky ℂ)‖ = 1 := unit_of (by
  have : (Fintype.card Ky : ℝ) ≠ 0 := by positivity
  rw [reg_norm]; simp [uni, this])
theorem sec_wt (p : Ky → Prop) {m : ℕ} (hm : 0 < m) (c : ℂ) :
    (sec p m).wt c = ‖c‖ ^ 2 * (g1 m (‖pj p uni‖ ^ 2) * ‖pj p uni‖ ^ 2) := by
  have := ampP_ex uni_unit (proj_piso (pj_proj p)) hm (fun x => ‖x‖ ^ 2) (fun a x => by rw [norm_smul, mul_pow]) 1 c
  rw [sym_adj (pj_proj p).sym, gain, gain, mul_zero, add_zero] at this
  rw [← this]
  simp only [sec, Prog.wt, Prog.ex_bind, Prog.ex_meas, reg_norm]; rfl
theorem pj_uni (p : Ky → Prop) : ‖pj p uni‖ ^ 2 ≤ 1 := ((pj_proj p).le _).trans_eq (by rw [uni_unit, one_pow])
theorem sec_le (p : Ky → Prop) {m : ℕ} (hm : 0 < m) (c : ℂ) : (sec p m).wt c ≤ ‖c‖ ^ 2 := by
  rw [sec_wt p hm]; exact mul_le_of_le_one_right (sq_nonneg _) (g1_one hm (sq_nonneg _) (pj_uni p))
/-- The chance that Seek' succeeds. -/
theorem sec_pr {p : Ky → Prop} (ex : ∃ k, p k) {m : ℕ} (hm : (Fintype.card Ky : ℝ) ≤ 2 * m ^ 2) (c : ℂ) :
    ‖c‖ ^ 2 / 4 ≤ (sec p m).pr p c := by
  have N0 : (0 : ℝ) < Fintype.card Ky := by positivity
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hm)
  have e : (sec p m).pr p c = (sec p m).wt c := sum_congr rfl fun h _ => by
    by_cases k : p ((sec p m).out h)
    · exact if_pos k
    · obtain ⟨a, e⟩ := ampP_out uni_unit (proj_piso (pj_proj p)) m 1 h.1 c
      have : (sec p m).K h c = 0 := by
        show (ampP uni (pj p) m 1).K h.1 c h.2 = 0
        have z : ∀ y : Ky, ¬ p y → (a • pj p uni) y = 0 := fun y hy => by rw [PiLp.smul_apply, pj_ap, if_neg hy, smul_zero]
        rw [e, sym_adj (pj_proj p).sym]
        exact z _ k
      rw [this]; simp
  obtain ⟨k, hk⟩ := ex
  have s : (Fintype.card Ky : ℝ)⁻¹ ≤ ‖pj p uni‖ ^ 2 := by
    rw [reg_norm]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ k))
    rw [pj_ap, if_pos hk]; simp [uni]
  rw [e, sec_wt p m0, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left (g1_low (pj_uni p) ?_) (sq_nonneg _)
  have := mul_le_mul hm s (by positivity) (by positivity)
  rw [mul_inv_cancel₀ N0.ne'] at this; linarith
include hj
theorem st_unit : ‖(st j : Reg (Ky × Bool) ℂ)‖ = 1 := unit_of (by
  have : (Fintype.card Ky : ℝ) ≠ 0 := by positivity
  rw [reg_norm]
  simp only [st, Fintype.sum_prod_type, Fintype.sum_bool, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, if_true,
    Bool.false_eq_true, if_false, Real.sq_sqrt (sub_nonneg.2 hj), ← mul_add, add_sub_cancel, inv_sqrt_sq]
  simp [this])
theorem dec_unit (key : Ky → Prop) : ‖dec key j‖ ^ 2 = 1 := by
  rw [dec, ((rot_uni (ket_piso (st_unit hj)) (proj_piso (pj_proj _)).tgt).pow j).norm, st_unit hj, one_pow]
/-- Seek: with exactly one key the output is that key. -/
theorem dec_exact {key : Ky → Prop} {k : Ky} (h : ∀ k', key k' ↔ k' = k) (a : Ky × Bool) (ne : dec key j a ≠ 0) :
    a = (k, true) := by
  have N0 : (Fintype.card Ky : ℝ) ≠ 0 := by positivity
  have P := pj_proj fun a : Ky × Bool => a.2 = true ∧ key a.1
  have t := try_good (st_unit hj) (proj_piso P) j 1
  rw [ket_ap, one_smul, ← dec, sym_adj P.sym] at t
  have s : ‖pj (fun a : Ky × Bool => a.2 = true ∧ key a.1) (st j)‖ ^ 2 = Real.sin (Real.pi / (2 * (2 * j + 1))) ^ 2 := by
    rw [reg_norm, sum_eq_single (k, true) (fun b _ n => by
      rw [pj_ap, if_neg fun c => n (Prod.ext ((h _).1 c.2) c.1)]; simp) (by simp), pj_ap, if_pos ⟨rfl, (h k).2 rfl⟩]
    simp only [st, tq, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.2 (show (0 : ℝ) < Fintype.card Ky by positivity))]
  have y := P.pyth (dec key j)
  rw [dec_unit hj, t, mul_one, nsmul, s, ← mul_pow, (rotc_trig1 _ j).2,
    show (2 * (j : ℝ) + 1) * (Real.pi / (2 * (2 * j + 1))) = Real.pi / 2 by field_simp, Real.sin_pi_div_two, one_pow,
    add_eq_left, pow_eq_zero_iff two_ne_zero, norm_eq_zero, LinearMap.sub_apply, sub_eq_zero] at y
  by_contra c
  refine ne ((congrArg (· a) y).trans ?_)
  show pj _ (dec key j) a = 0
  rw [pj_ap, if_neg fun d => c (Prod.ext ((h _).1 d.2) d.1)]
end search

/-- Measure everything and forget it. -/
def drop : Prog E ℂ Unit := Prog.meas (fun _ : Ix E => ()) fun i => (ket (stdOrthonormalBasis ℂ E i))†
theorem drop_wt (x : E) : (drop (E := E)).wt x = ‖x‖ ^ 2 := by
  simp only [drop, Prog.wt, Prog.ex_meas, bra_ap, (stdOrthonormalBasis ℂ E).sum_sq_norm_inner_right]

/-- Sound labels, keys and valid keys; dir: Find has a collision at once; ky: the key of the decoded witness. -/
structure Keys (U T Ky : Type) where
  sound : U → Prop
  key : U → Ky → Prop
  valid : U → Ky → Prop
  vk : ∀ u k, valid u k → key u k
  dir : U × T → Prop
  ky : U × T → Ky
namespace Eng
variable {U Ω Pl Vv Str Dg O Ky : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  [Fintype O] [Fintype Ky] (M : Eng E F U Ω Pl Vv Str Dg O) (K : Keys U (Bx Pl Vv × O) Ky) (n : ℝ) (j m m' : ℕ)
/-- n^(-1/2) Σ |u⟩ ψ_u ⊗ Seek_u. -/
def ΨK : Reg (U × Ky × Bool) E := WithLp.toLp 2 fun x => dec (K.key x.1) j x.2 • M.Ψ n x.1
/-- u is sound and the output of Seek is no valid key. -/
def YK (x : U × Ky × Bool) : Prop := K.sound x.1 ∧ ¬ (x.2.2 = true ∧ K.valid x.1 x.2.1)
/-- One try of Amp, then the measurement of the label and of the register of Seek. -/
def priorK : Prog ℂ E U :=
  (ampP (pr (M.ΨK K n j) ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)) (pin ∘ₗ Th (YK K)) m 1).bind fun _ => Prog.meas (fun x => x.1) QuantumRewinding.cmp
/-- Find, and Seek' for another key if it has no collision yet. -/
def findK : Prog ℂ ℂ ((U × Bx Pl Vv × O) × Ky) := (M.find (M.priorK K n j m)).bind fun o => drop.bind fun _ =>
  if K.dir o then Prog.one (o, K.ky o) 1 else
    (sec (fun k => K.key o.1 k ∧ k ≠ K.ky o) m').bind fun k => Prog.one (o, k) 1
/-- A collision: at once, or two keys of one label. -/
def win (y : (U × Bx Pl Vv × O) × Ky) : Prop := K.dir y.1 ∨ (K.key y.1.1 y.2 ∧ y.2 ≠ K.ky y.1) ∧ K.key y.1.1 (K.ky y.1)
def σK : ℝ := ‖Th (YK K) (M.ΨK K n j)‖ ^ 2
-- 6 / 14.21 < 1/2 is the constant from the proof of Fill (logged-pcd-quantum-lemmas, part 1).
def hashK (lb J : ℕ) : ℝ := 6 / 14.21 * ∑ i ∈ range J, ∑ l ∈ range lb, (M.game (M.priorK K n j m) i l).diff 1
  + 4 * (M.findK K n j m m').pr (win K) 1
variable {M n j m m'} [Nonempty Ky] (hj : tq Ky j ^ 2 ≤ 1) (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) (hm : 0 < m)
theorem Th_proj {ι : Type} [Fintype ι] (p : ι → Prop) : Proj (Th (E := E) p) := blk_proj fun _ => Proj.one.ite _
theorem κ_piso : PIso ((pin : Reg (U × Ky × Bool) E →ₗ[ℂ] Pr (Reg (U × Ky × Bool) E) ℂ) ∘ₗ Th (YK K)) :=
  piso_of (Θ := Th (YK K)) (gram_eq (Th_proj _) fun x => by
    show ‖pr (Th (YK K) x) (0 : ℂ)‖ ^ 2 = _
    simp [pr_norm]) (by rw [comp_assoc]; exact congrArg _ (Th_proj _).idem)
theorem κ_adj (x : Reg (U × Ky × Bool) E) (c : ℂ) : (pin ∘ₗ Th (YK K))† (pr x c) = Th (YK K) x := by
  rw [adjoint_comp, comp_apply, pin_adj, sym_adj (Th_proj _).sym]
include hj
theorem sumK (f : U → E → ℝ) (hf : ∀ u (a : ℂ) x, f u (a • x) = ‖a‖ ^ 2 * f u x) :
    ∑ x, f x.1 (M.ΨK K n j x) = ∑ u, f u (M.Ψ n u) := by
  rw [Fintype.sum_prod_type]
  simp only [ΨK, hf, ← sum_mul, ← reg_norm, dec_unit hj, one_mul]
include hn
theorem b_le : M.b (fun u => K.sound u ∧ ∀ k, ¬ K.valid u k) ≤ n * M.σK K n j := by
  rw [← div_le_iff₀' hn, ← (Th_facts (M := M) _ one_pos hn.le).2.2.1, reg_norm, σK, reg_norm]
  simp only [Th, blk_ap]
  rw [← sumK K hj (fun u x => ‖(@ite _ (K.sound u ∧ ∀ k, ¬ K.valid u k) (propDecidable _) (1 : E →ₗ[ℂ] E) 0) x‖ ^ 2)
    fun u a x => by rw [map_smul, norm_smul, mul_pow]]
  refine sum_le_sum fun x _ => ?_
  split_ifs with a b b
  exacts [le_rfl, absurd ⟨a.1, fun c => a.2 _ c.2⟩ b, by simp, le_rfl]
include w
theorem sK_unit : ‖pr (M.ΨK K n j) ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)‖ = 1 := unit_of (by
  rw [pr_norm, reg_norm, sumK K hj (fun _ x => ‖x‖ ^ 2) fun _ a x => by rw [norm_smul, mul_pow], ← reg_norm, unit hn w])
theorem σK_le : M.σK K n j ≤ 1 := by rw [σK, ← κ_adj]; exact good_le (sK_unit K hj hn w) (κ_piso K)
theorem priorK_K (k) (c : ℂ) : ∃ (a : ℂ) (y : Ky × Bool), (M.priorK K n j m).K k c = a • M.ψ ((M.priorK K n j m).out k) ∧
    (a ≠ 0 → YK K ((M.priorK K n j m).out k, y) ∧ dec (K.key ((M.priorK K n j m).out k)) j y ≠ 0) := by
  obtain ⟨k, u, y⟩ := k
  obtain ⟨a, e⟩ := ampP_out (sK_unit K hj hn w) (κ_piso K) m 1 k c
  rw [κ_adj] at e
  refine ⟨if YK K (u, y) then a * (dec (K.key u) j y * ((√n)⁻¹ : ℝ)) else 0, y, (congrArg (· (u, y)) e).trans ?_, fun ne => ?_⟩
  · show a • Th (YK K) (M.ΨK K n j) (u, y) = _ • M.ψ u
    rw [Th, blk_ap]; split_ifs <;> simp [ΨK, Ψ, smul_smul]
  · split_ifs at ne with d
    exacts [⟨d, fun z => ne (by rw [show dec (K.key u) j y = 0 from z]; simp)⟩, absurd rfl ne]
include hm
theorem priorK_ex (f : U → E → ℝ) (hf : ∀ u (a : ℂ) x, f u (a • x) = ‖a‖ ^ 2 * f u x) (c : ℂ) :
    (M.priorK K n j m).ex f c = ‖c‖ ^ 2 * (g1 m (M.σK K n j) * ∑ x, f x.1 (Th (YK K) (M.ΨK K n j) x)) := by
  have := ampP_ex (sK_unit K hj hn w) (κ_piso K) hm (fun y => ∑ x, f x.1 (y x))
    (fun a y => by simp only [PiLp.smul_apply, hf, mul_sum]) 1 c
  rw [κ_adj, gain, gain, mul_zero, add_zero] at this
  rw [σK, ← this]
  simp only [priorK, Prog.ex_bind, Prog.ex_meas]; rfl
theorem priorK_wt (c : ℂ) : (M.priorK K n j m).wt c = ‖c‖ ^ 2 * (g1 m (M.σK K n j) * M.σK K n j) := by
  rw [Prog.wt, priorK_ex K hj hn w hm (fun _ x => ‖x‖ ^ 2) fun _ a x => by rw [norm_smul, mul_pow], ← reg_norm]; rfl
theorem priorK_le (c : ℂ) : (M.priorK K n j m).wt c ≤ ‖c‖ ^ 2 := by
  rw [priorK_wt K hj hn w hm]
  exact mul_le_of_le_one_right (sq_nonneg _) (g1_one hm (sq_nonneg _) (σK_le K hj hn w))
variable {h : ℕ → Str → Dg} {lb J : ℕ} {ν ζ : ℝ} (o : M.Ok h lb J ν ζ)
include o
theorem findK_wt (hm' : 0 < m') (c : ℂ) : (M.findK K n j m m').wt c ≤ ‖c‖ ^ 2 := by
  refine le_trans ?_ ((find_wt o c).trans (priorK_le K hj hn w hm c))
  rw [findK, Prog.wt, Prog.ex_bind]
  refine Prog.ex_mono _ _ fun k => le_trans ?_ (drop_wt _).le
  rw [Prog.ex_bind]
  refine Prog.ex_mono _ _ fun i => ?_
  split_ifs
  · simp
  · simpa only [Prog.ex_bind, Prog.ex_one, Module.End.one_apply, Prog.wt] using sec_le _ hm' _
/-- One key: (1 − ζ) s ≤ (s/σ) Γ/n + hash, s = g1 σ. -/
theorem runK (hm' : (Fintype.card Ky : ℝ) ≤ 2 * m' ^ 2) (hc : ∀ u, M.ψ u ≠ 0 → K.sound u → M.Cover 0 u)
    (co : ∀ u tb b, M.ψ u ≠ 0 → K.sound u → M.Co u tb b → K.dir (u, tb, b) ∨ K.valid u (K.ky (u, tb, b))) :
    (1 - ζ) * (g1 m (M.σK K n j) * M.σK K n j)
      ≤ (if M.σK K n j = 0 then 0 else g1 m (M.σK K n j) * (M.en (fun _ => True) / n)) + M.hashK K n j m m' lb J := by
  have r := run o (p₀ := M.priorK K n j m) le_rfl (cov := fun u => M.ψ u ≠ 0 ∧ K.sound u) (fun u c => hc u c.1 c.2) 1
    fun k => by
      obtain ⟨a, -, e, -⟩ := priorK_K K hj hn w k 1
      rw [e]; exact (M.𝒦 _).smul_mem _ (o.mem _)
  have e : (M.priorK K n j m).pr (fun u => M.ψ u ≠ 0 ∧ K.sound u) 1 = (M.priorK K n j m).wt 1 := sum_congr rfl fun k _ => by
    obtain ⟨a, y, e, d⟩ := priorK_K K hj hn w k 1
    by_cases z : (M.priorK K n j m).K k 1 = 0
    · rw [z]; simp
    · rw [e, smul_eq_zero, not_or] at z
      exact if_pos ⟨z.2, (d z.1).1.1⟩
  have hv : ∀ u (a : ℂ) x, ev (M.s u).H (a • x) = ‖a‖ ^ 2 * ev (M.s u).H x := fun u a x => by
    rw [ev, ev, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
  have en : (M.priorK K n j m).ex (fun u x => ev (M.s u).H x) 1
      ≤ if M.σK K n j = 0 then 0 else g1 m (M.σK K n j) * (M.en (fun _ => True) / n) := by
    rw [priorK_ex K hj hn w hm _ hv, norm_one, one_pow, one_mul]
    split_ifs with z
    · rw [show Th (YK K) (M.ΨK K n j) = 0 by simpa [σK] using z]; simp
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => ?_).trans ((sumK (M := M) (n := n) K hj _ hv).trans_le (le_of_eq ?_)))
      (g1_nonneg _ _)
    · rw [Th, blk_ap]; split_ifs
      exacts [le_rfl, by simpa using (o.fill _).pos.nonneg _]
    · simp only [Eng.en, if_true, sum_div]
      exact sum_congr rfl fun u _ => (ev_vsmul _ _ _).trans (by rw [inv_pow, Real.sq_sqrt hn.le, div_eq_inv_mul])
  have f : (M.find (M.priorK K n j m)).pr (fun o => M.Co o.1 o.2.1 o.2.2) 1 ≤ 4 * (M.findK K n j m m').pr (win K) 1 := by
    rw [findK, Prog.pr, Prog.pr, Prog.ex_bind, ← Prog.ex_cmul]
    refine Prog.ex_mono _ _ fun k => ?_
    obtain ⟨a, y, e, d⟩ := priorK_K K hj hn w k.1 1
    have nn : ∀ (p : Prog E ℂ ((U × Bx Pl Vv × O) × Ky)) x, 0 ≤ 4 * p.ex (fun a y => if win K a then ‖y‖ ^ 2 else 0) x :=
      fun p x => mul_nonneg (by norm_num) (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
    by_cases z : (M.priorK K n j m).K k.1 1 = 0
    · refine le_trans (le_of_eq ?_) (nn _ _)
      rw [show (M.find (M.priorK K n j m)).K k 1 = 0 by
        show (((M.s _).fill.bind fun tb => Prog.meas (fun o => (_, tb, o)) M.Fd).K k.2) ((M.priorK K n j m).K k.1 1) = 0
        rw [z, map_zero]]
      simp
    rw [e, smul_eq_zero, not_or] at z
    have d := d z.1
    have z := z.2
    rw [show (M.priorK K n j m).out k.1 = ((M.find (M.priorK K n j m)).out k).1 from rfl] at d z
    generalize (M.find (M.priorK K n j m)).K k 1 = x
    generalize (M.find (M.priorK K n j m)).out k = t at d z
    by_cases c : M.Co t.1 t.2.1 t.2.2
    swap; · exact le_trans (if_neg c).le (nn _ _)
    refine (if_pos c).trans_le ?_
    rw [← drop_wt, Prog.ex_bind, ← Prog.ex_cmul]
    refine Prog.ex_mono _ _ fun i => ?_
    by_cases di : K.dir t
    · simp only [if_pos di, Prog.ex_one, if_pos (show win K (t, K.ky t) from Or.inl di), Module.End.one_apply]
      linarith [sq_nonneg ‖(drop (E := E)).K i x‖]
    have v := (co _ _ _ z d.1.1 c).resolve_left di
    have s := sec_pr (p := fun k => K.key t.1 k ∧ k ≠ K.ky t) (by
      by_contra q; push Not at q
      have := dec_exact hj (k := K.ky t) (fun k' => ⟨q k', fun e => e ▸ K.vk _ _ v⟩) y d.2
      exact d.1.2 (this ▸ ⟨rfl, v⟩)) hm' ((drop (E := E)).K i x)
    rw [div_le_iff₀' (by norm_num)] at s
    simp only [if_neg di, Prog.ex_bind, Prog.ex_one, Module.End.one_apply]
    refine s.trans (mul_le_mul_of_nonneg_left (Prog.ex_mono _ _ fun l => ?_) (by norm_num))
    split_ifs with a1 a2 a2
    exacts [le_rfl, absurd (Or.inr ⟨a1, K.vk _ _ v⟩) a2, sq_nonneg _, le_rfl]
  rw [e, priorK_wt K hj hn w hm, norm_one, one_pow, one_mul, hash] at r
  rw [hashK]; linarith
variable (hm' : (Fintype.card Ky : ℝ) ≤ 2 * m' ^ 2) (hc : ∀ u, M.ψ u ≠ 0 → K.sound u → M.Cover 0 u)
  (co : ∀ u tb b, M.ψ u ≠ 0 → K.sound u → M.Co u tb b → K.dir (u, tb, b) ∨ K.valid u (K.ky (u, tb, b))) (ζ1 : ζ ≤ 1)
include hm' hc co ζ1
/-- The bound with one key, signed. -/
theorem key_bound_signed {a p : ℝ} (e : a * n = (4 * m ^ 2 - 1) / 3) (a1 : a ≤ 1 / 4) (p1 : p ≤ 1)
    (pb : p ≤ M.b fun u => K.sound u ∧ ∀ k, ¬ K.valid u k) :
    a * ((1 - ζ) * (1 - 1.1 * a) * p) ≤ a * M.en (fun _ => True) + M.hashK K n j m m' lb J := by
  have s0 : 0 ≤ M.σK K n j := sq_nonneg _
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < a := by by_contra k; push Not at k; nlinarith
  have A := amp_try_scalar hm s0 (σK_le K hj hn w) hn e a1
  have e0 : 0 ≤ M.en fun _ => True := sum_nonneg fun u _ => by rw [if_pos trivial]; exact (o.fill u).pos.nonneg _
  refine le_trans ?_ ((runK K hj hn w hm o hm' hc co).trans (add_le_add ?_ le_rfl))
  · have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_min p1 (pb.trans (b_le K hj hn)))
      (show 0 ≤ a * (1 - 1.1 * a) by nlinarith)).trans A.1) (sub_nonneg.2 ζ1)
    linarith
  · split_ifs with z
    · positivity
    · have g : g1 m (M.σK K n j) ≤ a * n := le_of_mul_le_mul_right (by linarith [A.2]) (s0.lt_of_ne' z)
      exact (mul_le_mul_of_nonneg_right g (by positivity)).trans_eq (by field_simp)
omit ζ1 in
/-- The bound with no key. -/
theorem key_bound_nokey {ω0 Hash : ℝ} (hω : n ≤ 2 * ω0 * m ^ 2) (H0 : 0 ≤ Hash) (hH : M.hashK K n j m m' lb J ≤ Hash)
    (c0 : 0 < 1 - ζ - 4 * Hash) :
    M.b (fun u => K.sound u ∧ ∀ k, ¬ K.valid u k) ≤ max ω0 (M.en (fun _ => True) / (1 - ζ - 4 * Hash)) := by
  refine (b_le K hj hn).trans ?_
  rcases le_total (n * M.σK K n j) ω0 with l | l
  · exact l.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have q := g1_low (m := m) (σK_le K hj hn w) (le_of_mul_le_mul_left (a := n) (by
    nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (m : ℝ))]) hn)
  have r := runK K hj hn w hm o hm' hc co
  rw [if_neg fun z => by rw [z] at q; norm_num at q] at r
  have g0 : 0 < g1 m (M.σK K n j) := (g1_nonneg _ _).lt_of_ne fun z => by rw [← z] at q; norm_num at q
  rw [le_div_iff₀ c0, mul_assoc, ← le_div_iff₀' hn]
  refine le_of_mul_le_mul_left ?_ g0
  nlinarith [mul_le_mul_of_nonneg_left q H0]
end Eng

end QueryEngine
