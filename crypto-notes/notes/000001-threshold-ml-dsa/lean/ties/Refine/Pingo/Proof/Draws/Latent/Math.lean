import Refine.Pingo.Proof.Draws.Tables
import Pingo.Squares.Proof.Rotation
/-! # Sizes in the reflections and in the threshold -/
noncomputable section
namespace Refine.Pingo.La
open Finset _root_.Pingo _root_.Pingo.Squares
open _root_.Pingo.Relation (real)

/-! ## The reflections -/
variable (T : Vectors) (hat : Fin 257 → ℤ)
def alpha (t : Fin 257) (y : Fin 257 → ℤ) : ℤ := (2 ^ 41 * ∑ j, T.mirror t j * y j).tdiv (∑ j, T.mirror t j ^ 2)
def reflect (t : Fin 257) (y : Fin 257 → ℤ) (i : Fin 257) : ℤ := y i - (alpha T t y * T.mirror t i + 2 ^ 39) / 2 ^ 40
def after (l : List (Fin 257)) : Fin 257 → ℤ := l.foldr (reflect T) fun i => -T.sign i * hat i
theorem turned_eq : T.turned hat = after T hat (List.finRange 257) := rfl

variable {T hat}
theorem mirror_norm (h : ∑ t, T.square t ≤ 2 ^ 20 * 2 ^ 56) (t : Fin 257) : ‖real (T.mirror t)‖ ≤ 2 ^ 40 := by
  have n0 : √(T.square t : ℝ) ≤ 2 ^ 38 := Real.sqrt_le_iff.2 ⟨by positivity, by
    have := single_le_sum (f := T.square) (fun t _ => T.square_nonneg t) (mem_univ t)
    exact_mod_cast (by omega : T.square t ≤ (2 ^ 38) ^ 2)⟩
  linarith [T.norm_mirror_le t]
theorem after_norm (h : ∑ t, T.square t ≤ 2 ^ 20 * 2 ^ 56) (l : List (Fin 257)) :
    ‖real (after T hat l)‖ ≤ ‖real hat‖ + l.length * 10 := by
  induction l with
  | nil =>
    have : real (after T hat []) = T.signs (real hat) := by ext i; rw [Vectors.signs_apply]; simp [real, after]
    rw [this]; simp
  | cons t l ih =>
    rw [List.length_cons, Nat.cast_succ, show after T hat (t :: l) = reflect T t (after T hat l) from rfl]
    generalize after T hat l = y at *
    obtain ⟨δ, ρ, hδ, hρ, e⟩ := step_near 39 (T.mirror t) y
    have n1 : ‖(δ / 2 ^ (39 + 1)) • real (T.mirror t)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (39 + 1))]
      have := mul_le_mul (div_le_div_of_nonneg_right hδ (by positivity : (0 : ℝ) ≤ 2 ^ (39 + 1)))
        (mirror_norm h t) (norm_nonneg _) (by positivity)
      exact this.trans (by norm_num)
    have n2 := norm_le_card (s := univ) (ρ := ρ) (c := 1 / 2) (by norm_num) fun i => by
      rw [if_pos (mem_univ i)]; exact (hρ i).trans (by split_ifs <;> norm_num)
    have n3 : √(#(univ : Finset (Fin 257)) : ℝ) ≤ 17 := Real.sqrt_le_iff.2 ⟨by norm_num, by simp; norm_num⟩
    have n4 : ‖house (real (T.mirror t)) (real y)‖ = ‖real y‖ := by rw [← reflection_eq, LinearIsometryEquiv.norm_map]
    refine (congrArg norm e).trans_le ((norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_))
    linarith
theorem sq_of_norm {y : Fin 257 → ℤ} {b : ℤ} (h : ‖real y‖ ≤ b) : ∑ i, y i ^ 2 ≤ b ^ 2 := by
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_real_sq] at this
  exact_mod_cast this
theorem after_sq (h : ∑ t, T.square t ≤ 2 ^ 20 * 2 ^ 56) (hh : ∑ t, hat t ^ 2 ≤ (2 ^ 80 + 18) ^ 2) (l : List (Fin 257))
    (hl : l.length ≤ 257) : ∑ i, after T hat l i ^ 2 ≤ (2 ^ 80 + 2588) ^ 2 := by
  refine sq_of_norm ((after_norm h l).trans ?_)
  have a : ‖real hat‖ ≤ 2 ^ 80 + 18 := (abs_le_of_sq_le_sq' (by rw [norm_real_sq]; exact_mod_cast hh) (by positivity)).2
  have b : (l.length : ℝ) ≤ 257 := by exact_mod_cast hl
  push_cast; linarith
theorem entry_le {y : Fin 257 → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∑ i, y i ^ 2 ≤ b ^ 2) (i) : |y i| ≤ b :=
  abs_le.2 (abs_le_of_sq_le_sq' ((single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h) hb)
theorem mirror_pos (h : T.Long) (t : Fin 257) : 0 < ∑ j, T.mirror t j ^ 2 := by
  have a := T.le_norm_mirror h t
  have m : (0 : ℝ) < #(Ici t) := by exact_mod_cast card_pos.2 ⟨t, mem_Ici.2 le_rfl⟩
  have b : 0 < ‖real (T.mirror t)‖ := lt_of_lt_of_le (by positivity) a
  have := pow_pos b 2
  rw [norm_real_sq] at this
  exact_mod_cast this
theorem mirror_sign (h : T.Long) (t : Fin 257) : 0 ≤ T.mirror t t ↔ T.sign t = 1 := by
  have := (T.height_mem t).1
  unfold Vectors.height at this
  unfold Vectors.mirror Vectors.part Vectors.sign
  simp only [le_refl, if_true]
  split_ifs <;> constructor <;> intro <;> first | omega | contradiction
/-- The inner product, the factor and its products stay in 128 bits. -/
theorem step_sizes (hL : T.Long) (h : ∑ t, T.square t ≤ 2 ^ 20 * 2 ^ 56) (t : Fin 257) {y : Fin 257 → ℤ} (hy : ∑ i, y i ^ 2 ≤ (2 ^ 81) ^ 2) :
    |∑ j, T.mirror t j * y j| ≤ 2 ^ 121 ∧ |alpha T t y| ≤ 2 ^ 122 ∧ ∀ i, |alpha T t y * T.mirror t i| ≤ 2 ^ 122 := by
  have N0 := mirror_pos hL t
  have N1 : ∑ j, T.mirror t j ^ 2 ≤ (2 ^ 40) ^ 2 := sq_of_norm (by exact_mod_cast mirror_norm h t)
  have cs := sum_mul_sq_le_sq_mul_sq univ (T.mirror t) y
  have one (i) : T.mirror t i ^ 2 ≤ ∑ j, T.mirror t j ^ 2 := single_le_sum (f := fun j => T.mirror t j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have q : |alpha T t y| * ∑ j, T.mirror t j ^ 2 ≤ |2 ^ 41 * ∑ j, T.mirror t j * y j| := by
    unfold alpha
    generalize ∑ j, T.mirror t j ^ 2 = N at *
    generalize 2 ^ 41 * ∑ j, T.mirror t j * y j = a
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs a, Int.natAbs_tdiv, ← abs_of_pos N0, ← Int.natCast_natAbs N, Int.natAbs_natCast]
    exact_mod_cast Nat.div_mul_le_self _ _
  generalize ∑ j, T.mirror t j ^ 2 = N at *
  generalize ∑ j, T.mirror t j * y j = D at *
  generalize ∑ i, y i ^ 2 = Y at *
  generalize alpha T t y = A at *
  have d : D ^ 2 ≤ N * (2 ^ 81) ^ 2 := cs.trans (mul_le_mul_of_nonneg_left hy N0.le)
  have k : A ^ 2 * N ≤ (2 ^ 122) ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg (abs_nonneg A) N0.le) q 2
    rw [mul_pow, sq_abs, sq_abs, mul_pow] at this
    refine le_of_mul_le_mul_right ?_ N0
    nlinarith
  refine ⟨abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)), abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg A]) (by positivity)),
    fun i => abs_le.2 (abs_le_of_sq_le_sq' ?_ (by positivity))⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (one i) (sq_nonneg A)).trans k
theorem scaled_sq {y : Fin 257 → ℤ} {r : ℤ} (hy : ∑ i, y i ^ 2 ≤ (2 ^ 80 + 2588) ^ 2) (r0 : 0 ≤ r) (r1 : r ≤ 193 * 2 ^ 109) :
    ∑ t, (r * y t / 2 ^ 112) ^ 2 < 2 ^ 170 := by
  have one (t) : 2 * (2 ^ 112) ^ 2 * (r * y t / 2 ^ 112) ^ 2 ≤ 3 * (r ^ 2 * y t ^ 2) + 6 * (2 ^ 112) ^ 2 := by
    have a := Int.emod_nonneg (r * y t) (show (2 : ℤ) ^ 112 ≠ 0 by positivity)
    have b := Int.emod_lt_of_pos (r * y t) (show (0 : ℤ) < 2 ^ 112 by positivity)
    have c := Int.mul_ediv_add_emod (r * y t) (2 ^ 112)
    rw [← mul_pow]
    generalize r * y t = P at *
    generalize P / 2 ^ 112 = g at *
    generalize P % 2 ^ 112 = m at *
    generalize (2 : ℤ) ^ 112 = B at *
    subst c
    nlinarith [sq_nonneg (B * g + 3 * m), mul_le_mul b.le b.le a (a.trans b.le)]
  have s := sum_le_sum fun t (_ : t ∈ univ) => one t
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin] at s
  have p : r ^ 2 * ∑ i, y i ^ 2 ≤ (193 * 2 ^ 109) ^ 2 * (2 ^ 80 + 2588) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ r0 r1 2) hy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  generalize ∑ t, (r * y t / 2 ^ 112) ^ 2 = G at *
  generalize r ^ 2 * ∑ i, y i ^ 2 = P at *
  norm_num at *
  omega

/-! ## The threshold -/
def coefs : List ℤ := List.ofFn fun k : Fin 29 => 2 ^ 120 / k.val.factorial
def expo (rad : ℤ) : ℤ := 5 * 2 ^ 117 + -rad ^ 2 / 2 ^ 114
def first (scale rad e : ℤ) : ℤ := scale * rad / 2 ^ 116 * (e ^ 2 / 2 ^ 120) / 2 ^ 120
def sq (h : ℤ) : ℤ := h ^ 2 / 2 ^ 120
theorem threshold_eq (s r : ℤ) : thresholdBy s r = sq^[8] (first s r (horner coefs (expo r) 120)) := rfl
theorem horner_mono {x y : ℤ} (x0 : 0 ≤ x) (h : x ≤ y) (F : ℕ) : ∀ c : List ℤ, (∀ a ∈ c, 0 ≤ a) → 0 ≤ horner c x F ∧ horner c x F ≤ horner c y F
  | [], _ => ⟨le_rfl, le_rfl⟩
  | a :: c, hc => by
    obtain ⟨i0, i1⟩ := horner_mono x0 h F c fun b hb => hc b (List.mem_cons_of_mem _ hb)
    have a0 := hc a List.mem_cons_self
    exact ⟨add_nonneg a0 (Int.ediv_nonneg (mul_nonneg i0 x0) (by positivity)),
      add_le_add le_rfl (Int.ediv_le_ediv (by positivity) (mul_le_mul i1 h x0 (i0.trans i1)))⟩
theorem expo_mem {r : ℤ} (r0 : 0 ≤ r) (r1 : r ≤ 193 * 2 ^ 109) : 0 ≤ expo r ∧ expo r ≤ 2 ^ 120 ∧ 0 ≤ r ^ 2 ∧ r ^ 2 ≤ (193 * 2 ^ 109) ^ 2 := by
  have := pow_le_pow_left₀ r0 r1 2
  have := sq_nonneg r
  unfold expo
  generalize r ^ 2 = q at *
  norm_num at *
  omega
theorem down_small {q : ℤ} (q0 : 0 ≤ q) (q1 : q ≤ (193 * 2 ^ 109) ^ 2) : |-q / 2 ^ 114| < 2 ^ 127 := by
  norm_num [abs_lt] at *
  omega
theorem coefs_length : coefs.length = 29 := List.length_ofFn
theorem expo_anti {a r : ℤ} (a0 : 0 ≤ a) (h : a ≤ r) : expo r ≤ expo a :=
  add_le_add le_rfl (Int.ediv_le_ediv (by positivity) (neg_le_neg (pow_le_pow_left₀ a0 h 2)))
theorem coefs_nonneg : ∀ a ∈ coefs, 0 ≤ a := by decide +kernel
theorem part_le : ∀ k ≤ 29, horner (coefs.drop k) (2 ^ 120) 120 < 2 ^ 122 := by decide +kernel
theorem first_mono {s r r' e e' : ℤ} (s0 : 0 ≤ s) (r0 : 0 ≤ r) (e0 : 0 ≤ e) (hr : r ≤ r') (he : e ≤ e') :
    0 ≤ first s r e ∧ first s r e ≤ first s r' e' := by
  have a : 0 ≤ s * r / 2 ^ 116 := Int.ediv_nonneg (mul_nonneg s0 r0) (by positivity)
  have b : 0 ≤ e ^ 2 / 2 ^ 120 := Int.ediv_nonneg (sq_nonneg e) (by positivity)
  have c : s * r / 2 ^ 116 ≤ s * r' / 2 ^ 116 := Int.ediv_le_ediv (by positivity) (mul_le_mul_of_nonneg_left hr s0)
  have d : e ^ 2 / 2 ^ 120 ≤ e' ^ 2 / 2 ^ 120 := Int.ediv_le_ediv (by positivity) (pow_le_pow_left₀ e0 he 2)
  exact ⟨Int.ediv_nonneg (mul_nonneg a b) (by positivity), Int.ediv_le_ediv (by positivity) (mul_le_mul c d b (a.trans c))⟩
def top : ℤ := 1018 * 2 ^ 120 / 1000
theorem top_le : ∀ k ≤ 8, sq^[k] top < 2 ^ 127 := by decide +kernel
theorem sq_iter {h : ℤ} (h0 : 0 ≤ h) (h1 : h ≤ top) (k : ℕ) : 0 ≤ sq^[k] h ∧ sq^[k] h ≤ sq^[k] top := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨Int.ediv_nonneg (sq_nonneg _) (by positivity), Int.ediv_le_ediv (by positivity) (pow_le_pow_left₀ ih.1 ih.2 2)⟩
open Rust pingo in
def lo (l : ℕ) : ℤ := (ints latent.STARTS.val)[l]!
open Rust pingo in
def sc (l : ℕ) : ℤ := (ints latent.SCALES.val)[l]!
theorem tables : ∀ l < 16, 2 ^ 115 ≤ lo l ∧ lo l < lo (l + 1) ∧ lo (l + 1) ≤ 193 * 2 ^ 109 ∧ 0 ≤ sc l ∧ sc l < 2 ^ 120 ∧
    least l ≤ (lo l + 2 ^ 99) / 2 ^ 100 ∧ (lo (l + 1) - 1 + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends l := by
  unfold lo sc pingo.latent.STARTS pingo.latent.SCALES; decide +kernel
theorem grid : ∀ l < 16, ∀ k : ℕ, k < 193 → lo l / 2 ^ 109 ≤ k → k ≤ (lo (l + 1) - 1) / 2 ^ 109 →
    first (sc l) ((k + 1) * 2 ^ 109) (horner coefs (expo (k * 2 ^ 109)) 120) ≤ top := by
  unfold lo sc pingo.latent.STARTS pingo.latent.SCALES; decide +kernel
theorem first_le {l : ℕ} (hl : l < 16) {r : ℤ} (r0 : lo l ≤ r) (r1 : r ≤ lo (l + 1) - 1) :
    0 ≤ first (sc l) r (horner coefs (expo r) 120) ∧ first (sc l) r (horner coefs (expo r) 120) ≤ top := by
  obtain ⟨t1, t2, t3, t4, -⟩ := tables l hl
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r / 2 ^ 109 by omega)
  have g := grid l hl k (by omega) (by omega) (by omega)
  obtain ⟨e0, e1⟩ := horner_mono (expo_mem (r := r) (by omega) (by omega)).1 (expo_anti (a := k * 2 ^ 109) (by omega) (by omega)) 120 _ coefs_nonneg
  obtain ⟨a, b⟩ := first_mono t4 (show 0 ≤ r by omega) e0 (show r ≤ (k + 1) * 2 ^ 109 by omega) e1
  exact ⟨a, b.trans g⟩
end Refine.Pingo.La
