import Glaze.Game.Proof.Fixed.Newton
import Glaze.Proof.Spectrum
/-! # Newton's steps: the sizes on the way, and the errors for three variances -/
noncomputable section
namespace Refine.Glaze.Play.Steps
open Finset Real _root_.Glaze _root_.Glaze.Proof _root_.Glaze.Game _root_.Glaze.Game.Fixed _root_.Glaze.Game.Fixed.Newton
open _root_.Pingo.Scores.Fixed Centre
open _root_.Glaze.Game.Spec (wide less inverted rooted nearest)
variable {a x : Fin 256 → ℤ} {reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ} {A B : ℝ}

/-- The values at the roots are at most B. -/
def Bd (a : Fin 256 → ℤ) (B : ℝ) : Prop := ∀ j, ‖at96 a j‖ ≤ B
theorem Bd.mono (h : Bd a A) (le : A ≤ B) : Bd a B := fun j => (h j).trans le
theorem Bd.wide (h : Bd a A) (h' : Bd x B) : Bd (wide a x) (A * B + 1) := fun j =>
  (norm_le_insert' _ _).trans (add_le_add (norm_mul_le_of_le (h j) (h' j)) ((at96_wide a x j).trans (by norm_num)))
theorem Bd.less (n : ℕ) (h : Bd a A) : Bd (less n a) (n + A) := fun j => by
  rw [at96_less]; exact norm_sub_le_of_le (by simp) (h j)
theorem Bd.sum (h : Bd a A) : ∑ t, ((a t : ℤ) : ℝ) ^ 2 ≤ (A * 2 ^ 96) ^ 2 := by
  have : ∑ t, ((a t : ℝ) / 2 ^ 96) ^ 2 ≤ A ^ 2 := by
    rw [← avg_value_sq, ← avg_const (A ^ 2)]
    exact avg_mono fun j => pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  simp only [div_pow, ← sum_div] at this
  rw [div_le_iff₀ (by positivity)] at this
  rwa [mul_pow]
theorem Bd.get (h : Bd a A) (t : Fin 256) : |((a t : ℤ) : ℝ)| ≤ A * 2 ^ 96 :=
  abs_le_of_sq_le_sq ((single_le_sum (f := fun t => ((a t : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)).trans h.sum)
    (mul_nonneg ((norm_nonneg _).trans (h 0)) (by positivity))
theorem of_near {m r : ℝ} {z : ℂ} (m0 : 0 < m) (h : ‖m * z - 1‖ ≤ r) (le : 1 + r ≤ m * B) : ‖z‖ ≤ B := by
  have := (size_le h).trans le
  rw [norm_mul, Complex.norm_of_nonneg m0.le] at this
  exact le_of_mul_le_mul_left this m0

theorem inverted_sizes (h : Starts reciprocal root) {M : Fin 256 → ℝ} {d : ℝ} (hd : d ≤ 2⁻¹ ^ 62)
    (hM : ∀ j, 2⁻¹ ^ 10 ≤ M j ∧ M j ≤ 2 ∧ ‖at96 a j - M j‖ ≤ M j * d) :
    Bd a 3 ∧ Bd (reciprocal a) (2 ^ 11) ∧ Bd (wide (reciprocal a) (less 2 (wide a (reciprocal a)))) (2 ^ 11) := by
  have part (j) : |(at96 a j).re - M j| ≤ M j * 2⁻¹ ^ 62 ∧ |(at96 a j).im| ≤ M j * 2⁻¹ ^ 62 := by
    obtain ⟨m0, -, c⟩ := hM j
    have c := c.trans (mul_le_mul_of_nonneg_left hd (le_trans (by positivity) m0))
    exact ⟨by simpa using (Complex.abs_re_le_norm _).trans c, by simpa using (Complex.abs_im_le_norm _).trans c⟩
  have all (j) : ‖at96 a j‖ ≤ 3 ∧ ‖at96 (reciprocal a) j‖ ≤ 2 ^ 11 ∧
      ‖at96 (wide (reciprocal a) (less 2 (wide a (reciprocal a)))) j‖ ≤ 2 ^ 11 := by
    have start := (starts h (a := a) (fun j => by
      obtain ⟨m0, m2, -⟩ := hM j
      obtain ⟨p1, p2⟩ := part j
      exact ⟨by linarith [(abs_le.1 p1).1], by linarith [(abs_le.1 p1).2], by linarith⟩) j).1
    obtain ⟨m0, m2, c⟩ := hM j
    have mp : 0 < M j := lt_of_lt_of_le (by positivity) m0
    obtain ⟨δ, e, b⟩ := relative mp (at96 a j)
    have s : ‖δ‖ ≤ d := le_of_mul_le_mul_left (b.trans_le c) mp
    have step (x) {r} (hx : ‖M j * at96 x j - 1‖ ≤ r) := inv_step mp.le m2 s hx (e ▸ at96_wide a x j)
      (by simpa only [at96_less, Int.cast_ofNat] using at96_wide x (less 2 (wide a x)) j)
    have p := abs_le.1 (part j).1
    have r0 := start_near (m := M j) (by linarith [p.1]) (abs_le.2 ⟨by linarith [p.1, p.2], by linarith [p.1, p.2]⟩) start
    have d0 := (norm_nonneg _).trans s
    refine ⟨(norm_le_insert' _ (M j : ℂ)).trans ?_, of_near mp r0 (by linarith),
      of_near mp ((step _ r0).trans (show _ ≤ 1.001 * 2⁻¹ ^ 40 by linarith)) (by linarith)⟩
    rw [Complex.norm_of_nonneg mp.le]
    nlinarith
  exact ⟨fun j => (all j).1, fun j => (all j).2.1, fun j => (all j).2.2⟩

/-- The error after two steps at one root, from the error d of the element there. -/
theorem inverted_at (h : Starts reciprocal root) {M : Fin 256 → ℝ}
    (hM : ∀ j, 2⁻¹ ^ 10 ≤ M j ∧ M j ≤ 2 ∧ ‖at96 a j - M j‖ ≤ M j * 2⁻¹ ^ 62) (j : Fin 256) {d : ℝ} (hd : d ≤ 2⁻¹ ^ 62)
    (c : ‖at96 a j - M j‖ ≤ M j * d) : ‖M j * at96 (inverted a (reciprocal a)) j - 1‖ ≤ 1.001 * d + 5.1 * 2⁻¹ ^ 81 := by
  have part (j) : |(at96 a j).re - M j| ≤ M j * 2⁻¹ ^ 62 ∧ |(at96 a j).im| ≤ M j * 2⁻¹ ^ 62 :=
    ⟨by simpa using (Complex.abs_re_le_norm _).trans (hM j).2.2, by simpa using (Complex.abs_im_le_norm _).trans (hM j).2.2⟩
  have start := (starts h (a := a) (fun j => by
    obtain ⟨m0, m2, -⟩ := hM j
    obtain ⟨p1, p2⟩ := part j
    exact ⟨by linarith [(abs_le.1 p1).1], by linarith [(abs_le.1 p1).2], by linarith⟩) j).1
  obtain ⟨m0, m2, -⟩ := hM j
  have mp : 0 < M j := lt_of_lt_of_le (by positivity) m0
  obtain ⟨δ, e, b⟩ := relative mp (at96 a j)
  have s : ‖δ‖ ≤ d := le_of_mul_le_mul_left (b.trans_le c) mp
  have step (x) {r} (hx : ‖M j * at96 x j - 1‖ ≤ r) := inv_step mp.le m2 s hx (e ▸ at96_wide a x j)
    (by simpa only [at96_less, Int.cast_ofNat] using at96_wide x (less 2 (wide a x)) j)
  have p := abs_le.1 (part j).1
  have r0 := start_near (m := M j) (by linarith [p.1]) (abs_le.2 ⟨by linarith [p.1, p.2], by linarith [p.1, p.2]⟩) start
  have d0 := (norm_nonneg _).trans s
  exact (step _ ((step _ r0).trans (show _ ≤ 1.001 * 2⁻¹ ^ 40 by linarith))).trans (by linarith)

theorem root_step' {s r : ℝ} {δ x y p q w : ℂ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hd : ‖δ‖ ≤ 2⁻¹ ^ 60) (hr : r ≤ 2⁻¹ ^ 20)
    (hx : ‖s * x - 1‖ ≤ r) (hp : ‖p - x * x‖ ≤ 2⁻¹ ^ 81) (hq : ‖q - (s ^ 2 : ℝ) * (1 + δ) * p‖ ≤ 2⁻¹ ^ 81)
    (hw : ‖w - x * (3 - q)‖ ≤ 2⁻¹ ^ 81) (hy : ‖y - 2⁻¹ * w‖ ≤ 2⁻¹ ^ 81) : ‖s * y - 1 + 2⁻¹ * δ‖ ≤ 2 * (r * r) + 7 * 2⁻¹ ^ 81 := by
  have u : ‖s * x‖ ≤ 1.1 := (size_le (hx.trans hr)).trans (by norm_num)
  have t : ‖(s : ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg s0).trans_le s1
  have h : ‖(2⁻¹ : ℂ)‖ ≤ 2⁻¹ := by norm_num
  have o : ‖(1 : ℂ)‖ ≤ 1 := norm_one.le
  rw [show s * y - 1 + 2⁻¹ * δ = s * (y - 2⁻¹ * w) + 2⁻¹ * (s * (w - x * (3 - q))) -
    (s * x - 1) * (s * x - 1) * (1 + 2⁻¹ * (s * x)) - (s * x - 1) * (s * x * (s * x) + s * x + 1) * (2⁻¹ * δ) -
    2⁻¹ * (s * x) * (s * s * (1 + δ) * (p - x * x) + (q - (s ^ 2 : ℝ) * (1 + δ) * p)) by push_cast; ring]
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le t hy)
    (norm_mul_le_of_le h (norm_mul_le_of_le t hw))) (norm_mul_le_of_le (norm_mul_le_of_le hx hx)
    (norm_add_le_of_le o (norm_mul_le_of_le h u)))) (norm_mul_le_of_le (norm_mul_le_of_le (hx.trans hr) (norm_add_le_of_le
    (norm_add_le_of_le (norm_mul_le_of_le u u) u) o)) (norm_mul_le_of_le h hd))) (norm_mul_le_of_le (norm_mul_le_of_le h u)
    (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le t t) (norm_add_le_of_le o hd)) hp) hq))).trans ?_
  linarith [mul_self_nonneg r]
theorem root_last' {s d : ℝ} {δ x y : ℂ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hd : ‖δ‖ ≤ 2⁻¹ ^ 60) (hs : s * ‖δ‖ ≤ d)
    (hx : ‖s * x - 1 + 2⁻¹ * δ‖ ≤ 71 * 2⁻¹ ^ 81) (hy : ‖y - (s ^ 2 : ℝ) * (1 + δ) * x‖ ≤ 2⁻¹ ^ 81) :
    ‖1 - -y - (1 + s : ℝ)‖ ≤ d / 2 + 74 * 2⁻¹ ^ 81 := by
  have t : ‖(s : ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg s0).trans_le s1
  have h : ‖(2⁻¹ : ℂ)‖ ≤ 2⁻¹ := by norm_num
  have a : ‖s * δ‖ ≤ d := by rwa [norm_mul, Complex.norm_of_nonneg s0]
  rw [show 1 - -y - (1 + s : ℝ) = y - (s ^ 2 : ℝ) * (1 + δ) * x + s * (s * x - 1 + 2⁻¹ * δ) * (1 + δ) + 2⁻¹ * (s * δ) -
    2⁻¹ * s * δ * δ by push_cast; ring]
  refine (norm_sub_le_of_le (norm_add_le_of_le (norm_add_le_of_le hy (norm_mul_le_of_le (norm_mul_le_of_le t hx)
    (norm_add_le_of_le norm_one.le hd))) (norm_mul_le_of_le h a))
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le h t) hd) hd)).trans ?_
  linarith
theorem rest_near' {l m : ℝ} {x y p : ℂ} (m0 : 2⁻¹ ^ 10 ≤ m) (l0 : 0 ≤ l) (l1 : l ≤ m ^ 2) (hx : ‖x - l‖ ≤ 3 / 2 ^ 88)
    (hy : ‖(m * m : ℝ) * y - 1‖ ≤ 28 * 2⁻¹ ^ 81) (hp : ‖p - x * y‖ ≤ 2⁻¹ ^ 81) :
    ‖1 - p - (1 - l / m ^ 2 : ℝ)‖ ≤ 24606 * 2⁻¹ ^ 81 := by
  have mp : 0 < m := lt_of_lt_of_le (by positivity) m0
  have m' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 mp.ne'
  have a : ‖((l / m ^ 2 : ℝ) : ℂ)‖ ≤ 1 := (Complex.norm_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ l1 (sq_nonneg _))
  have b : ‖((1 / m ^ 2 : ℝ) : ℂ)‖ ≤ 2 ^ 20 := (Complex.norm_of_nonneg (by positivity)).trans_le
    ((one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) m0 2)).trans (by norm_num))
  rw [show 1 - p - (1 - l / m ^ 2 : ℝ) = (l / m ^ 2 : ℝ) * -((m * m : ℝ) * y - 1) - (p - x * y) -
    (x - l) * (1 / m ^ 2 : ℝ) * ((m * m : ℝ) * y) by push_cast; field_simp; ring]
  exact (norm_sub_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le a ((norm_neg _).trans_le hy)) hp)
    (norm_mul_le_of_le (norm_mul_le_of_le hx b) (size_le hy))).trans (by norm_num)

/-- One step toward the inverse root. -/
def half (a r : Fin 256 → ℤ) : Fin 256 → ℤ := fun t => wide r (less 3 (wide a (wide r r))) t / 2
theorem rooted_all (h : Starts reciprocal root) {S : Fin 256 → ℝ}
    (hS : ∀ j, 0.128 ≤ S j ∧ S j ≤ 1 ∧ ‖at96 a j - (S j ^ 2 : ℝ)‖ ≤ 24606 * 2⁻¹ ^ 81) (j : Fin 256) :
    ‖at96 a j‖ ≤ 2 ∧ ‖at96 (root a) j‖ ≤ 9 ∧ ‖at96 (half a (root a)) j‖ ≤ 9 ∧ ‖at96 (rooted a (root a)) j‖ ≤ 9 ∧
    ‖at96 (less 1 (-wide a (rooted a (root a)))) j - (1 + S j : ℝ)‖ ≤ 96300 * 2⁻¹ ^ 81 ∧
    S j * ‖at96 (less 1 (-wide a (rooted a (root a)))) j - (1 + S j : ℝ)‖ ≤ 12377 * 2⁻¹ ^ 81 := by
  have part (j) : 0.128 ^ 2 ≤ S j ^ 2 ∧ S j ^ 2 ≤ 1 ∧ |(at96 a j).re - S j ^ 2| ≤ 24606 * 2⁻¹ ^ 81 ∧ |(at96 a j).im| ≤ 24606 * 2⁻¹ ^ 81 := by
    obtain ⟨s0, s1, c⟩ := hS j
    exact ⟨pow_le_pow_left₀ (by norm_num) s0 2, pow_le_one₀ (by linarith) s1, (Complex.abs_re_le_norm _).trans c,
      by simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using (Complex.abs_im_le_norm _).trans c⟩
  have start := (starts h (a := a) (fun j => by
    obtain ⟨q0, q1, p1, p2⟩ := part j
    exact ⟨by linarith [(abs_le.1 p1).1], by linarith [(abs_le.1 p1).2], by linarith⟩) j).2
  obtain ⟨s0, s1, c⟩ := hS j
  obtain ⟨q0, q1, p, -⟩ := part j
  have sp : 0 < S j := by linarith
  have top : ‖at96 a j‖ ≤ 2 := (norm_le_insert' _ ((S j ^ 2 : ℝ) : ℂ)).trans (by
    rw [Complex.norm_of_nonneg (sq_nonneg _)]; linarith)
  obtain ⟨δ, e, b⟩ := relative (pow_pos sp 2) (at96 a j)
  have n := norm_nonneg δ
  have s : ‖δ‖ ≤ 2⁻¹ ^ 60 := by linarith [mul_le_mul_of_nonneg_right q0 n]
  have s' : S j * ‖δ‖ ≤ 192300 * 2⁻¹ ^ 81 := by linarith [mul_le_mul_of_nonneg_right s0 (mul_nonneg sp.le n)]
  have prod (x) := at96_wide a x j
  rw [e] at prod
  have step (x) {r} (hr : r ≤ 2⁻¹ ^ 20) (hx : ‖S j * at96 x j - 1‖ ≤ r) := root_step' sp.le s1 s hr hx (at96_wide x x j) (prod _)
    (by simpa only [at96_less, Int.cast_ofNat] using at96_wide x (less 3 (wide a (wide x x))) j) (at96_half _ j)
  have p := abs_le.1 p
  have low : 1 / 8 ≤ √(at96 a j).re := le_sqrt_of_sq_le (by linarith [p.1])
  have sq := sq_sqrt (show 0 ≤ (at96 a j).re by linarith [p.1])
  have gap : |S j - √(at96 a j).re| ≤ 2⁻¹ ^ 22 * √(at96 a j).re := by
    obtain ⟨p1, p2⟩ := p
    generalize √(at96 a j).re = y, S j = z, (at96 a j).re = β at *
    exact abs_le.2 ⟨by nlinarith only [s0, low, sq, p2], by nlinarith only [s0, low, sq, p1]⟩
  have drop {z : ℂ} {r} (hz : ‖z + 2⁻¹ * δ‖ ≤ r) : ‖z‖ ≤ r + 1 * 2⁻¹ ^ 60 :=
    (norm_le_add_norm_add _ _).trans (add_le_add hz (norm_mul_le_of_le (show ‖(2⁻¹ : ℂ)‖ ≤ 1 by norm_num) s))
  have r0 := start_near (by linarith) gap start
  have r1 := (drop (step _ le_rfl r0)).trans (show _ ≤ 2⁻¹ ^ 38 by norm_num)
  have r2 := (step _ (by norm_num) r1).trans (show _ ≤ 71 * 2⁻¹ ^ 81 by norm_num)
  refine ⟨top, of_near sp r0 (by linarith), of_near sp r1 (by linarith), of_near sp (drop r2) (by linarith), ?_⟩
  rw [at96_less, at96_neg, Int.cast_one]
  refine ⟨(root_last' sp.le s1 s s' r2 (prod _)).trans (by norm_num), ?_⟩
  refine (mul_le_mul_of_nonneg_left (root_last' sp.le s1 s le_rfl r2 (prod _)) sp.le).trans ?_
  rw [show S j * (S j * ‖δ‖ / 2 + 74 * 2⁻¹ ^ 81) = S j ^ 2 * ‖δ‖ / 2 + 74 * 2⁻¹ ^ 81 * S j by ring]
  linarith only [b, c, s1]

theorem scaled_near' {D : ℕ} (D0 : 0 < D) (D1 : D ≤ 4096) {m r : ℝ} {j : Fin 256} (m0 : 0 ≤ m) (h : ‖m * at96 a j - 1‖ ≤ r) :
    ‖m * value (fun t => D * (if D = 1 then a t else nearest (a t * (2 ^ 96 / D)) 96 : ℤ) / 2 ^ 96) j - 1‖ ≤
      r + (m * 16 + 0.125) * 2⁻¹ ^ 81 := by
  split_ifs with c
  · simp only [c, Nat.cast_one, one_mul]; exact h.trans (le_add_of_nonneg_right (by positivity))
  have D' : (0 : ℤ) < D := by exact_mod_cast D0
  have h1 := (Int.cast_le (R := ℝ)).2 (Int.ediv_mul_le (2 ^ 96) D'.ne')
  have h2 := (Int.cast_lt (R := ℝ)).2 (Int.lt_ediv_add_one_mul_self (2 ^ 96) D')
  have D1 : (D : ℝ) ≤ 4096 := by exact_mod_cast D1
  generalize (2 ^ 96 / D : ℤ) = F at *
  push_cast at h1 h2
  have near := at96_near (a := fun t => nearest (a t * F) 96) (g := (F / 2 ^ 96 : ℝ) • fun t => (a t / 2 ^ 96 : ℝ))
    (fun t => (congrArg (|_ - ·|) (by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring)).trans_le
      (Centre.nearest_near (a t * F) 95)) j
  have e : value (fun t => D * (nearest (a t * F) 96 : ℤ) / 2 ^ 96) j = (D : ℝ) * at96 (fun t => nearest (a t * F) 96) j := by
    rw [at96, ← value_smul]; exact congrArg (value · j) (funext fun t => mul_div_assoc ..)
  rw [value_smul, show value _ j = at96 a j from rfl] at near
  rw [e]
  generalize at96 (fun t => nearest (a t * F) 96) j = y, at96 a j = x at *
  rw [show m * ((D : ℝ) * y) - 1 = (m * D : ℝ) * (y - (F / 2 ^ 96 : ℝ) * x) + (F * D / 2 ^ 96 : ℝ) * (m * x - 1) -
    (1 - F * D / 2 ^ 96 : ℝ) by push_cast; ring]
  refine (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le ((Complex.norm_of_nonneg (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left D1 m0)) near) (norm_mul_le_of_le (r₁ := 1) ((Complex.norm_of_nonneg (by linarith)).trans_le (by linarith)) h))
    (Complex.norm_of_nonneg (by linarith)).le).trans (by linarith)

/-- The sizes of all values on the way, and the errors before the scale. -/
structure Chain (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) (g kk : Fin 256 → ℤ) (k L : Fin 256 → ℝ) : Prop where
  first : Bd kk 3 ∧ Bd (reciprocal kk) (2 ^ 11) ∧ Bd (wide (reciprocal kk) (less 2 (wide kk (reciprocal kk)))) (2 ^ 11)
  inverse : Bd (inverted kk (reciprocal kk)) (2 ^ 11) ∧ ∀ j, ‖k j * at96 (inverted kk (reciprocal kk)) j - 1‖ ≤ 13.2 * 2⁻¹ ^ 81
  load : Bd g 2
  rest : let i := inverted kk (reciprocal kk); let b := less 1 (wide g (wide i i)); let s := less 1 (-wide b (rooted b (root b)))
    (Bd b 2 ∧ Bd (root b) 9 ∧ Bd (half b (root b)) 9 ∧ Bd (rooted b (root b)) 9) ∧
    (Bd s 3 ∧ Bd (reciprocal s) (2 ^ 11) ∧ Bd (wide (reciprocal s) (less 2 (wide s (reciprocal s)))) (2 ^ 11)) ∧
    Bd (inverted s (reciprocal s)) 2 ∧ ∀ j, ‖(k j ^ 2 * (1 + √(1 - L j / k j ^ 2)) : ℝ) *
      at96 (wide (wide i i) (inverted s (reciprocal s))) j - 1‖ ≤ 96500 * 2⁻¹ ^ 81
  fine : let i := inverted kk (reciprocal kk); let b := less 1 (wide g (wide i i)); let s := less 1 (-wide b (rooted b (root b)))
    ∀ j, (1 - √(1 - L j / k j ^ 2)) * ‖(k j ^ 2 * (1 + √(1 - L j / k j ^ 2)) : ℝ) *
      at96 (wide (wide i i) (inverted s (reciprocal s))) j - 1‖ ≤ 75050 * 2⁻¹ ^ 81
theorem chain (h : Starts reciprocal root) {g kk : Fin 256 → ℤ} {k L : Fin 256 → ℝ}
    (key : ∀ j, 2⁻¹ ^ 10 ≤ k j ∧ k j ≤ 1 ∧ 0 ≤ L j ∧ 0.128 ^ 2 ≤ 1 - L j / k j ^ 2)
    (hk : ∀ j, ‖at96 kk j - k j‖ ≤ 2⁻¹ ^ 88) (hl : ∀ j, ‖at96 g j - L j‖ ≤ 3 / 2 ^ 88) : Chain reciprocal root g kk k L := by
  have kp (j) : 0 < k j := lt_of_lt_of_le (by positivity) (key j).1
  have l1 (j) : L j ≤ k j ^ 2 := (div_le_one (pow_pos (kp j) 2)).1 (by linarith [(key j).2.2.2])
  have hM (j) : 2⁻¹ ^ 10 ≤ k j ∧ k j ≤ 2 ∧ ‖at96 kk j - k j‖ ≤ k j * 2⁻¹ ^ 78 :=
    ⟨(key j).1, by linarith [(key j).2.1], (hk j).trans (by linarith [(key j).1])⟩
  have h1 (j) := (inverted_near h (d := 2⁻¹ ^ 78) (by norm_num) hM j).trans (show _ ≤ 13.2 * 2⁻¹ ^ 81 by norm_num)
  have h2 (j) := (product (mul_pos (kp j) (kp j)).le (mul_le_one₀ (key j).2.1 (kp j).le (key j).2.1) (h1 j) (h1 j)
    (at96_wide _ _ j)).trans (show _ ≤ 28 * 2⁻¹ ^ 81 by norm_num)
  have s1 (j) : √(1 - L j / k j ^ 2) ≤ 1 := sqrt_le_one.2 (sub_le_self _ (div_nonneg (key j).2.2.1 (sq_nonneg _)))
  have h3 := rooted_all h (S := fun j => √(1 - L j / k j ^ 2)) fun j => ⟨le_sqrt_of_sq_le (key j).2.2.2, s1 j, by
    rw [sq_sqrt (le_trans (by norm_num) (key j).2.2.2)]
    exact (at96_less 1 _ j).symm ▸ Int.cast_one (R := ℂ) ▸
      rest_near' (key j).1 (key j).2.2.1 (l1 j) (hl j) (h2 j) (at96_wide _ _ j)⟩
  have hS (j) : 2⁻¹ ^ 10 ≤ 1 + √(1 - L j / k j ^ 2) ∧ 1 + √(1 - L j / k j ^ 2) ≤ 2 ∧ _ ≤ _ :=
    ⟨by linarith [sqrt_nonneg (1 - L j / k j ^ 2)], by linarith [s1 j],
      (h3 j).2.2.2.2.1.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sqrt_nonneg (1 - L j / k j ^ 2))))⟩
  have h4 := inverted_near h (d := 96300 * 2⁻¹ ^ 81) (by norm_num) hS
  have m2 (j) : k j ^ 2 * (1 + √(1 - L j / k j ^ 2)) ≤ 2 :=
    (mul_le_mul (pow_le_one₀ (kp j).le (key j).2.1) (hS j).2.1 (by positivity) zero_le_one).trans (by norm_num)
  refine ⟨inverted_sizes h (by norm_num) hM, ⟨fun j => of_near (kp j) (h1 j) (by linarith [(key j).1]), h1⟩, fun j => ?_,
    ⟨⟨fun j => (h3 j).1, fun j => (h3 j).2.1, fun j => (h3 j).2.2.1, fun j => (h3 j).2.2.2.1⟩, inverted_sizes h (by norm_num) hS,
    fun j => of_near (by positivity) (h4 j) (by linarith [sqrt_nonneg (1 - L j / k j ^ 2)]), fun j => ?_⟩, fun j => ?_⟩
  · refine (norm_le_insert' _ (L j : ℂ)).trans ?_
    rw [Complex.norm_of_nonneg (key j).2.2.1]
    linarith [hl j, l1 j, pow_le_one₀ (n := 2) (kp j).le (key j).2.1]
  · exact (product (by positivity) (m2 j) (sq (k j) ▸ h2 j) (h4 j) (at96_wide _ _ j)).trans (by norm_num)
  · have s0 : 0.128 ≤ √(1 - L j / k j ^ 2) := le_sqrt_of_sq_le (key j).2.2.2
    have a := (h3 j).2.2.2.2.2
    have h5 := fun d => inverted_at h (fun j => ⟨(hS j).1, (hS j).2.1, (hS j).2.2.trans
      (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))⟩) j (d := d)
    have s1 := s1 j
    set S := √(1 - L j / k j ^ 2)
    have p : 0 < S * (1 + S) := by positivity
    have d1 : 12377 * 2⁻¹ ^ 81 / (S * (1 + S)) ≤ 2⁻¹ ^ 62 := by rw [div_le_iff₀ p]; nlinarith
    have d2 : (1 - S) * (12377 * 2⁻¹ ^ 81 / (S * (1 + S))) ≤ 6.05 * (12377 * 2⁻¹ ^ 81) := by
      rw [← mul_div_assoc, div_le_iff₀ p]; nlinarith
    have := product (by positivity) (m2 j) (sq (k j) ▸ h2 j) (h5 _ d1 (by
      rw [← mul_div_assoc, le_div_iff₀ p]
      linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + S by positivity)])) (at96_wide _ _ j)
    refine (mul_le_mul_of_nonneg_left this (by linarith)).trans ?_
    generalize 12377 * 2⁻¹ ^ 81 / (S * (1 + S)) = d at *
    linarith only [d2, s0]

end Refine.Glaze.Play.Steps
