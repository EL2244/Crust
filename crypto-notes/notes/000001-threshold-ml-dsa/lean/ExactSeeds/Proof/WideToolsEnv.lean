import Common.Regularity.Proof.WindowsTop
/-! # Envelopes of windows, their sums of powers, and ideals of few slots

These tools hold for windows of any length. High powers of a narrow window are summed by blocks of frequencies. -/
noncomputable section
set_option exponentiation.threshold 6000
namespace ExactSeeds.Proof.Wide
open Classical Finset Real Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num
open scoped BigOperators
attribute [local irreducible] ideal slots total power

theorem sin_ang_wide {n : ℕ} (hn : n ≤ 100000) : 3.14 * n / 8380417 ≤ sin (ang n) := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have n1 : (n : ℝ) ≤ 100000 := by exact_mod_cast hn
  have lo : 3.1415 * n / 8380417 ≤ ang n := by unfold ang; gcongr; linarith [pi_gt_d4]
  have hi : ang n ≤ 0.0376 := by
    unfold ang; rw [div_le_iff₀ (by norm_num)]; nlinarith [pi_lt_d4, pi_pos]
  have a0 := ang_nonneg n
  have cube : ang n ^ 3 ≤ 0.0015 * ang n := by nlinarith [mul_le_mul hi hi a0 (by norm_num)]
  have := sin_ge_sub_cube a0
  linarith

/-- From a size `r` of at most 100,000 on, the modulus of a window stays under `q / (3.14 W r)`. -/
theorem dir_le_wide {W r : ℕ} (h0 : 0 < W) (hW : W ≤ q) (r0 : 0 < r) (hr : r ≤ 100000) {x : Fq}
    (hx : r ≤ x.valMinAbs.natAbs) : dir W x ≤ 8380417 / (3.14 * W * r) := by
  have n0 : (0 : ℝ) < r := by exact_mod_cast r0
  have W0 : (0 : ℝ) < W := by exact_mod_cast h0
  have mono : ang r ≤ ang x.valMinAbs.natAbs := by
    have : (r : ℝ) ≤ x.valMinAbs.natAbs := by exact_mod_cast hx
    unfold ang; gcongr
  refine (dir_le_inv h0 hW (by positivity) ((sin_ang_wide hr).trans (sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [ang_nonneg r, pi_pos]) (ang_le (size_le x)) mono))).trans_eq ?_
  field_simp

theorem mix_le_wide {W r : ℕ} (h0 : 0 < W) (hW : W ≤ q) {c d : ℝ} (c0 : 0 ≤ c) (r0 : 0 < r) (hr : r ≤ 100000)
    (hd : 8380417 / (3.14 * W * r) + c ≤ d) (x : Fq) (hx : r ≤ x.valMinAbs.natAbs) : mix c (dir W) x ≤ d := by
  linarith [mix_le c0 (shape_dir h0 hW) x, dir_le_wide h0 hW r0 hr hx]

/-! ## High powers by blocks -/

theorem sum_blocks (g : ℕ → ℝ) {h : ℕ} (h0 : 0 < h) (K : ℕ) : ∑ n ∈ range (h * K), g (n / h) = h * ∑ j ∈ range K, g j := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add,
      sum_congr rfl fun x hx => show g ((h * K + x) / h) = g K by
        rw [Nat.mul_add_div h0, Nat.div_eq_of_lt (mem_range.1 hx), add_zero], sum_const, card_range, nsmul_eq_mul]

/-- The largest value of the envelope on block `j` of `h` sizes, in units of `10^-16`. -/
def step (a b h K k c j : ℕ) : ℕ :=
  if j < K then 10000400000000000 + b * (h * (j + 1)) ^ 4 - a * (h * j) ^ 2 else k / (h * j) + 1 + c

theorem power_le_steps {psi : Fq → ℝ} (hs : Shape psi) {a b h K K' k c : ℕ} (h0 : 0 < h) (K0 : 0 < K) (hK : K ≤ K')
    (near : ∀ x : Fq, x.valMinAbs.natAbs < h * K → psi x ≤ lobe a b x.valMinAbs.natAbs / 10 ^ 16)
    (mid : ∀ r : ℕ, h * K ≤ r → r ≤ h * K' → ∀ x : Fq, r ≤ x.valMinAbs.natAbs → psi x ≤ (k / r + c) / 10 ^ 16)
    {d : ℝ} (hd : (k / (h * K' : ℕ) + c) / 10 ^ 16 ≤ d) (m S : ℕ)
    (hS : ∑ j ∈ range K', step a b h K k c j ^ m ≤ S * 10 ^ (16 * m - 2)) (hm : 0 < m) :
    power psi m ≤ 2 * (h * (S / 100) + 4190208 * d ^ m) := by
  have d0 : 0 ≤ d := le_trans (by positivity) hd
  let phi : ℕ → ℝ := fun n => if n < h * K' then (step a b h K k c (n / h) / 10 ^ 16) ^ m else d ^ m
  have p0 (n : ℕ) : 0 ≤ phi n := by simp only [phi]; split_ifs <;> positivity
  have le (x : Fq) : psi x ^ m ≤ phi x.valMinAbs.natAbs := by
    have lo := Nat.mul_div_le x.valMinAbs.natAbs h
    have hi := Nat.lt_mul_div_succ x.valMinAbs.natAbs h0
    simp only [phi]
    split_ifs with h1
    · refine pow_le_pow_left₀ (hs.2 x).1 ?_ m
      unfold step
      split_ifs with h2
      · refine (near x (hi.trans_le (Nat.mul_le_mul_left h h2))).trans (div_le_div_of_nonneg_right ?_ (by positivity))
        exact_mod_cast tsub_le_tsub (by gcongr) (by gcongr)
      · have j0 : 0 < h * (x.valMinAbs.natAbs / h) := Nat.mul_pos h0 (by omega)
        refine (mid _ (Nat.mul_le_mul_left h (not_lt.1 h2)) (lo.trans h1.le) x lo).trans
          (div_le_div_of_nonneg_right ?_ (by positivity))
        generalize h * (x.valMinAbs.natAbs / h) = r at *
        have : (k : ℝ) / r ≤ (k / r + 1 : ℕ) := by
          rw [div_le_iff₀ (by exact_mod_cast j0)]
          exact_mod_cast (by rw [mul_comm]; exact (Nat.lt_mul_div_succ k j0).le)
        rw [Nat.cast_add (k / r + 1)]
        linarith
    · exact pow_le_pow_left₀ (hs.2 x).1 ((mid _ (Nat.mul_le_mul_left h hK) le_rfl x (not_lt.1 h1)).trans hd) m
  have h1 : ∑ n ∈ range (h * K'), phi n ≤ h * (S / 100) := by
    rw [sum_congr rfl fun n hn => if_pos (mem_range.1 hn),
      sum_blocks (fun j => ((step a b h K k c j : ℝ) / 10 ^ 16) ^ m) h0]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simp only [div_pow, ← pow_mul, ← sum_div]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), show 16 * m = (16 * m - 2) + 2 by omega, pow_add]
    have : (∑ j ∈ range K', (step a b h K k c j : ℝ) ^ m) ≤ S * 10 ^ (16 * m - 2) := by exact_mod_cast hS
    nlinarith
  have h2 : ∑ n ∈ Ioc 0 4190208, phi n + phi 0 ≤ ∑ n ∈ range (h * K'), phi n + 4190208 * d ^ m := by
    have z : 0 < h * K' := Nat.mul_pos h0 (by omega)
    rw [← sum_filter_add_sum_filter_not _ (· < h * K'), add_right_comm]
    refine add_le_add ?_ ?_
    · rw [add_comm, ← sum_insert (by simp)]
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.2 ?_) fun n _ _ => p0 n
      rcases mem_insert.1 hn with rfl | hn
      exacts [z, (mem_filter.1 hn).2]
    · rw [sum_congr rfl fun n hn => if_neg (mem_filter.1 hn).2, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans_eq (Nat.card_Ioc 0 4190208)
  unfold power
  refine ((sum_le_sum fun x _ => le x).trans (sum_size_le q phi p0)).trans ?_
  rw [show q / 2 = 4190208 from rfl]
  linarith [p0 0]

/-! ## Low powers -/

theorem dir_sums {W : ℕ} (W0 : 0 < W) (W1 : 2 * W ≤ q) : power (dir W) 4 ≤ 8380417 * (2 * W ^ 2 + 1) / (3 * W ^ 3) ∧
    power (dir W) 2 ≤ 8380417 / W ∧ power (dir W) 1 ≤ 1 + 2 * (8380417 / (2 * W) * 17) := by
  obtain ⟨-, a, b, -⟩ := dirichlet W W0 W1
  exact ⟨b.trans_le (by norm_num [q]), a.trans_le (by norm_num [q]), power_one dirichlet W0 W1⟩

/-- The fourth and the second power of a mixed modulus, from the sums of the modulus. -/
theorem mix_powers {f : Fq → ℝ} (hf : Shape f) {c p4 p2 p1 : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (e4 : power f 4 ≤ p4)
    (e2 : power f 2 ≤ p2) (e1 : power f 1 ≤ p1) :
    power (mix c f) 4 ≤ (1 - c) ^ 4 * p4 + (4 * (1 - c) ^ 3 * c + 6 * c ^ 2) * p2 + 4 * c ^ 3 * p1 + c ^ 4 * 8380417 ∧
      power (mix c f) 2 ≤ (1 - c) ^ 2 * p2 + 2 * c * p1 + c ^ 2 * 8380417 := by
  have a0 : 0 ≤ 1 - c := sub_nonneg.2 c1
  have hm := shape_mix c0 c1 hf
  refine ⟨power_le_poly (by positivity) (by positivity) (by positivity) (fun x => fourth_le (hf.2 x).1 (hf.2 x).2 a0
    (by linarith) c0 (hm.2 x).1 le_rfl) e4 e2 e1, (power_le_poly (k4 := 0) (k2 := (1 - c) ^ 2) (k1 := 2 * c) (k0 := c ^ 2)
      le_rfl (by positivity) (by positivity) (fun x => ?_) e4 e2 e1).trans_eq (by ring)⟩
  unfold mix
  nlinarith [mul_nonneg (mul_nonneg c0 c0) (hf.2 x).1]

/-! ## Ideals of few slots -/

theorem large_one_slot : Large 1 70372 64 :=
  Few.large (d := 4) (n := 64) (B := 70371) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega
theorem large_two_slots : Large 2 41378 16 :=
  Few.large (d := 8) (n := 32) (B := 41377) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega
theorem large_three_slots : Large 3 62032 6 :=
  Few.large (d := 16) (n := 16) (B := 62031) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega
theorem large_four_slots : Large 4 22904 4 :=
  Few.large (d := 16) (n := 16) (B := 22903) rfl (by decide) (by decide) (by norm_num) (by norm_num [q, Nat.factorial])
    fun _ _ => by omega
theorem large_five_slots : Large 5 54279 2 :=
  Few.large (d := 32) (n := 8) (B := 54278) rfl (by decide +kernel) (by decide +kernel) (by norm_num)
    (by norm_num [q, Nat.factorial]) fun _ _ => by omega

/-- The sum over an ideal whose nonzero elements have `b` large coefficients, from any power of the envelope. -/
theorem total_le_split {psi : Fq → ℝ} (hs : Shape psi) {s r b m : ℕ} (large : Large s r b) (r0 : 0 < r) {c δ w : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : ∀ x : Fq, r ≤ x.valMinAbs.natAbs → psi x ≤ δ * c)
    (hm : 0 < m) (hms : m * s ≤ 256) (hw : power psi m ≤ w) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psi J ≤ 1 + δ ^ b * (w + q * c ^ m) ^ s := by
  have p0 := power_nonneg hs m
  refine (Fine.total_le_large hs large r0 c0 c1 δ0 δ1 hδ hm hms hJ).trans ?_
  generalize power psi m = p at *
  gcongr

/-- A bound on one set of `s` slots under which all such sets add at most `2^-E`. -/
def levelAt (E s : ℕ) : ℝ := if s ≤ 64 then s.factorial / 256 ^ s / 2 ^ E else 1 / 2 ^ (E + 256)

theorem pow_le_levelAt {X : ℝ} {E s s₀ : ℕ} (hs : s₀ ≤ s) (h64 : s ≤ 64) (X0 : 0 ≤ X) (X1 : 256 * X ≤ 1)
    (h : (256 * X) ^ s₀ ≤ s₀.factorial / 2 ^ E) : X ^ s ≤ levelAt E s := by
  have f : (s₀.factorial : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_le hs
  rw [levelAt, if_pos h64, div_right_comm, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
  exact ((pow_le_pow_of_le_one (by positivity) X1 hs).trans h).trans (by gcongr)

theorem choose_levelAt (E s : ℕ) : Nat.choose 256 s * levelAt E s ≤ (1 / 2 ^ E : ℝ) := by
  unfold levelAt
  split_ifs
  · have c : (Nat.choose 256 s : ℝ) ≤ (256 : ℕ) ^ s / s.factorial := Nat.choose_le_pow_div s 256
    have f : (0 : ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    push_cast
    field_simp
  · have c : (Nat.choose 256 s : ℝ) ≤ 2 ^ 256 := by exact_mod_cast Nat.choose_le_two_pow 256 s
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
end ExactSeeds.Proof.Wide
