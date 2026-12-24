import MoulinMajority.AnyDepth.Proof.Values
noncomputable section
namespace MoulinMajority.AnyDepth
open _root_.Real Finset
set_option exponentiation.threshold 6000

theorem guessed_mono {q d h n H N : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n0 : 0 ≤ n) (hH : h ≤ H) (hN : n ≤ N) :
    guessed q d h n ≤ guessed q d H N := by
  have H0 := h0.trans hH
  have N0 := n0.trans hN
  unfold guessed Mix.price; gcongr
theorem bound_mono {q d h n x H N : ℝ} (q0 : 0 ≤ q) (d0 : 0 ≤ d) (h0 : 0 ≤ h) (n0 : 0 ≤ n) (hH : h ≤ H) (hN : n ≤ N) :
    bound q d h n x ≤ bound q d H N x := by
  have g := guessed_mono q0 d0 h0 n0 hH hN
  unfold bound searched; gcongr
theorem bound_add {q d h n x y T : ℝ} (q0 : 0 ≤ q) (h0 : 0 ≤ h) (n0 : 0 ≤ n) (y0 : 0 ≤ y) (b : bound q d h n y ≤ T) :
    bound q d h n (x + y) ≤ (√x + √T) ^ 2 := by
  have g0 : 0 ≤ y + guessed q d h n := by unfold guessed Mix.price; positivity
  have s0 : 0 ≤ searched q d h n := by unfold searched; positivity
  have a : √(x + y + guessed q d h n) ≤ √x + √(y + guessed q d h n) := root_le (by positivity) (by
    nlinarith [sq_sqrt' (x := x), le_max_left x 0, sq_sqrt g0, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg (y + guessed q d h n))])
  have c : searched q d h n + √(y + guessed q d h n) ≤ √T := le_sqrt_of_sq_le b
  unfold bound
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2
theorem own_le {M : ℕ} (hM : M ≤ 2 ^ 73) : (own M : ℝ) ≤ own (2 ^ 73) := by
  have : own M ≤ own (2 ^ 73) := by unfold own; gcongr
  exact_mod_cast this

/-- The bound at the counts of the first combined claim, with y for the fixed terms. -/
theorem wide_le {q d h M : ℕ} {x y : ℝ} (hd : d ≤ 2 ^ 32) (hM : M ≤ 2 ^ 73) (y0 : 0 ≤ y) (hy : y ≤ 1 / 2 ^ 100) :
    (q ≤ 2 ^ 128 → h ≤ 2 ^ 128 → bound q d h (own M) (x + y) ≤ (√x + √(1 / 2 ^ 81)) ^ 2) ∧
    (q ≤ 2 ^ 180 → h ≤ 2 ^ 180 → bound q d h (own M) (x + y) ≤ (√x + √(1 / 2 ^ 39)) ^ 2) := by
  have d1 : (d : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hd
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ own M := Nat.cast_nonneg _
  refine ⟨fun hq hh => ?_, fun hq hh => ?_⟩
  · have q1 : (q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hq
    have h1 : (h : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hh
    refine bound_add q0 h0 n0 y0 ((bound_mono q0 d0 h0 n0 h1 (own_le hM)).trans (bound_le (D := 2 ^ 32 * 2 ^ 128) (a := 1 / 2 ^ 48) (b := 1 / 2 ^ 89)
      (c := 5 * 2 ^ 80) (e := 2 ^ 88) (f := 1 / 2 ^ 69) (g := 1 / 2 ^ 74) (r := 1 / 2 ^ 41) q0 d0 q1 (by gcongr) hy ?_ ?_)) <;> norm_num [own]
  · have q1 : (q : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
    have h1 : (h : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hh
    refine bound_add q0 h0 n0 y0 ((bound_mono q0 d0 h0 n0 h1 (own_le hM)).trans (bound_le (D := 2 ^ 32 * 2 ^ 180) (a := 1 / 2 ^ 22) (b := 1 / 2 ^ 63)
      (c := 5 * 2 ^ 106) (e := 2 ^ 92) (f := 1 / 2 ^ 64) (g := 1 / 2 ^ 48) (r := 1 / 2 ^ 36) q0 d0 q1 (by gcongr) hy ?_ ?_)) <;> norm_num [own]
theorem wide_guessed {h M : ℕ} (hh : h ≤ 2 ^ 128) (hM : M ≤ 2 ^ 73) : guessed 0 0 h (own M) ≤ 1.26 / 2 ^ 83 :=
  (guessed_mono le_rfl le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hh) (own_le hM)).trans classicalValues.2.2.1
theorem wide_kem {m H : ℕ} {a b : ℝ} (hm : m ≤ 2 ^ 39) (hH : H ≤ 2 ^ 32) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ha : a ≤ 1 / 2 ^ 174) (hb : b ≤ 1 / 2 ^ 255) :
    (m : ℝ) * H * (a + m * (H + 1) * b) ≤ 1 / 2 ^ 102 := by
  have m1 : (m : ℝ) ≤ 2 ^ 39 := by exact_mod_cast hm
  have H1 : (H : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hH
  calc _ ≤ (2 : ℝ) ^ 39 * 2 ^ 32 * (1 / 2 ^ 174 + 2 ^ 39 * (2 ^ 32 + 1) * (1 / 2 ^ 255)) := by gcongr
    _ ≤ _ := by norm_num

/-- An idempotent map has at least as many fixed points as a set on which it is injective. -/
theorem card_le_fixed {n : ℕ} {f : Fin n → Fin n} (i : ∀ j, f (f j) = f j) {s : Finset (Fin n)} (h : Set.InjOn f s) : #s ≤ #{j | f j = j} :=
  card_le_card_of_injOn f (fun j _ => by simp [i]) h
/-- In row ρ of R rows of N parties, the places with p are counted among the first N numbers. -/
theorem card_row {N R ρ : ℕ} (hρ : ρ < R) (N0 : 0 < N) (p : ℕ → Prop) [DecidablePred p] :
    #{j : Fin (N * R) | j.val / N = ρ ∧ p (j.val % N)} = #{i ∈ range N | p i} := by
  refine card_bij (fun j _ => j.val % N) (fun j hj => ?_) (fun a ha b hb e => ?_) fun i hi => ?_
  · exact mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ N0), (mem_filter.1 hj).2.2⟩
  · exact Fin.ext (by rw [← Nat.div_add_mod a.val N, ← Nat.div_add_mod b.val N, (mem_filter.1 ha).2.1, (mem_filter.1 hb).2.1]; exact congrArg _ e)
  · have hi' := mem_range.1 (mem_filter.1 hi).1
    have e : (N * ρ + i) % N = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
    refine ⟨⟨N * ρ + i, by nlinarith [Nat.mul_le_mul_left N (Nat.succ_le_of_lt hρ)]⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, e⟩
    · show (N * ρ + i) / N = ρ
      rw [Nat.mul_add_div N0, Nat.div_eq_of_lt hi', Nat.add_zero]
    · show p ((N * ρ + i) % N)
      rw [e]; exact (mem_filter.1 hi).2
theorem row_lt {N R : ℕ} (j : Fin (N * R)) : j.val / N < R := Nat.div_lt_of_lt_mul j.2
theorem row_rises {N R : ℕ} {a b : Fin (N * R)} (e : a.val / N = b.val / N) (h : a < b) : a.val % N + 1 < b.val % N + 1 := by
  have := Nat.div_add_mod a.val N; have := Nat.div_add_mod b.val N; have : a.val < b.val := h
  rw [e] at *; omega
theorem card_first {N f : ℕ} (h : f ≤ N) : #{i ∈ range N | i < f} = f := by
  rw [show ({i ∈ range N | i < f} : Finset ℕ) = range f from by ext i; simp only [mem_filter, mem_range]; omega, card_range]
end MoulinMajority.AnyDepth
