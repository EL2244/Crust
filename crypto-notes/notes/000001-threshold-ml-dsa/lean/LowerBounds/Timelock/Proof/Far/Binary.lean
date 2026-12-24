import LowerBounds.Timelock.Proof.Far.Average
/-! The binary schedule serves every delay. -/
namespace LowerBounds.Timelock.Far
open Real Finset Filter
open scoped Classical ENNReal

theorem binLead_mono (s : ℤ) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {i j : ℕ} (h : i ≤ j) : binLead s ε T i ≤ binLead s ε T j := by
  have a : (2 : ℤ) ^ i ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) h
  have b : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have c : ⌈((2 : ℝ) ^ (i + 1) - 1) / ε⌉ ≤ ⌈((2 : ℝ) ^ (j + 1) - 1) / ε⌉ :=
    Int.ceil_le_ceil (div_le_div_of_nonneg_right (by linarith) hε.le)
  exact min_le_min le_rfl (by omega)

theorem binLead_le_binD (s : ℤ) {ε : ℝ} (hε : 0 < ε) (T : ℕ) {j : ℕ} {x : ℤ} (h : (2 : ℤ) ^ j ∣ x) :
    binLead s ε T j ≤ binD s ε T x := by
  unfold binD
  split_ifs with h0
  · exact min_le_left _ _
  · have := (padicValInt_dvd_iff (p := 2) j x).1 (by exact_mod_cast h)
    exact binLead_mono s hε T (this.resolve_left h0)

theorem bin_req {ε : ℝ} (hε : 0 < ε) (T : ℕ) (y : ℤ) : (binSched 2 ε T).ServesAt ε T y := by
  intro d hd1 hdT
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = ⌊ε * d⌋ := ⟨⌊ε * d⌋₊, Int.natCast_floor_eq_floor (by positivity)⟩
  obtain ⟨j, j1, j2⟩ : ∃ j, 2 ^ j ≤ m + 1 ∧ m + 1 < 2 ^ (j + 1) :=
    ⟨Nat.log 2 (m + 1), Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have p0 : (0 : ℤ) < 2 ^ j := by positivity
  have r0 := Int.emod_nonneg (-(y + d)) p0.ne'
  have r1 := Int.emod_lt_of_pos (-(y + d)) p0
  have j1' : (2 : ℤ) ^ j ≤ m + 1 := by exact_mod_cast j1
  have hdvd : (2 : ℤ) ^ j ∣ y + d + -(y + d) % 2 ^ j := by
    rw [Int.emod_def]; exact ⟨-(-(y + d) / 2 ^ j), by ring⟩
  have hl := binLead_le_binD 2 hε T hdvd
  have hfl : ⌊ε * d⌋ ≤ ⌊ε * T⌋ := Int.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hdT) hε.le)
  have hc : (d : ℤ) < ⌈((2 : ℝ) ^ (j + 1) - 1) / ε⌉ := by
    rw [Int.lt_ceil, lt_div_iff₀ hε]
    have a := Int.lt_floor_add_one (ε * d)
    rw [← hm] at a
    have b : ((m + 2 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ 2 ^ (j + 1))
    push_cast at a b ⊢
    linarith
  have hge : d + -(y + d) % 2 ^ j ≤ binLead 2 ε T j := le_min (by omega) (by omega)
  refine ⟨⟨y + d + -(y + d) % 2 ^ j, by omega⟩, ?_, ?_, ?_⟩ <;> simp only [binSched] <;> omega

theorem bin_total {ε : ℝ} (hε : 0 < ε) (h1 : ε < 1) {T : ℕ} (hT : 1 ≤ T) (x : ℤ) : 0 < binD 2 ε T x := by
  obtain ⟨k, -, a, b⟩ := bin_req hε T (x - 1) 1 le_rfl hT
  have : ⌊ε * (1 : ℕ)⌋ = 0 := by rw [Int.floor_eq_zero_iff]; simp [hε.le, h1]
  have e : k.1 = x := by simp only [binSched] at a b; push_cast at a b this; omega
  exact e ▸ k.2

theorem ctl_short : ¬ (binSched 3 (1 / 4) 4096).ServesAt (1 / 4) 4096 0 := by
  intro h
  obtain ⟨k, hc, a, b⟩ := h 3 (by norm_num) (by norm_num)
  have f : ⌊(1 / 4 : ℝ) * (3 : ℕ)⌋ = 0 := by rw [Int.floor_eq_zero_iff]; norm_num
  simp only [binSched] at hc a b
  have e : k.1 = 3 := by rw [f] at b; push_cast at a b; omega
  have v : padicValInt 2 3 = 0 := padicValInt.eq_zero_of_not_dvd (by norm_num)
  have c : ⌈((2 : ℝ) ^ (0 + 1) - 1) / (1 / 4)⌉ = 4 := by norm_num
  have : binD 3 (1 / 4) 4096 3 ≤ 2 := by
    simp only [binD, v, binLead, c]; norm_num
  rw [e] at hc; omega

theorem bound_pos {L L0 : ℝ} (h0 : 0 < L0) (h : L0 ≤ L * log 2) : 0 < logb 2 (L / L0) - 0.0861 := by
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have hL : 0 < L := by by_contra hc; push Not at hc; nlinarith
  have t := one_sub_inv_le_log_of_pos (div_pos hL h0)
  have u : (L / L0)⁻¹ ≤ log 2 := by rw [inv_div, div_le_iff₀ hL]; linarith
  rw [sub_pos, logb, lt_div_iff₀ ln2_pos]
  nlinarith

def flat (H : ℕ) (hH : 1 ≤ H) : Sched ℤ := ⟨id, fun x => x - H, fun x => by simp only [id]; omega⟩

theorem ctl_noR {ε : ℝ} (hε : 0 < ε) {T H : ℕ} (hH : 1 ≤ H) (hL : len ε H ≤ len ε T * log 2) :
    (∀ y, (flat H hH).ServesAt ε H y) ∧
    ¬ ENNReal.ofReal ((logb 2 (len ε T / len ε H) - 0.0861) / ε) ≤ liminf ((flat H hH).avg H) atTop := by
  constructor
  · intro y d _ h2
    have : 0 ≤ ⌊ε * d⌋ := Int.floor_nonneg.2 (by positivity)
    exact ⟨y + d, by simp only [flat]; omega, le_rfl, by simp only [flat, id]; omega⟩
  · have z : ∀ y, (flat H hH).far H y = 0 := fun y => by
      have : {k | y + H < (flat H hH).view k ∧ (flat H hH).made k ≤ y} = ∅ := by
        ext k; simp only [flat, id, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
      simp [Sched.far, this]
    have e : (flat H hH).avg H = fun _ => 0 := by funext Y; simp [Sched.avg, z]
    rw [e, liminf_const, not_le, ENNReal.ofReal_pos]
    exact div_pos (bound_pos (by linarith [len_gt hε H]) hL) hε

def perfect : ℕ → Tr | 0 => .leaf | n + 1 => .node (perfect n) (perfect n)

theorem perfect_size (n : ℕ) : (perfect n).size = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [perfect, Tr.size, ih]; ring

theorem perfect_low (L0 : ℝ) (n : ℕ) (h : 2 ^ n ≤ L0) : (perfect n).cost L0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have p : (0 : ℝ) < 2 ^ n := by positivity
    rw [pow_succ] at h
    simp only [perfect, Tr.cost, perfect_size, ih (by linarith)]
    push_cast
    rw [max_eq_right (by linarith)]; ring

theorem perfect_cost (a k : ℕ) : (perfect (a + k)).cost (2 ^ a) = 2 ^ (a + k) * ((k : ℝ) - 1) + 2 ^ a := by
  induction k with
  | zero => rw [perfect_low _ _ (by simp)]; simp
  | succ k ih =>
    have p : (2 : ℝ) ^ a ≤ 2 ^ (a + k) := pow_le_pow_right₀ (by norm_num) (by omega)
    have q : (0 : ℝ) < 2 ^ (a + k) := by positivity
    rw [← add_assoc]
    simp only [perfect, Tr.cost, perfect_size, ih]
    push_cast
    rw [max_eq_left (by linarith), pow_succ]; ring

theorem tree_tight (a k : ℕ) : g (2 ^ a) (perfect (a + k)).size = (perfect (a + k)).cost (2 ^ a) := by
  have p : (2 : ℝ) ^ a ≤ 2 ^ (a + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2 : ℝ) ^ (a + k) / (2 * 2 ^ a) = 2 ^ k / 2 := by rw [pow_add]; field_simp
  rw [perfect_cost, perfect_size]
  push_cast
  simp only [g, gk, if_pos p, e]
  rw [logb_div (by positivity) (by norm_num), logb_pow, logb_self_eq_one (by norm_num)]; ring

theorem ctl_tree {k : ℝ} (h0 : 0 < k) (h2 : k < 2) (a : ℕ) :
    (perfect (a + 1)).cost (2 ^ a) < gk k (2 ^ a) (perfect (a + 1)).size := by
  have p : (2 : ℝ) ^ a ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2 : ℝ) ^ (a + 1) / (k * 2 ^ a) = 2 / k := by rw [pow_add]; field_simp
  have l : 0 < logb 2 (2 / k) := logb_pos (by norm_num) (by rw [lt_div_iff₀ h0]; linarith)
  rw [perfect_cost, perfect_size]
  push_cast
  simp only [gk, if_pos p, e]
  have : 0 < (2 : ℝ) ^ (a + 1) * logb 2 (2 / k) := by positivity
  linarith

theorem ctl_195 : ¬ TreeLemma 1.95 := fun h =>
  absurd (h (2 ^ 3) (by norm_num) (perfect (3 + 1))) (not_le.2 (ctl_tree (by norm_num) (by norm_num) 3))

end LowerBounds.Timelock.Far
