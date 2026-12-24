import Graupel.Proof.RangeStep
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset Function
open Common (each mean ind mean_mono mean_le mean_comm ind_le_one)
open scoped ENNReal
variable {Q n : ℕ}

def step (f : ZMod Q → ℝ≥0∞) (v x : ZMod Q) : ℝ≥0∞ := mean weight fun r => f (x + r * v)
def smooth (f : ZMod Q → ℝ≥0∞) (w : Fin n → ZMod Q) (x : ZMod Q) : ℝ≥0∞ := mean (weights n) fun rho => f (inner rho w + x)
theorem smooth_skip (f : ZMod Q → ℝ≥0∞) (w : Fin (n + 1) → ZMod Q) (x : ZMod Q) :
    smooth f w x = mean weight fun r => smooth f (fun k => w k.succ) (x + r * w 0) := by
  simp only [smooth, weights, mean_each_succ, inner_cons]
  congr 1; funext r; congr 1; funext rho; congr 1; ring
theorem smooth_take (f : ZMod Q → ℝ≥0∞) (w : Fin (n + 1) → ZMod Q) (x : ZMod Q) :
    smooth f w x = smooth (step f (w 0)) (fun k => w k.succ) x := by
  rw [smooth_skip]
  simp only [smooth, step]
  rw [mean_comm]
  congr 1; funext rho; congr 1; funext r; congr 1; ring

def State (L : ℕ) (f : ZMod Q → ℝ≥0∞) : Prop :=
  1 ≤ L ∧ L ≤ 64 ∧ (∀ x, f x ≤ bound L) ∧ ∀ x, f x ≠ 0 → Under (L ^ 2 * 2 ^ 93) ((L : ZMod Q) * x)

theorem State.step_le (hQ : 2 ^ 115 ≤ Q) {L d : ℕ} {f : ZMod Q → ℝ≥0∞} (h : State L f) {v : ZMod Q} (hd : Least v d)
    (x : ZMod Q) : step f v x ≤ bound L * (((255 / (d / Nat.gcd d L) + 1 : ℕ) : ℝ≥0∞) / 256) := by
  have : NeZero Q := ⟨by intro h0; rw [h0] at hQ; norm_num at hQ⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine weight_class _ _ _ (fun _ => h3 _) fun a b ha hb => ?_
  obtain ⟨e, he, hex⟩ := under_iff.1 (h4 _ ha)
  obtain ⟨e', he', hex'⟩ := under_iff.1 (h4 _ hb)
  have hL : ((L ^ 2 * 2 ^ 93 : ℕ) : ℤ) ≤ 2 ^ 105 := by
    have : L ^ 2 ≤ 64 ^ 2 := Nat.pow_le_pow_left h2 2
    have : L ^ 2 * 2 ^ 93 ≤ 2 ^ 105 := by omega
    exact_mod_cast this
  have hab : |(a.val : ℤ) - b.val| ≤ 256 := by have := a.isLt; have := b.isLt; rw [abs_le]; omega
  have hdvd : (d : ℤ) ∣ L * ((a.val : ℤ) - b.val) := by
    refine hd.dvd hQ ?_ (under_iff.2 ⟨e - e', ?_, ?_⟩)
    · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg L)]
      exact (mul_le_mul (by exact_mod_cast h2) hab (abs_nonneg _) (by norm_num : (0 : ℤ) ≤ 64)).trans (by norm_num)
    · refine lt_of_le_of_lt (abs_sub _ _) ?_
      push_cast at hL he he' ⊢; linarith
    · rw [Int.cast_sub, hex, hex']; push_cast; ring
  have hg : 0 < Nat.gcd d L := Nat.gcd_pos_of_pos_right _ h1
  have hc : Nat.Coprime (d / Nat.gcd d L) (L / Nat.gcd d L) := Nat.coprime_div_gcd_div_gcd hg
  have e1 : (d : ℤ) = Nat.gcd d L * (d / Nat.gcd d L : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left d L)).symm
  have e2 : (L : ℤ) = Nat.gcd d L * (L / Nat.gcd d L : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right d L)).symm
  generalize d / Nat.gcd d L = m at *
  generalize L / Nat.gcd d L = c at *
  rw [e1, e2, mul_assoc] at hdvd
  exact Int.dvd_of_dvd_mul_right_of_gcd_one (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hg.ne') hdvd) (by simpa using hc)

theorem State.step_under [NeZero Q] {L d m c : ℕ} {f : ZMod Q → ℝ≥0∞} (h : State L f) {v : ZMod Q} (hd : Least v d)
    (hm : 2 ≤ m) (hc : c ≤ L) (e0 : L * m = c * d) (x : ZMod Q) (hx : step f v x ≠ 0) :
    Under ((L * m) ^ 2 * 2 ^ 93) (((L * m : ℕ) : ZMod Q) * x) := by
  obtain ⟨r, hr, hfr⟩ : ∃ r ∈ weight.support, f (x + r * v) ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hx (le_antisymm (mean_le _ fun r hr => (hn r hr).le) zero_le)
  obtain ⟨e, he, hex⟩ := under_iff.1 (h.2.2.2 _ hfr)
  obtain ⟨e', he', hex'⟩ := under_iff.1 hd.2.2.1
  refine under_iff.2 ⟨m * e - r * c * e', ?_, ?_⟩
  · have hr' : |r| ≤ 128 := by have := weight_range hr; rw [abs_le]; omega
    have b1 : |(m : ℤ) * e| < m * (L ^ 2 * 2 ^ 93) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg m)]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast he) (by omega)
    have b2 : |r * c * e'| ≤ 128 * L * 2 ^ 86 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
      exact mul_le_mul (mul_le_mul hr' (by exact_mod_cast hc) (by positivity) (by norm_num)) (by exact_mod_cast he'.le)
        (abs_nonneg _) (by positivity)
    have b3 : m * L ^ 2 + L ≤ (L * m) ^ 2 := by
      have := h.1
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      nlinarith [Nat.zero_le (L ^ 2 * k), Nat.zero_le (L ^ 2 * k ^ 2), Nat.le_self_pow two_ne_zero L]
    have b4 : (m : ℤ) * L ^ 2 + L ≤ (L * m) ^ 2 := by exact_mod_cast b3
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    push_cast; linarith
  · have : ((L : ZMod Q) * m) = c * d := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod Q) e0
    push_cast
    rw [hex, hex']; linear_combination (r * v) * this

theorem chain (hQ : 2 ^ 115 ≤ Q) : ∀ (n : ℕ) (w : Fin n → ZMod Q) (d : Fin n → ℕ), (∀ k, Least (w k) (d k)) →
    ∀ L f, State L f → (∃ L', L ∣ L' ∧ 1 ≤ L' ∧ L' ≤ 64 ∧ ∀ k, d k ∣ L') ∨ ∀ x, smooth f w x ≤ 65 / 4096
  | 0, _, _, _, L, _, h => .inl ⟨L, dvd_rfl, h.1, h.2.1, fun k => k.elim0⟩
  | n + 1, w, d, hd, L, f, h => by
    have : NeZero Q := ⟨by intro h0; rw [h0] at hQ; norm_num at hQ⟩
    have ih := chain hQ n (fun k => w k.succ) (fun k => d k.succ) fun k => hd k.succ
    by_cases hdiv : d 0 ∣ L
    · rcases ih L f h with ⟨L', a, b, c, e⟩ | hs
      · exact .inl ⟨L', a, b, c, Fin.cases (hdiv.trans a) e⟩
      · exact .inr fun x => by rw [smooth_skip]; exact mean_le _ fun _ _ => hs _
    · have hg : 0 < Nat.gcd (d 0) L := Nat.gcd_pos_of_pos_right _ h.1
      have e1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (d 0) L)
      have e2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right (d 0) L)
      have hs := h.step_le hQ (hd 0)
      have hcL : L / Nat.gcd (d 0) L ≤ L := Nat.div_le_self _ _
      have hmd : d 0 / Nat.gcd (d 0) L ≤ 255 := (Nat.div_le_self _ _).trans (hd 0).2.1
      generalize d 0 / Nat.gcd (d 0) L = m at *
      generalize L / Nat.gcd (d 0) L = c at *
      generalize Nat.gcd (d 0) L = g at *
      have hm : 2 ≤ m := by
        have := (hd 0).1
        rcases m with _ | _ | m
        · omega
        · exact absurd ⟨c, by rw [← e1, zero_add, mul_one, e2]⟩ hdiv
        · omega
      have e0 : L * m = c * d 0 := by rw [← e1, ← e2]; ring
      have hb := bound_step h.2.1 hm hmd
      split_ifs at hb with hLm
      · rcases ih (L * m) (step f (w 0)) ⟨Nat.mul_pos h.1 (by omega), hLm, fun x => (hs x).trans hb,
          h.step_under (hd 0) hm hcL e0⟩ with ⟨L', a, b, c', e⟩ | hs'
        · exact .inl ⟨L', (dvd_mul_right L m).trans a, b, c', Fin.cases ((e0 ▸ dvd_mul_left (d 0) c).trans a) e⟩
        · exact .inr fun x => by rw [smooth_take]; exact hs' x
      · exact .inr fun x => by rw [smooth_take]; exact mean_le _ fun _ _ => (hs _).trans hb

theorem rangeAt_sharp : RangeAt 64 (65 / 4096) := by
  intro Q hQ n w beta
  have : NeZero Q := ⟨by intro h0; rw [h0] at hQ; norm_num at hQ⟩
  by_cases hall : ∀ k, ∃ d : ℕ, 1 ≤ d ∧ d ≤ 255 ∧ Under (2 ^ 86) ((d : ZMod Q) * w k)
  · have hd : ∀ k, Least (w k) (Nat.find (hall k)) := fun k =>
      have hs := Nat.find_spec (hall k)
      ⟨hs.1, hs.2.1, hs.2.2, fun g h1 h2 h3 => Nat.find_min (hall k) h2 ⟨h1, by omega, h3⟩⟩
    rcases chain hQ n w _ hd 1 (fun x => ind (Under (2 ^ 85) x)) ⟨le_rfl, by norm_num,
      fun x => by rw [bound_one]; exact ind_le_one _, fun x hx => by
        have : Under (2 ^ 85) x := by by_contra hn; exact hx (if_neg hn)
        rw [Nat.cast_one, one_mul]; exact lt_trans this (by norm_num)⟩ with ⟨L, -, h1, h2, h3⟩ | hs
    · refine .inl ⟨L, h1, h2, fun k => ?_⟩
      obtain ⟨c, hc⟩ := h3 k
      obtain ⟨e, he, hex⟩ := under_iff.1 (hd k).2.2.1
      have hc' : c ≤ 64 := by have := (hd k).1; nlinarith
      refine under_iff.2 ⟨c * e, ?_, by rw [Int.cast_mul, hex, hc]; push_cast; ring⟩
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg c)]
      have : (c : ℤ) * |e| ≤ 64 * |e| := mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (abs_nonneg _)
      push_cast at he ⊢; linarith
    · exact .inr (by rw [chance_eq]; exact hs beta)
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    refine .inr ((one_place w k (Under (2 ^ 85)) beta fun x a b hab ha hb => ?_).trans ?_)
    · obtain ⟨e, he, hex⟩ := under_iff.1 ha
      obtain ⟨e', he', hex'⟩ := under_iff.1 hb
      by_contra hne
      refine hk (a - b).natAbs (by omega) (by rw [abs_lt] at hab; omega) (under_iff.2 ⟨(a - b).sign * (e - e'), ?_, ?_⟩)
      · rw [abs_mul, Int.abs_sign_of_ne_zero (sub_ne_zero.2 hne), one_mul]
        refine lt_of_le_of_lt (abs_sub _ _) ?_
        push_cast at he he' ⊢; linarith
      · rw [← Int.cast_natCast, Int.natCast_natAbs, ← Int.sign_mul_self_eq_abs]
        push_cast; rw [hex, hex']; ring
    · rw [show (1 / 256 : ℝ≥0∞) = 16 / 4096 by
        rw [show (4096 : ℝ≥0∞) = 16 * 256 by norm_num, ← ENNReal.mul_div_mul_left 1 256 (c := 16) (by simp) (by simp), mul_one]]
      exact ENNReal.div_le_div_right (by norm_num) _

end Graupel.Reshare.Range
