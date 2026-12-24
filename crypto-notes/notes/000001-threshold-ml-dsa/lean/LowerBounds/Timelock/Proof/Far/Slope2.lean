import LowerBounds.Timelock.Proof.Far.Slope1
/-! The sharper slope on an interval of views. -/
namespace LowerBounds.Timelock.Far
open Real Finset Filter
open scoped Classical ENNReal Topology

variable {K : Type*} (S : Sched K)

theorem lead_sharp {ε : ℝ} {T : ℕ} (hε : 0 < ε) (hR : S.Serves ε T) {a b x : ℤ} (ha : (cap ε T : ℤ) ≤ a) (hax : a < x)
    (hxb : x < b) (hmin : ∀ z, a < z → z < b → x - S.ld (cap ε T) x ≤ z - S.ld (cap ε T) z) :
    x - a + T - 1 ≤ S.ld (cap ε T) x ∨ (b - a - 1 : ℝ) ≤ ε * (S.ld (cap ε T) x - (x - a) + 2) := by
  by_cases hT : x - a + T - 1 ≤ S.ld (cap ε T) x
  · exact Or.inl hT
  right
  have hM : S.ld (cap ε T) x ≤ cap ε T := Nat.findGreatest_le _
  set D := S.ld (cap ε T) x with hD
  have h1 := hmin (a + 1) (by omega) (by omega)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = D - (x - a) + 2 := ⟨(D - (x - a) + 2).toNat, by omega⟩
  have hdT : d ≤ T := by omega
  obtain ⟨k, hc, hlo, hhi⟩ := hR (x - D - 1) (by omega) d (by omega) hdT
  have hfl : ⌊ε * d⌋ ≤ (⌊ε * T⌋₊ : ℤ) := by
    rw [Int.natCast_floor_eq_floor (by positivity)]
    exact Int.floor_le_floor (mul_le_mul_of_nonneg_left (by exact_mod_cast hdT) hε.le)
  have hb : b ≤ S.view k := by
    by_contra hlt
    have h2 := hmin (S.view k) (by omega) (by omega)
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = S.view k - (x - D - 1) := ⟨(S.view k - (x - D - 1)).toNat, by omega⟩
    have h3 : j ≤ S.ld (cap ε T) (S.view k) := S.le_ld (by simp only [cap]; omega) ⟨k, rfl, by omega⟩
    omega
  have h4 : ((b - a - 1 : ℤ) : ℝ) ≤ (⌊ε * d⌋ : ℤ) := by exact_mod_cast (by omega : b - a - 1 ≤ ⌊ε * d⌋)
  have h5 := Int.floor_le (ε * d)
  have h6 : (d : ℝ) = D - (x - a) + 2 := by exact_mod_cast hd
  push_cast at h4
  rw [← h6]; linarith

theorem interval_sharp {ε θ M : ℝ} {T H : ℕ} (hε : 0 < ε) (hH : H < T) (hR : S.Serves ε T) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hM : (1 - θ) * M = len ε H + ε) (G : ℕ) : ∀ a b : ℤ, (cap ε T : ℤ) ≤ a → b - a = G → 1 ≤ G →
      ((G : ℝ) ≤ len ε T → θ * ε * kstar ε * (G * (log G - log M)) ≤
        log 2 * (ε * ∑ v ∈ Ioo a b, ((S.ld (cap ε T) v - H : ℕ) : ℝ))) ∧
      θ * ε * kstar ε * (log ((len ε T - len ε H) * log 2 / (θ * ε * kstar ε)) - log M + 1) * G
        - (len ε T - len ε H) * log 2 ≤ log 2 * (ε * ∑ v ∈ Ioo a b, ((S.ld (cap ε T) v - H : ℕ) : ℝ)) := by
  have l0 := len_gt hε H
  have l2 := ln2_pos
  have hHT : (H : ℝ) + 1 ≤ T := by exact_mod_cast hH
  have lc : 0 < len ε T - len ε H := by simp only [len]; nlinarith
  have hk : 0 < kstar ε := lt_of_lt_of_le (by positivity) (inv_le_kstar hε)
  have M1 : 1 < M := by by_contra hc; push Not at hc; nlinarith
  set A := θ * ε * kstar ε with hA
  have A0 : 0 < A := by positivity
  induction G using Nat.strong_induction_on with
  | _ G ih =>
  intro a b ha hG h1
  have hpos : (0 : ℝ) < G := by exact_mod_cast h1
  have S0 : 0 ≤ log 2 * (ε * ∑ v ∈ Ioo a b, ((S.ld (cap ε T) v - H : ℕ) : ℝ)) := by positivity
  have hr : A * (log ((len ε T - len ε H) * log 2 / A) - log M + 1) * G - (len ε T - len ε H) * log 2 ≤
      A * (G * (log G - log M)) := by
    have t := mul_le_mul_of_nonneg_left (tangent (x := (len ε T - len ε H) * log 2 / A) (by positivity) hpos) A0.le
    rw [mul_sub, mul_div_cancel₀ _ A0.ne'] at t
    linarith
  by_cases hsm : (G : ℝ) ≤ M
  · have : A * (G * (log G - log M)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos A0.le (mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [log_le_log hpos hsm]))
    exact ⟨fun _ => this.trans S0, hr.trans (this.trans S0)⟩
  push Not at hsm
  have two : 1 < G := by exact_mod_cast M1.trans hsm
  obtain ⟨x, hx, hmin⟩ := exists_min_image (Ioo a b) (fun z => z - (S.ld (cap ε T) z : ℤ))
    ⟨a + 1, by simp only [mem_Ioo]; omega⟩
  rw [mem_Ioo] at hx
  have hl := lead_sharp S hε hR ha hx.1 hx.2 fun z h1 h2 => hmin z (mem_Ioo.2 ⟨h1, h2⟩)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, x - a = p := ⟨(x - a).toNat, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, b - x = q := ⟨(b - x).toNat, by omega⟩
  have i1 := ih p (by omega) a x ha hp (by omega)
  have i2 := ih q (by omega) x b (by omega) hq (by omega)
  have e : (G : ℝ) = p + q := by exact_mod_cast (by omega : G = p + q)
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set w : ℝ := ((S.ld (cap ε T) x - H : ℕ) : ℝ) with hw
  have wD : (S.ld (cap ε T) x : ℝ) ≤ w + H := by
    rw [hw]; exact_mod_cast (by omega : S.ld (cap ε T) x ≤ (S.ld (cap ε T) x - H) + H)
  have hl' : ε * (p + T - 1 - H) ≤ ε * w ∨ G - 1 - 2 * ε + ε * p - ε * H ≤ ε * w := by
    rcases hl with h | h
    · have : (p : ℝ) + T - 1 ≤ S.ld (cap ε T) x := by exact_mod_cast (by omega : (p : ℤ) + T - 1 ≤ S.ld (cap ε T) x)
      exact Or.inl (mul_le_mul_of_nonneg_left (by linarith) hε.le)
    · have e1 : (b : ℝ) - a = G := by exact_mod_cast hG
      have e2 : (x : ℝ) - a = p := by exact_mod_cast hp
      rw [e1, e2] at h
      right; linarith [mul_le_mul_of_nonneg_left wD hε.le]
  have ep : ε * 1 ≤ ε * p := mul_le_mul_of_nonneg_left p1 hε.le
  rw [sum_split _ hx.1 hx.2, mul_add, mul_add, mul_add, mul_add]
  have small : (G : ℝ) ≤ len ε T → A * (G * (log G - log M)) ≤
      log 2 * (ε * ∑ v ∈ Ioo a x, ((S.ld (cap ε T) v - H : ℕ) : ℝ)) + log 2 * (ε * w) +
      log 2 * (ε * ∑ v ∈ Ioo x b, ((S.ld (cap ε T) v - H : ℕ) : ℝ)) := by
    intro hs
    have s := mul_le_mul_of_nonneg_left (kstar_split hε (by linarith : (0 : ℝ) < p) q0) hθ.le
    rw [← e] at s
    have u : G + ε * p - (len ε H + ε) ≤ ε * w := by
      simp only [len] at hs ⊢
      rcases hl' with h | h <;> linarith
    have v : θ * (G + ε * p) ≤ ε * w := by
      have : (1 - θ) * M ≤ (1 - θ) * (G + ε * p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have v2 := mul_le_mul_of_nonneg_left v l2.le
    have j1 := i1.1 (by linarith)
    have j2 := i2.1 (by linarith)
    have id : A * (G * (log G - log M)) = θ * (ε * kstar ε * (G * log G - p * log p - q * log q)) +
        A * (p * (log p - log M)) + A * (q * (log q - log M)) := by rw [hA, e]; ring
    rw [id]; linarith
  refine ⟨small, ?_⟩
  by_cases hs : (G : ℝ) ≤ len ε T
  · exact hr.trans (small hs)
  · have u : len ε T - len ε H ≤ ε * w := by
      simp only [len] at hs ⊢
      rcases hl' with h | h <;> linarith
    have u2 := mul_le_mul_of_nonneg_left u l2.le
    rw [e, mul_add]
    linarith [i1.2, i2.2]

end LowerBounds.Timelock.Far
