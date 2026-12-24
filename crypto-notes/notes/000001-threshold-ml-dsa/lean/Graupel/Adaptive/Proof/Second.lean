import Graupel.Adaptive.Statement
import Common.Tools.Renyi
noncomputable section
namespace Graupel.Adaptive
open Real Finset Common
open scoped ENNReal
variable {β : Type}

theorem pow_le_second {t κ : ℝ} (t0 : 0 ≤ t) (ht : t ≤ κ) (hκ : 1 ≤ κ) :
    ∀ n : ℕ, t ^ n ≤ 1 + n * (t - 1) + n * (n - 1) / 2 * (t - 1) ^ 2 * κ ^ n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih := pow_le_second t0 ht hκ (n + 1)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have k1 : 1 ≤ κ ^ (n + 2) := one_le_pow₀ hκ
    have b0 : 0 ≤ ((n : ℝ) + 1) * n / 2 * (t - 1) ^ 2 * κ ^ (n + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left ih t0
    have h2 := mul_le_mul_of_nonneg_right ht b0
    have h3 := mul_le_mul_of_nonneg_left k1 (by positivity : 0 ≤ ((n : ℝ) + 1) * (t - 1) ^ 2)
    push_cast at h1 ⊢
    rw [pow_succ t (n + 1), pow_succ κ (n + 1)] at *
    nlinarith

theorem one_le_second {κ : ℝ} (hκ : 1 ≤ κ) {n : ℕ} (hn : 2 ≤ n) : 1 ≤ second n κ := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h : 0 ≤ (n : ℝ) - 1 := by linarith
  exact le_add_of_nonneg_right (by positivity)

theorem renyi_le_second {p p' : PMF β} {κ : ℝ} (hκ : 1 ≤ κ) (h : RatioLe (.ofReal κ) p p') (h' : RatioLe (.ofReal κ) p' p)
    {n : ℕ} (hn : 2 ≤ n) : renyi n p p' ≤ .ofReal (second n κ) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have n1 : 0 ≤ (n : ℝ) - 1 := by linarith
  set C := (n : ℝ) * (n - 1) / 2 * (κ - 1) ^ 2 * κ ^ n with hC
  have C0 : 0 ≤ C := by positivity
  have point (x : β) : p x ^ (n : ℝ) / p' x ^ ((n : ℝ) - 1) + n * p' x ≤ n * p x + .ofReal (1 + C) * p' x := by
    by_cases z : p' x = 0
    · have : p x = 0 := nonpos_iff_eq_zero.1 ((h x).trans (by rw [z, mul_zero]))
      simp [z, this, show n ≠ 0 by omega]
    have a := h.apply_toReal_le (by linarith) x
    have b := h'.apply_toReal_le (by linarith) x
    obtain ⟨P, P0, eP⟩ : ∃ P : ℝ, 0 ≤ P ∧ p x = .ofReal P := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (p.apply_ne_top x)).symm⟩
    obtain ⟨Q, Q0, eQ⟩ : ∃ Q : ℝ, 0 < Q ∧ p' x = .ofReal Q :=
      ⟨_, ENNReal.toReal_pos z (p'.apply_ne_top x), (ENNReal.ofReal_toReal (p'.apply_ne_top x)).symm⟩
    rw [eP, eQ, ENNReal.toReal_ofReal P0, ENNReal.toReal_ofReal Q0.le] at a b
    rw [eP, eQ, ENNReal.ofReal_rpow_of_nonneg P0 (by linarith), ENNReal.ofReal_rpow_of_pos Q0,
      ← ENNReal.ofReal_div_of_pos (rpow_pos_of_pos Q0 _), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨t, rfl⟩ : ∃ t, P = t * Q := ⟨P / Q, by field_simp⟩
    have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left P0 Q0
    have t1 : t ≤ κ := le_of_mul_le_mul_right a Q0
    have t2 : 1 ≤ κ * t := le_of_mul_le_mul_right (by nlinarith) Q0
    have t3 : (t - 1) ^ 2 ≤ (κ - 1) ^ 2 := by
      refine sq_le_sq' ?_ (by linarith)
      by_contra hc
      nlinarith [not_le.1 hc, sq_nonneg (κ - 1)]
    have e : (t * Q) ^ (n : ℝ) / Q ^ ((n : ℝ) - 1) = t ^ n * Q := by
      rw [mul_rpow t0 Q0.le, rpow_sub Q0, rpow_one, rpow_natCast t]
      have := (rpow_pos_of_pos Q0 n).ne'
      field_simp
    have f := pow_le_second t0 t1 hκ n
    have g : (n : ℝ) * (n - 1) / 2 * (t - 1) ^ 2 * κ ^ n ≤ C := by rw [hC]; gcongr
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right (f.trans (add_le_add_right g _)) Q0.le]
  have s := ENNReal.tsum_le_tsum point
  rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    p.tsum_coe, p'.tsum_coe, mul_one, mul_one, add_comm (n : ℝ≥0∞)] at s
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top n)).1 s

/-- A measure of distance that multiplies along steps. -/
structure Apart (D : ∀ {β : Type}, PMF β → PMF β → ℝ≥0∞) : Prop where
  self : ∀ {β : Type} (p : PMF β), D p p = 1
  bind : ∀ {β γ : Type} (p p' : PMF β) {f f' : β → PMF γ} {r : ℝ≥0∞}, (∀ b ∈ p.support, D (f b) (f' b) ≤ r) →
    D (p.bind f) (p'.bind f') ≤ D p p' * r
variable {D : ∀ {β : Type}, PMF β → PMF β → ℝ≥0∞} {γ : Type}
theorem Apart.map (h : Apart D) (p p' : PMF β) (f : β → γ) : D (p.map f) (p'.map f) ≤ D p p' :=
  (h.bind p p' (f := pure ∘ f) (f' := pure ∘ f) (r := 1) fun _ _ => (h.self _).le).trans_eq (mul_one _)
theorem Apart.right (h : Apart D) (p : PMF β) {f f' : β → PMF γ} {r : ℝ≥0∞} (l : ∀ b ∈ p.support, D (f b) (f' b) ≤ r) :
    D (p.bind f) (p.bind f') ≤ r := by simpa [h.self] using h.bind p p l
theorem apart_renyi {a : ℝ} (ha : 1 < a) : Apart (renyi a) := ⟨renyi_self ha, renyi_bind_le_mul ha⟩

/-- The least ratio that bounds the masses both ways. -/
def both (p p' : PMF β) : ℝ≥0∞ := sInf {k | RatioLe k p p' ∧ RatioLe k p' p}
theorem both_le {p p' : PMF β} {k : ℝ≥0∞} (h : RatioLe k p p') (h' : RatioLe k p' p) : both p p' ≤ k := sInf_le ⟨h, h'⟩
theorem of_both {p p' : PMF β} {k : ℝ≥0∞} (h : both p p' ≤ k) (hk : k ≠ ⊤) : RatioLe k p p' ∧ RatioLe k p' p := by
  have key {q q' : PMF β} (s : ∀ l, RatioLe l p p' ∧ RatioLe l p' p → RatioLe l q q') : RatioLe k q q' := fun x => by
    obtain ⟨l, hl, -⟩ := sInf_lt_iff.1 (h.trans_lt (lt_top_iff_ne_top.2 hk))
    by_cases z : q' x = 0
    · exact (s l hl x).trans (by simp [z])
    exact (ENNReal.div_le_iff z (q'.apply_ne_top x)).1 ((le_sInf fun l hl =>
      (ENNReal.div_le_iff z (q'.apply_ne_top x)).2 (s l hl x)).trans h)
  exact ⟨key fun _ => And.left, key fun _ => And.right⟩
theorem one_le_both (p p' : PMF β) : 1 ≤ both p p' := le_sInf fun _ h => h.1.one_le
theorem apart_both : Apart both := ⟨fun p => (both_le (.refl p) (.refl p)).antisymm (one_le_both p p), fun p p' f f' r h => by
  obtain ⟨b, hb⟩ := p.support_nonempty
  have r1 := (one_le_both _ _).trans (h b hb)
  by_cases t : both p p' * r = ⊤
  · simp [t]
  have t1 : both p p' ≠ ⊤ := fun e => t (by rw [e, ENNReal.top_mul (zero_lt_one.trans_le r1).ne'])
  have t2 : r ≠ ⊤ := fun e => t (by rw [e, ENNReal.mul_top (zero_lt_one.trans_le (one_le_both p p')).ne'])
  have a := of_both le_rfl t1
  exact both_le (a.1.bind fun b hb => (of_both (h b hb) t2).1)
    (a.2.bind fun b hb => (of_both (h b (a.2.support_subset hb)) t2).2)⟩

end Graupel.Adaptive
