import LowerBounds.Reject.Gauss.Proof.Numbers
/-! # From the curve to the weights, for any widths

In logarithms the hard pairs form a convex region, and so do the pairs whose shift is shorter than `b₀`. A line
separates the two. Its normal gives the weights of the two blocks, and the slopes of the curve keep them moderate. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open Real Finset

theorem slope_bounds (i : Fin 6) :
    4 * (log (curve i.castSucc).2 - log (curve i.succ).2) ≤ 7 * (log (curve i.succ).1 - log (curve i.castSucc).1) ∧
    5 * (log (curve i.succ).1 - log (curve i.castSucc).1) ≤ 6 * (log (curve i.castSucc).2 - log (curve i.succ).2) := by
  have key : ∀ a b a' b' : ℝ, 0 < a → 0 < b → 0 < a' → 0 < b' → (b / b') ^ 4 ≤ (a' / a) ^ 7 →
      (a' / a) ^ 5 ≤ (b / b') ^ 6 → 4 * (log b - log b') ≤ 7 * (log a' - log a) ∧
        5 * (log a' - log a) ≤ 6 * (log b - log b') := fun a b a' b' ha hb ha' hb' h1 h2 => by
    have e1 := log_le_of_pow (by positivity) h1
    have e2 := log_le_of_pow (by positivity) h2
    rw [log_div hb.ne' hb'.ne', log_div ha'.ne' ha.ne'] at e1 e2
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  fin_cases i
  · exact key 1 11.2 1.41 6.3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key 1.41 6.3 2 3.7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key 2 3.7 2.58 2.57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key 2.58 2.57 4 1.63 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key 4 1.63 8 0.83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key 8 0.83 16 0.455 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The hard pairs, in logarithms. -/
def hardLog : Set (ℝ × ℝ) := {p | Hard (exp p.1) (exp p.2)}

theorem convex_hardLog : Convex ℝ hardLog := by
  intro p hp q hq a b ha hb hab i
  have h1 := hp i
  have h2 := hq i
  simp only [log_exp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2 ⊢
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

theorem ray_left {p : ℝ × ℝ} (hp : p ∈ hardLog) {t : ℝ} (ht : 0 ≤ t) : p + t • ((-4, 7) : ℝ × ℝ) ∈ hardLog := fun i => by
  have h1 := hp i
  simp only [log_exp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left (slope_bounds i).1 ht]

theorem ray_right {p : ℝ × ℝ} (hp : p ∈ hardLog) {t : ℝ} (ht : 0 ≤ t) : p + t • ((6, -5) : ℝ × ℝ) ∈ hardLog := fun i => by
  have h1 := hp i
  simp only [log_exp, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left (slope_bounds i).2 ht]

theorem exists_weights {A₁ A₂ b : ℝ} (h₁ : 0 < A₁) (h₂ : 0 < A₂) (hb : 0 < b) {p₀ : ℝ × ℝ} (h₀ : p₀ ∈ hardLog)
    (h : ∀ p ∈ hardLog, b ≤ A₁ * exp (2 * p.2) + A₂ * exp (2 * p.1)) :
    ∃ W₁ W₂ : ℝ, 0 < W₁ ∧ 0 < W₂ ∧ W₁ + W₂ = 1 ∧ W₁ ≤ 0.55 ∧ W₂ ≤ 0.66 ∧
      ∀ p ∈ hardLog, log b ≤ W₁ * (log (A₁ / W₁) + 2 * p.2) + W₂ * (log (A₂ / W₂) + 2 * p.1) := by
  let s : Set (ℝ × ℝ) := {p | A₁ * exp (2 * p.2) + A₂ * exp (2 * p.1) < b}
  have hs : Convex ℝ s := by
    intro p hp q hq a c ha hc hac
    have e1 := convexOn_exp.2 (Set.mem_univ (2 * p.2)) (Set.mem_univ (2 * q.2)) ha hc hac
    have e2 := convexOn_exp.2 (Set.mem_univ (2 * p.1)) (Set.mem_univ (2 * q.1)) ha hc hac
    have e3 := (convex_Iio b) (show _ ∈ Set.Iio b from hp) (show _ ∈ Set.Iio b from hq) ha hc hac
    simp only [s, Set.mem_ofPred_eq, Set.mem_Iio, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at e1 e2 e3 ⊢
    rw [show 2 * (a * p.2 + c * q.2) = a * (2 * p.2) + c * (2 * q.2) by ring,
      show 2 * (a * p.1 + c * q.1) = a * (2 * p.1) + c * (2 * q.1) by ring]
    nlinarith [mul_le_mul_of_nonneg_left e1 h₁.le, mul_le_mul_of_nonneg_left e2 h₂.le]
  obtain ⟨f, u, hfs, hft⟩ := geometric_hahn_banach_open hs (isOpen_lt (by fun_prop) continuous_const) convex_hardLog
    (Set.disjoint_left.2 fun p hp hp' => (h p hp').not_gt hp)
  set α := f (1, 0)
  set β := f (0, 1)
  have hf : ∀ p : ℝ × ℝ, f p = α * p.1 + β * p.2 := fun p => by
    rw [show p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_add, map_smul, map_smul]
    simp [mul_comm, α, β]
  have ray : ∀ v : ℝ × ℝ, (∀ t : ℝ, 0 ≤ t → p₀ + t • v ∈ hardLog) → 0 ≤ f v := fun v hv => by
    by_contra hn
    have hn := not_le.1 hn
    have h0 := hft _ h₀
    have := hft _ (hv ((f p₀ - u + 1) / -f v) (div_nonneg (by linarith) (by linarith)))
    rw [map_add, map_smul, smul_eq_mul, div_neg, neg_mul, div_mul_cancel₀ _ hn.ne] at this
    linarith
  have r1 := ray _ fun t ht => ray_left h₀ ht
  have r2 := ray _ fun t ht => ray_right h₀ ht
  rw [hf] at r1 r2
  simp only at r1 r2
  have mem : ∀ W₁ W₂ δ : ℝ, 0 < W₁ → 0 < W₂ → W₁ + W₂ = 1 → 0 < δ →
      ((log b - δ - log (A₂ / W₂)) / 2, (log b - δ - log (A₁ / W₁)) / 2) ∈ s := fun W₁ W₂ δ w₁ w₂ w hδ => by
    simp only [s, Set.mem_ofPred_eq, mul_div_cancel₀ _ (two_ne_zero' ℝ), exp_sub, exp_log hb,
      exp_log (div_pos h₁ w₁), exp_log (div_pos h₂ w₂)]
    have : 1 < exp δ := one_lt_exp_iff.2 hδ
    rw [show A₁ * (b / exp δ / (A₁ / W₁)) + A₂ * (b / exp δ / (A₂ / W₂)) = b / exp δ * (W₁ + W₂) by field_simp, w,
      mul_one]
    exact div_lt_self hb this
  have hβ : 0 < β := by
    refine lt_of_le_of_ne (by linarith) fun h0 => ?_
    have hα : α = 0 := by linarith
    have e1 := hfs _ (mem (1 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) one_pos)
    have e2 := hft _ h₀
    rw [hf, hα, ← h0] at e1 e2
    linarith
  have hα : 0 < α := by linarith
  have hS : 0 < α + β := by linarith
  have hw : β / (α + β) + α / (α + β) = 1 := by field_simp; ring
  refine ⟨β / (α + β), α / (α + β), by positivity, by positivity, hw, by rw [div_le_iff₀ hS]; linarith,
    by rw [div_le_iff₀ hS]; linarith, fun p hp => le_of_forall_pos_le_add fun δ hδ => ?_⟩
  have e1 := (hfs _ (mem _ _ δ (by positivity) (by positivity) hw hδ)).trans_le (hft p hp)
  rw [hf, hf] at e1
  simp only at e1
  generalize log (A₁ / (β / (α + β))) = l₁ at *
  generalize log (A₂ / (α / (α + β))) = l₂ at *
  rw [← sub_le_iff_le_add, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hS]
  linarith

theorem anyWidths_holds : AnyWidths := by
  intro T D M σ₁ σ₂ b₀ ht h hc hw hh hb hk hlo hhi
  have hT : 0 < T := Nat.pos_of_ne_zero fun h0 => by subst h0; norm_num at hlo
  have hb0 : b₀ ≠ 0 := by rintro rfl; norm_num at hlo
  have s₁ : 0 < σ₁ := by simpa [hw] using h.1 0
  have s₂ : 0 < σ₂ := by simpa [hw] using h.1 5
  have hp : ∀ j, ((1 / 6 * ∑ r with 5 ≤ r.val, log (M.spread j r), 1 / 5 * ∑ r with r.val < 5, log (M.spread j r)) :
      ℝ × ℝ) ∈ hardLog := fun j => by
    have := hh.2 j
    rw [rpow_def_of_pos (prod_pos fun r _ => hh.1 j r), rpow_def_of_pos (prod_pos fun r _ => hh.1 j r),
      log_prod fun r _ => (hh.1 j r).ne', log_prod fun r _ => (hh.1 j r).ne', mul_comm, mul_comm _ (1 / 5 : ℝ)] at this
    exact this
  obtain ⟨W₁, W₂, w₁, w₂, ws, u₁, u₂, hW⟩ := exists_weights (A₁ := 49 * 1280 / σ₁ ^ 2) (A₂ := 49 * 1536 / σ₂ ^ 2)
    (by positivity) (by positivity) (sq_pos_of_ne_zero hb0) (hp ⟨0, hT⟩) fun p hp => by
      refine (hb _ _ (exp_pos _) (exp_pos _) hp).trans (le_of_eq ?_)
      rw [mul_comm 2 p.2, mul_comm 2 p.1, exp_mul, exp_mul, rpow_two, rpow_two]; ring
  let w : Fin 11 → ℝ := fun r => if r.val < 5 then W₁ / 5 else W₂ / 6
  have c₁ : #{r : Fin 11 | r.val < 5} = 5 := by decide
  have c₂ : #{r : Fin 11 | 5 ≤ r.val} = 6 := by decide
  have w0 : ∀ r, 0 < w r ∧ w r ≤ 0.11 := fun r => by
    simp only [w]; split_ifs <;> constructor <;> linarith
  refine oneConstant_holds T 11 D M b₀ w ht h hc ⟨fun r => (w0 r).1.le, ?_, fun r => by linarith [(w0 r).2]⟩
    (fun r => (w0 r).2) (fun j => ?_) hk hlo hhi
  · simp only [w, sum_ite, not_lt, sum_const, c₁, c₂, nsmul_eq_mul]; push_cast; linarith
  have hf : ∀ r, 0 < ((256 : ℕ) : ℝ) * 49 * M.spread j r ^ 2 / M.width r ^ 2 / w r := fun r => by
    have := hh.1 j r; have := h.1 r; have := (w0 r).1; positivity
  have e : ∀ r, log (((256 : ℕ) : ℝ) * 49 * M.spread j r ^ 2 / M.width r ^ 2 / w r) * w r =
      if r.val < 5 then (log (49 * 1280 / σ₁ ^ 2 / W₁) + 2 * log (M.spread j r)) * (W₁ / 5)
      else (log (49 * 1536 / σ₂ ^ 2 / W₂) + 2 * log (M.spread j r)) * (W₂ / 6) := fun r => by
    have := hh.1 j r
    simp only [w, hw]
    split_ifs <;> rw [← log_rpow this, ← log_mul (by positivity) (by positivity), rpow_two] <;> congr 2 <;>
      push_cast <;> field_simp <;> norm_num
  simp_rw [fun r => rpow_def_of_pos (hf r) (w r), e]
  rw [← exp_sum, ← exp_log (sq_pos_of_ne_zero hb0), exp_le_exp]
  refine (hW _ (hp j)).trans (le_of_eq ?_)
  simp only [sum_ite, not_lt, ← sum_mul, sum_add_distrib, sum_const, c₁, c₂, nsmul_eq_mul, ← mul_sum]
  push_cast; ring

end LowerBounds.Reject.Gauss
