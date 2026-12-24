import LowerBounds.LocalRounds.Proof.Blocks
/-! # From lines to the hull, and the count of attempts -/
noncomputable section
namespace LowerBounds.LocalRounds
open Common Finset
open scoped Classical ENNReal NNReal

theorem Prices.h_mono {O : Type} (X : Prices O) {n n' : ℕ} (l : n' ≤ n) : X.h n' ≤ X.h n :=
  sub_le_sub_left (pow_le_pow_of_le_one (sub_nonneg.2 X.p_le_one) (sub_le_self _ (chance_nonneg X.draw X.hit)) l) 1

theorem Prices.h_le_one {O : Type} (X : Prices O) (n : ℕ) : X.h n ≤ 1 :=
  sub_le_self _ (pow_nonneg (by linarith [X.p_le_one]) _)

theorem blocks_holds : ClaimBlocks := by
  intro O Ω X coins S hX hS hR hC
  set R := (X.rounds coins S).toReal
  set C := (X.cost coins S).toReal
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have line : ∀ μ J : ℝ, 0 ≤ μ → (∀ y ∈ X.points, J ≤ y.2 + μ * y.1) → J ≤ C + μ * R := fun μ J hμ h => by
    lift μ to ℝ≥0 using hμ
    have := lines_holds O Ω X coins S μ J hX hS hR h
    rwa [← ENNReal.ofReal_toReal hR, ← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul μ.coe_nonneg, ← ENNReal.ofReal_add hC0 (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  by_contra hz
  have conv : Convex ℝ {z : ℝ × ℝ | ∃ y ∈ convexHull ℝ X.points, y ≤ z} := by
    rintro z ⟨y, hy, l⟩ z' ⟨y', hy', l'⟩ a b ha hb e
    exact ⟨a • y + b • y', convex_convexHull ℝ _ hy hy' ha hb e,
      add_le_add (smul_le_smul_of_nonneg_left l ha) (smul_le_smul_of_nonneg_left l' hb)⟩
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed conv.closure isClosed_closure hz
  have lin : ∀ z : ℝ × ℝ, f z = z.1 * f (1, 0) + z.2 * f (0, 1) := fun z => by
    rw [show z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) by simp, map_add, map_smul, map_smul]; simp
  set a := f (1, 0)
  set b := f (0, 1)
  have up : ∀ y ∈ X.points, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → u < (y.1 + s) * a + (y.2 + t) * b := fun y hy s t hs ht => by
    have := h2 (y.1 + s, y.2 + t) (subset_closure ⟨y, subset_convexHull ℝ _ hy, by constructor <;> simpa⟩)
    rwa [lin] at this
  have h0 : X.point 1 0 ∈ X.points := ⟨1, 0, le_rfl, zero_le_one, rfl⟩
  have far : ∀ c w : ℝ, (∀ s, 0 ≤ s → u < w + s * c) → 0 ≤ c := fun c w h => by
    by_contra hc
    have hc := not_le.1 hc
    have h3 := h 0 le_rfl
    have := h ((w - u) / -c) (div_nonneg (by linarith) (by linarith))
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hc.ne] at this; linarith
  have ha : 0 ≤ a := far a ((X.point 1 0).1 * a + (X.point 1 0).2 * b) fun s hs => by linarith [up _ h0 s 0 hs le_rfl]
  have hb : 0 ≤ b := far b ((X.point 1 0).1 * a + (X.point 1 0).2 * b) fun s hs => by linarith [up _ h0 0 s le_rfl hs]
  rw [lin] at h1
  simp only at h1
  rcases hb.eq_or_lt with hb | hb
  · have pos : ∀ y ∈ X.points, 0 ≤ y.2 := by
      rintro _ ⟨n, n', hn, l, rfl⟩
      have := X.h_mono l
      exact div_nonneg (add_nonneg (by positivity) (mul_nonneg X.call.coe_nonneg (by linarith))) (X.h_pos hX.1 hn).le
    have gap : 0 < u - R * a := by rw [← hb] at h1; linarith
    have ht : 0 ≤ (C + 1) / (u - R * a) := by positivity
    have := line ((C + 1) / (u - R * a) * a) ((C + 1) / (u - R * a) * u) (by positivity) fun y hy => by
      have h3 := up y hy 0 0 le_rfl le_rfl
      rw [← hb] at h3
      nlinarith [pos y hy, mul_le_mul_of_nonneg_left h3.le ht]
    have e : (C + 1) / (u - R * a) * (u - R * a) = C + 1 := div_mul_cancel₀ _ gap.ne'
    nlinarith
  · have := line (a / b) (u / b) (by positivity) fun y hy => by
      have h3 := up y hy 0 0 le_rfl le_rfl
      rw [div_le_iff₀ hb, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hb.ne']; linarith
    rw [div_le_iff₀ hb, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hb.ne'] at this; linarith

/-- The tangent at the best size of a block. -/
theorem tangent {O : Type} (X : Prices O) (h0 : 0 < X.p) (h1 : X.p < 1) {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    u / -Real.log (1 - X.p) ≤ n / X.h n + (u - 1 - Real.log u) / (2 * -Real.log (1 - X.p)) * (2 / X.h n) := by
  set L := -Real.log (1 - X.p) with hL
  have hL0 : 0 < L := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
  have hh := X.h_pos h0 hn
  have e : (1 - X.p) ^ n * u = Real.exp (Real.log u - n * L) := by
    rw [hL, mul_neg, sub_neg_eq_add, Real.exp_add, Real.exp_log hu, Real.exp_nat_mul, Real.exp_log (by linarith), mul_comm]
  have := Real.add_one_le_exp (Real.log u - n * L)
  have e2 : n / X.h n + (u - 1 - Real.log u) / (2 * L) * (2 / X.h n) = (n * L + (u - 1 - Real.log u)) / X.h n / L := by
    field_simp
  rw [e2, div_le_div_iff_of_pos_right hL0, le_div_iff₀ hh, Prices.h]; nlinarith

theorem from_line {C Rd : ℝ≥0∞} {μ : ℝ≥0} {J R y : ℝ} (hR : 0 ≤ R) (h : .ofReal J ≤ C + μ * Rd) (l : Rd ≤ .ofReal R)
    (e : y = J - μ * R) : .ofReal y ≤ C := by
  rw [e, ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right, ENNReal.ofReal_mul μ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact h.trans (by gcongr)

theorem least_eq {x L : ℝ} (hx : 2 < x) (hL : L ≠ 0) :
    least x / L = x / (x - 2) / L - (x / (x - 2) - 1 - Real.log (x / (x - 2))) / (2 * L) * x := by
  have : x - 2 ≠ 0 := by linarith
  unfold least; generalize Real.log (x / (x - 2)) = l; field_simp; ring

theorem log_between {y lo hi : ℝ} (hy : 0 < y) (h0 : 0 ≤ lo) (h1 : lo ≤ 3) (h2 : 0 ≤ hi)
    (hlo : (∑ m ∈ range 8, (lo / 3) ^ m / m.factorial + (lo / 3) ^ 8 * (8 + 1) / ((8 : ℕ).factorial * 8)) ^ 3 ≤ y)
    (hhi : y ≤ ∑ m ∈ range 14, hi ^ m / m.factorial) : lo ≤ Real.log y ∧ Real.log y ≤ hi := by
  refine ⟨(Real.le_log_iff_exp_le hy).2 (le_trans ?_ hlo), (Real.log_le_iff_le_exp hy).2 (hhi.trans (Real.sum_le_exp_of_nonneg h2 _))⟩
  rw [show lo = (3 : ℕ) * (lo / 3) by push_cast; ring, Real.exp_nat_mul, show (3 : ℕ) * (lo / 3) / 3 = lo / 3 by push_cast; ring]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by
    simpa using Real.exp_bound' (x := lo / 3) (by positivity) (by linarith) (n := 8) (by norm_num)) 3

theorem least_near {x y lo hi v : ℝ} (e : x / (x - 2) = y) (h : lo ≤ Real.log y ∧ Real.log y ≤ hi) (hx : 0 ≤ x)
    (h1 : v - 0.005 ≤ x / 2 * lo) (h2 : x / 2 * hi ≤ v + 0.005) : |least x - v| ≤ 0.005 := by
  rw [least, e, abs_le]; constructor <;> nlinarith [h.1, h.2]

theorem attempts_holds : ClaimAttempts := by
  refine ⟨fun O Ω X coins S R h0 h1 ha hc he hS hR => ?_, ?_, ?_⟩
  · have hL : 0 < -Real.log (1 - X.p) := neg_pos.2 (Real.log_neg (by linarith) (by linarith))
    have hfin : X.rounds coins S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
    have hμ : ∀ {u : ℝ}, 0 < u → 0 ≤ (u - 1 - Real.log u) / (2 * -Real.log (1 - X.p)) := fun hu =>
      div_nonneg (by linarith [Real.log_le_sub_one_of_pos hu]) (by positivity)
    refine ⟨fun h2 => ?_, fun h3 hno => ?_⟩
    · have hu : 0 < R / (R - 2) := div_pos (by linarith) (by linarith)
      have hm : X.meanEager = 0 := by simp [Prices.meanEager, he]
      obtain ⟨μ, eμ⟩ := CanLift.prf (β := ℝ≥0) _ (hμ hu)
      refine from_line (by linarith) (lines_holds O Ω X coins S μ (R / (R - 2) / -Real.log (1 - X.p))
        ⟨h0, fun o _ => by simp [hc], by simp [hm]⟩ hS hfin ?_) hR (by rw [eμ]; exact least_eq h2 hL.ne')
      rintro _ ⟨n, n', hn, l, rfl⟩
      refine (tangent X h0 h1 hu hn).trans ?_
      have := X.h_mono l
      have := X.h_pos h0 hn
      simp only [Prices.point, ha, hc, hm, ← eμ]
      gcongr
      · simp
      · linarith
    · have hu : 0 < (R - 1) / (R - 1 - 2) := div_pos (by linarith) (by linarith)
      obtain ⟨μ, eμ⟩ := CanLift.prf (β := ℝ≥0) _ (hμ hu)
      obtain ⟨J, eJ⟩ : ∃ J : ℝ≥0, (J : ℝ) = (R - 1) / (R - 1 - 2) / -Real.log (1 - X.p) + μ := ⟨⟨_, by positivity⟩, rfl⟩
      set X' : Prices O := { X with eager := fun _ => J }
      have st : ∀ ω r, X'.state (S ω) r = X.state (S ω) r := fun ω r => by
        induction r with
        | zero => rfl
        | succ r ih => rw [Prices.state, Prices.state, ih]; rfl
      have er : X'.rounds coins S = X.rounds coins S := by simp only [Prices.rounds, st]
      have ec : X'.cost coins S = X.cost coins S := by simp only [Prices.cost, st, Prices.spent, hno, sum_empty]; rfl
      have hm : X'.meanEager = J := mean_const X.draw (J : ℝ≥0∞)
      have := lines_holds O Ω X' coins S μ J ⟨h0, fun o _ => by simp [X', hc], by simp [hm]⟩ hS (er ▸ hfin) (by
        rintro _ ⟨n, n', hn, l, rfl⟩
        have hh : 0 < X.h n := X.h_pos h0 hn
        have h5 := X.h_mono l
        simp only [Prices.point, hm, show X'.h = X.h from rfl, show X'.attempt = 1 from ha, show X'.call = 0 from hc]
        rcases n'.eq_zero_or_pos with rfl | hn'
        · have := tangent X h0 h1 hu hn
          have e : (2 + X.h n - X.h 0) / X.h n = 2 / X.h n + 1 := by
            rw [show X.h 0 = 0 by simp [Prices.h], sub_zero, add_div, div_self hh.ne']
          rw [← eμ] at this
          rw [e, eJ]; simp at this ⊢; linarith
        · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg μ.coe_nonneg (div_nonneg (by linarith) hh.le)))
          rw [le_div_iff₀ hh]
          have h6 : (1 : ℝ) ≤ n' := by exact_mod_cast hn'
          have h7 := X.h_le_one n
          simp only [NNReal.coe_one, NNReal.coe_zero, ENNReal.coe_toReal]
          nlinarith [J.coe_nonneg, Nat.cast_nonneg (α := ℝ) n])
      rw [er, ec] at this
      refine from_line (by linarith) this hR ((least_eq (by linarith) hL.ne').trans ?_)
      rw [eJ, ← eμ]; ring
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨least_near (y := 11) (lo := 2.3955) (hi := 2.4) ?_ (log_between ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_,
      least_near (y := 5) (lo := 1.605) (hi := 1.611) ?_ (log_between ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_,
      least_near (y := 3) (lo := 1.097) (hi := 1.1) ?_ (log_between ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_,
      least_near (y := 2) (lo := 0.6926) (hi := 0.695) ?_ (log_between ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_,
      least_near (y := 7 / 5) (lo := 0.336) (hi := 0.338) ?_ (log_between ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩ <;>
    norm_num [sum_range_succ, Nat.factorial]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨least_near (y := 43 / 3) (lo := 2.656) (hi := 2.665) ?_ (log_between ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_,
      least_near (y := 5) (lo := 1.605) (hi := 1.611) ?_ (log_between ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩ <;>
    norm_num [sum_range_succ, Nat.factorial]

end LowerBounds.LocalRounds
