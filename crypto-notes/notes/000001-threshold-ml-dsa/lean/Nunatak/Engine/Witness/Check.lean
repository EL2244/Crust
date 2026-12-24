import Nunatak.Engine.Proof.Check.Changed
/-! # Witnesses for the check

At the first four rows of Table C2 of specs/nunatak.md the plan is the table's, the plan's nodes are nodes, a proof reads at most 160 draws and sends
no more values a level than the engine's 128, and over a field of `2^256` elements the soundness bound is below `2^-247`. That holds for any
lane whose degrees sum to at most 510. A control: over the field of `2^17 - 1` elements, with one false relation in each
lane, the honest algorithm passes with chance at most `1/131071 + 32/65535`, below 1, while a true relation always
passes. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function Common
open scoped ENNReal

/-! ## The plan at the table's sizes -/

theorem least_eq (e m L : ℕ) (h1 : 1 ≤ L) (h2 : m ≤ L ^ (e + 1)) (h3 : L = 1 ∨ (L - 1) ^ (e + 1) < m) :
    least e m = L := by
  unfold least
  apply le_antisymm (Nat.sInf_le (show L ∈ {L' | 1 ≤ L' ∧ m ≤ L' ^ (e + 1)} from ⟨h1, h2⟩))
  apply le_csInf (show Set.Nonempty {L' | 1 ≤ L' ∧ m ≤ L' ^ (e + 1)} from ⟨L, h1, h2⟩)
  rintro b ⟨hb1, hb2⟩
  by_contra hlt
  push_neg at hlt
  rcases h3 with h | h
  · omega
  · have : b ^ (e + 1) ≤ (L - 1) ^ (e + 1) := Nat.pow_le_pow_left (by omega) _
    omega

theorem before_one (ns : ℕ) : before ns 1 = max ns 1 := rfl

/-- The sizes `L₂, …, L₅` that Algorithm C1 picks, from the sizes `m` that it meets. -/
theorem plan_of (ns m₁ m₂ m₃ m₄ L₁ L₂ L₃ L₄ : ℕ) (h1 : max ns 1 = m₁) (hL₁ : least 3 m₁ = L₁)
    (h2 : (m₁ + L₁ - 1) / L₁ = m₂) (hL₂ : least 2 m₂ = L₂) (h3 : (m₂ + L₂ - 1) / L₂ = m₃) (hL₃ : least 1 m₃ = L₃)
    (h4 : (m₃ + L₃ - 1) / L₃ = m₄) (hL₄ : least 0 m₄ = L₄) :
    width ns 1 = L₁ ∧ width ns 2 = L₂ ∧ width ns 3 = L₃ ∧ width ns 4 = L₄ := by
  have b1 : before ns 1 = m₁ := by rw [before_one, h1]
  have w1 : width ns 1 = L₁ := by rw [width, b1]; exact hL₁
  have b2 : before ns 2 = m₂ := by rw [show (2 : ℕ) = 1 + 1 from rfl, before_succ _ _ (by norm_num), b1, w1, h2]
  have w2 : width ns 2 = L₂ := by rw [width, b2]; exact hL₂
  have b3 : before ns 3 = m₃ := by rw [show (3 : ℕ) = 2 + 1 from rfl, before_succ _ _ (by norm_num), b2, w2, h3]
  have w3 : width ns 3 = L₃ := by rw [width, b3]; exact hL₃
  have b4 : before ns 4 = m₄ := by rw [show (4 : ℕ) = 3 + 1 from rfl, before_succ _ _ (by norm_num), b3, w3, h4]
  have w4 : width ns 4 = L₄ := by rw [width, b4]; exact hL₄
  exact ⟨w1, w2, w3, w4⟩

/-- Table C2 of specs/nunatak.md, 0 or 1 slots: sizes 1, 1, 1, 1. -/
theorem plan_small (ns : ℕ) (h : ns ≤ 1) :
    width ns 1 = 1 ∧ width ns 2 = 1 ∧ width ns 3 = 1 ∧ width ns 4 = 1 :=
  plan_of ns 1 1 1 1 1 1 1 1 (by omega) (least_eq _ _ _ le_rfl (by norm_num) (Or.inl rfl)) (by norm_num)
    (least_eq _ _ _ le_rfl (by norm_num) (Or.inl rfl)) (by norm_num) (least_eq _ _ _ le_rfl (by norm_num) (Or.inl rfl))
    (by norm_num) (least_eq _ _ _ le_rfl (by norm_num) (Or.inl rfl))

/-- Table C2 of specs/nunatak.md, 704 slots: sizes 6, 5, 5, 5. -/
theorem plan_704 : width 704 1 = 6 ∧ width 704 2 = 5 ∧ width 704 3 = 5 ∧ width 704 4 = 5 :=
  plan_of 704 704 118 24 5 6 5 5 5 (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num)))
    (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num))) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num))) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num)))

/-- Table C2 of specs/nunatak.md, 2,112 slots: sizes 7, 7, 7, 7. -/
theorem plan_2112 : width 2112 1 = 7 ∧ width 2112 2 = 7 ∧ width 2112 3 = 7 ∧ width 2112 4 = 7 :=
  plan_of 2112 2112 302 44 7 7 7 7 7 (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num)))
    (by norm_num) (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num))) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num))) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num)))

/-- Table C2 of specs/nunatak.md, 120,000 slots: sizes 19, 19, 19, 18. -/
theorem plan_120000 : width 120000 1 = 19 ∧ width 120000 2 = 19 ∧ width 120000 3 = 19 ∧ width 120000 4 = 18 :=
  plan_of 120000 120000 6316 333 18 19 19 19 18 (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num))) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num))) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num))) (by norm_num)
    (least_eq _ _ _ (by norm_num) (by norm_num) (Or.inr (by norm_num)))

/-! ## Degrees, draws and counts from the sizes -/

theorem deg_sum (ns : ℕ) (L₁ L₂ L₃ L₄ : ℕ) (h : width ns 1 = L₁ ∧ width ns 2 = L₂ ∧ width ns 3 = L₃ ∧ width ns 4 = L₄) :
    ∑ k ∈ range 5, deg ns k = 30 + (2 * L₁ - 2) + (2 * L₂ - 2) + (2 * L₃ - 2) + 2 * L₄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [sum_range_succ, deg, h1, h2, h3, h4]

theorem draws_of (ns : ℕ) (L₁ L₂ L₃ L₄ : ℕ) (h : width ns 1 = L₁ ∧ width ns 2 = L₂ ∧ width ns 3 = L₃ ∧ width ns 4 = L₄) :
    draws ns = 15 + (2 * L₁ - 2) + (2 * L₂ - 2) + (2 * L₃ - 2) + 1 + 2 * L₄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [draws, offset, count, h1, h2, h3, h4] <;> omega

theorem fits_of (ns : ℕ) (L₁ L₂ L₃ L₄ : ℕ) (h : width ns 1 = L₁ ∧ width ns 2 = L₂ ∧ width ns 3 = L₃ ∧ width ns 4 = L₄)
    (hb : L₁ < 2 ^ 15 ∧ L₂ < 2 ^ 15 ∧ L₃ < 2 ^ 15 ∧ L₄ < 2 ^ 15) : Fits ns := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro k hk
  simp only [mem_Icc] at hk
  obtain ⟨hk1, hk4⟩ := hk
  interval_cases k <;> simp [h1, h2, h3, h4] <;> omega

theorem fits_120000 : Fits 120000 := fits_of _ _ _ _ _ plan_120000 (by norm_num)
theorem fits_2112 : Fits 2112 := fits_of _ _ _ _ _ plan_2112 (by norm_num)
theorem fits_704 : Fits 704 := fits_of _ _ _ _ _ plan_704 (by norm_num)
theorem fits_small (ns : ℕ) (h : ns ≤ 1) : Fits ns := fits_of _ _ _ _ _ (plan_small ns h) (by norm_num)

/-- At the first four rows of Table C2 of specs/nunatak.md a proof reads at most 160 draws of `ST₁`, within the engine's 512. -/
theorem draws_rows : draws 120000 = 160 ∧ draws 2112 = 66 ∧ draws 704 = 52 ∧ ∀ ns ≤ 1, draws ns = 18 :=
  ⟨by rw [draws_of _ _ _ _ _ plan_120000], by rw [draws_of _ _ _ _ _ plan_2112], by rw [draws_of _ _ _ _ _ plan_704],
    fun ns h => by rw [draws_of _ _ _ _ _ (plan_small ns h)]⟩

theorem count_le (ns k : ℕ) (hk : k < 5) : count ns k ≤ max 15 (2 * width ns k) := by
  unfold count
  split_ifs with h0 h4
  · exact le_max_left _ _
  · subst h4; exact le_max_right _ _
  · exact (Nat.sub_le _ _).trans (le_max_right _ _)

theorem count_le_of (ns k : ℕ) (hk : k < 5) (B : ℕ) (hB : ∀ j ∈ Icc 1 4, width ns j ≤ B) :
    count ns k ≤ max 15 (2 * B) := by
  rcases (show k = 0 ∨ k ∈ Icc 1 4 by simp; omega) with e | e
  · subst e; simp [count]
  · exact (count_le ns k hk).trans (max_le_max le_rfl (by have := hB k e; omega))

theorem widths_le (ns L₁ L₂ L₃ L₄ B : ℕ) (h : width ns 1 = L₁ ∧ width ns 2 = L₂ ∧ width ns 3 = L₃ ∧ width ns 4 = L₄)
    (hb : L₁ ≤ B ∧ L₂ ≤ B ∧ L₃ ≤ B ∧ L₄ ≤ B) : ∀ j ∈ Icc 1 4, width ns j ≤ B := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro j hj
  simp only [mem_Icc] at hj
  obtain ⟨hj1, hj4⟩ := hj
  interval_cases j <;> simp [h1, h2, h3, h4] <;> omega

/-- At the first four rows of Table C2 of specs/nunatak.md a level sends no more values than the engine's 128. -/
theorem count_rows (k : ℕ) (hk : k < 5) :
    count 120000 k ≤ 128 ∧ count 2112 k ≤ 128 ∧ count 704 k ≤ 128 ∧ ∀ ns ≤ 1, count ns k ≤ 128 := by
  refine ⟨?_, ?_, ?_, fun ns h => ?_⟩
  · exact (count_le_of _ k hk 19 (widths_le _ _ _ _ _ _ plan_120000 (by norm_num))).trans (by norm_num)
  · exact (count_le_of _ k hk 19 (widths_le _ _ _ _ _ _ plan_2112 (by norm_num))).trans (by norm_num)
  · exact (count_le_of _ k hk 19 (widths_le _ _ _ _ _ _ plan_704 (by norm_num))).trans (by norm_num)
  · exact (count_le_of _ k hk 19 (widths_le _ _ _ _ _ _ (plan_small ns h) (by norm_num))).trans (by norm_num)

/-! ## The bound over a field of `2^256` elements -/

theorem div_ne_top' (a n : ℕ) (hn : n ≠ 0) : (a : ℝ≥0∞) / (n : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by exact_mod_cast hn)

/-- Over `2^256` elements, a lane whose degrees sum to at most 510 gives a bound below `2^-247`. -/
theorem bound_lt {E : Type} [Field E] [Fintype E] (hE : Fintype.card E = 2 ^ 256) (ns : ℕ)
    (hD : ∑ k ∈ range 5, deg ns k ≤ 510) : soundBound E ns < 2⁻¹ ^ 247 := by
  unfold soundBound
  rw [hE]
  have h1 : (1 : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞) ≠ ⊤ := by
    simpa using div_ne_top' 1 (2 ^ 256) (by norm_num)
  calc 1 / ((2 ^ 256 : ℕ) : ℝ≥0∞) + ((∑ k ∈ range 5, deg ns k : ℕ) : ℝ≥0∞) / ((2 ^ 256 - 2 ^ 16 : ℕ) : ℝ≥0∞)
      ≤ 1 / ((2 ^ 256 : ℕ) : ℝ≥0∞) + ((510 : ℕ) : ℝ≥0∞) / ((2 ^ 256 - 2 ^ 16 : ℕ) : ℝ≥0∞) := by
        gcongr <;> exact_mod_cast hD
    _ < 2⁻¹ ^ 247 := by
        have h2 := div_ne_top' 510 (2 ^ 256 - 2 ^ 16) (by norm_num)
        rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (by simp),
          ENNReal.toReal_add h1 h2, ENNReal.toReal_div, ENNReal.toReal_div]
        simp only [ENNReal.toReal_one, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat]
        norm_num

/-- At the first four rows of Table C2 of specs/nunatak.md, over `2^256` elements, the bound of `Sound` is below `2^-247`. -/
theorem bound_rows {E : Type} [Field E] [Fintype E] (hE : Fintype.card E = 2 ^ 256) :
    soundBound E 120000 < 2⁻¹ ^ 247 ∧ soundBound E 2112 < 2⁻¹ ^ 247 ∧ soundBound E 704 < 2⁻¹ ^ 247 ∧
      ∀ ns ≤ 1, soundBound E ns < 2⁻¹ ^ 247 :=
  ⟨bound_lt hE _ (by rw [deg_sum _ _ _ _ _ plan_120000]; norm_num),
    bound_lt hE _ (by rw [deg_sum _ _ _ _ _ plan_2112]; norm_num),
    bound_lt hE _ (by rw [deg_sum _ _ _ _ _ plan_704]; norm_num),
    fun ns h => bound_lt hE _ (by rw [deg_sum _ _ _ _ _ (plan_small ns h)]; norm_num)⟩

/-! ## A control over a small field -/

theorem prime_131071 : Nat.Prime 131071 := by norm_num

instance : Fact (Nat.Prime 131071) := ⟨prime_131071⟩

/-- The field of the control: `2^17 - 1` elements, with nodes `0, 1, …, 2^16 - 1`. -/
abbrev F₀ := ZMod 131071

/-- The nodes of the control. -/
def nd₀ : ℕ → F₀ := fun k => (k : F₀)

theorem nd₀_inj : Set.InjOn nd₀ (Set.Iio (2 ^ 16)) := by
  intro a ha b hb h
  simp only [Set.mem_Iio] at ha hb
  have := (ZMod.natCast_eq_natCast_iff' a b 131071).1 h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- The honest algorithm, run as a prover with hidden coins: its message of level `i` from the points before `i`. -/
def honest {E K : Type} [Field E] [CommRing K] (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K)
    (st₁ : ℕ → E) (pv : E) : Prover E :=
  fun i w pre => level φ nd pr u v l₁ l₂ w st₁ pv (fun k => if h : (k : ℕ) < i then pre ⟨k, h⟩ else 0) i

theorem bound_eq (E : Type) [Fintype E] (ns c d e : ℕ) (hc : Fintype.card E = c) (hd : ∑ k ∈ range 5, deg ns k = d)
    (he : c - 2 ^ 16 = e) : soundBound E ns = 1 / (c : ℝ≥0∞) + (d : ℝ≥0∞) / (e : ℝ≥0∞) := by
  rw [soundBound, hc, hd, he]

/-- **Control, a false relation.** With one relation of one product in each lane, `1 · 1 + 0 + 0 = 1 ≠ 0`, the honest
algorithm passes with chance at most `1/131071 + 32/65535`, which is below 1. -/
theorem control_false (st₁ : ℕ → F₀) (pv : F₀) :
    accepts (RingHom.id F₀) nd₀ [1] (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) st₁ pv (PMF.pure ())
      (fun _ => honest (RingHom.id F₀) nd₀ [1] (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) st₁ pv) ≤
      1 / 131071 + 32 / 65535 ∧ (1 / 131071 + 32 / 65535 : ℝ≥0∞) < 1 := by
  have hnot : ¬ Holds [1] (fun _ => (1 : F₀)) (fun _ => 1) (fun _ => 0) (fun _ => 0) := by
    intro h
    have := h 0 (by norm_num) 0 (by norm_num)
    simp at this
  have hb := sound (RingHom.id F₀) (fun _ _ h => h) nd₀ nd₀_inj (by rw [ZMod.card]; norm_num) [1]
    (fits_small 1 le_rfl) _ _ _ _ hnot st₁ pv (PMF.pure ())
    (fun _ => honest (RingHom.id F₀) nd₀ [1] (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0) st₁ pv)
  have hs : soundBound F₀ [1].sum = 1 / 131071 + 32 / 65535 := by
    rw [bound_eq F₀ [1].sum _ 32 65535 (ZMod.card _) (deg_sum _ _ _ _ _ (plan_small 1 le_rfl)) (by norm_num)]
    norm_num
  refine ⟨hb.trans hs.le, ?_⟩
  have h1 : (1 : ℝ≥0∞) / 131071 ≠ ⊤ := by simpa using div_ne_top' 1 131071 (by norm_num)
  have h2 : (32 : ℝ≥0∞) / 65535 ≠ ⊤ := by simpa using div_ne_top' 32 65535 (by norm_num)
  rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (by simp), ENNReal.toReal_add h1 h2,
    ENNReal.toReal_div, ENNReal.toReal_div]
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

/-- **Control, a true relation.** With `1 · 1 + (-1) + 0 = 0` in each lane, the honest run passes the test for all
weights, streams and points. -/
theorem control_true (w st₁ : ℕ → F₀) (pv : F₀) (pts : Fin 5 → F₀) :
    test (pair₁ (RingHom.id F₀) nd₀ [1] (fun _ => 1) (fun _ => -1) w st₁ pts)
      (pair₂ (RingHom.id F₀) nd₀ [1] (fun _ => 1) (fun _ => 0) w
        (level (RingHom.id F₀) nd₀ [1] (fun _ => 1) (fun _ => 1) (fun _ => -1) (fun _ => 0) w st₁ pv pts) pv pts) := by
  refine complete (RingHom.id F₀) nd₀ nd₀_inj [1] (fits_small 1 le_rfl) _ _ _ _ ?_ w st₁ pv pts
  intro x _ j hj
  have : j = 0 := by simpa using hj
  subst this
  simp

end Nunatak.Engine.Check
