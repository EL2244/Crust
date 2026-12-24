import ExactSeeds.Filter.Proof.Chernoff
import ExactSeeds.Filter.Proof.Coefficient
import ExactSeeds.Proof.OneBoxes
import Common.Tools.Encoding
/-! # A random function is typical -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common Function ExactSeeds.Proof
open scoped BigOperators ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall

/-- The first 48 bytes of an answer. -/
def cut (o : Out) : Seed := fun i => o (i.castLE (by norm_num))
theorem take_eq (o : Out) : take 48 o = List.ofFn (cut o) := by
  rw [take, ← Fin.ofFn_take_eq_take_ofFn (by norm_num)]; rfl
theorem expect_of_mean {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α → β}
    (h : ∀ G : β → ℝ≥0∞, mean (unif α) (fun a => G (f a)) = mean (unif β) G) (G : β → ℝ) : 𝔼 a, G (f a) = 𝔼 b, G b := by
  obtain ⟨m, hm⟩ := (Set.finite_range G).bddBelow
  have p (b) : 0 ≤ G b - m := sub_nonneg.2 (hm ⟨b, rfl⟩)
  have := h fun b => .ofReal (G b - m)
  rw [mean_ofReal _ fun a => p (f a), mean_ofReal _ p,
    ENNReal.ofReal_eq_ofReal_iff (expect_nonneg fun a _ => p _) (expect_nonneg fun a _ => p _), expect_sub_distrib, expect_sub_distrib,
    expect_const univ_nonempty, expect_const univ_nonempty] at this
  exact sub_left_injective this
theorem expect_cut (G : Seed → ℝ) : 𝔼 o, G (cut o) = 𝔼 a, G a :=
  expect_of_mean (fun G => mean_unif_comp (f := Fin.castLE (by norm_num : 48 ≤ 256)) (Fin.castLE_injective _) G) G

/-- On a uniform answer, a bounded function of the challenge has nearly its mean over the set of challenges. -/
theorem expect_ball (g : Chal → ℝ) {b : ℝ} (hb : 𝔼 c ∈ Ball, g c ≤ b) (h0 : ∀ o, 0 ≤ g (sampleInBall o))
    (hM : ∀ o, g (sampleInBall o) ≤ 2 ^ 103 * b) (hB : ∀ c ∈ Ball, 0 ≤ g c) : 𝔼 o, g (sampleInBall o) ≤ 1.0001 * b := by
  have b0 : 0 ≤ b := (expect_nonneg hB).trans hb
  have n0 : (#Ball : ℝ≥0∞) ≠ 0 := by exact_mod_cast Ball_nonempty.card_pos.ne'
  have good : mean (unif Out) (fun o => ind (Challenge.Suffices o) * .ofReal (g (sampleInBall o))) ≤ .ofReal b := by
    have e (o : Out) : ind (Challenge.Suffices o) * .ofReal (g (sampleInBall o)) =
        ∑ c ∈ Ball, ind (Challenge.Suffices o ∧ sampleInBall o = c) * ENNReal.ofReal (g c) := by
      by_cases h : Challenge.Suffices o
      · rw [sum_eq_single (sampleInBall o) (fun c _ n => by rw [ind_neg fun k => n k.2.symm, zero_mul]) fun n => absurd h.mem n,
          ind_pos h, ind_pos ⟨h, rfl⟩]
      · simp only [ind_neg h, ind_neg fun k : Challenge.Suffices o ∧ _ => h k.1, zero_mul, sum_const_zero]
    simp only [e, mean_sum, mean_mul_const]
    refine (sum_le_sum (g := fun c => (#Ball : ℝ≥0∞)⁻¹ * .ofReal (g c)) fun c hc => mul_le_mul_left ?_ _).trans ?_
    · rw [ENNReal.le_inv_iff_mul_le, mass_suffices hc]; exact mean_ind_le_one _ _
    · rw [← mul_sum, ← ENNReal.ofReal_sum_of_nonneg hB, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Ball_nonempty.card_pos),
        ← ENNReal.ofReal_mul (by positivity), ← div_eq_inv_mul, ← expect_eq_sum_div_card]
      exact ENNReal.ofReal_le_ofReal hb
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← mean_ofReal _ h0]
  refine (mean_mono _ (g' := fun o => ind (Challenge.Suffices o) * .ofReal (g (sampleInBall o)) + ind (¬ Challenge.Suffices o) * .ofReal (2 ^ 103 * b))
    fun o _ => ?_).trans ?_
  · by_cases h : Challenge.Suffices o
    · rw [ind_pos h, one_mul]; exact le_self_add
    · rw [ind_pos h, one_mul]; exact le_add_left (ENNReal.ofReal_le_ofReal (hM o))
  · rw [mean_add, mean_mul_const]
    refine (add_le_add good (mul_le_mul_left runs_out _)).trans ?_
    rw [show (1 / 2 ^ 400 : ℝ≥0∞) = .ofReal (1 / 2 ^ 400) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add b0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (1 / 2 ^ 400 * 2 ^ 103 : ℝ) ≤ 0.0001 := by
      rw [show (2 : ℝ) ^ 400 = 2 ^ 200 * 2 ^ 200 by rw [← pow_add]]; norm_num
    rw [← mul_assoc]; nlinarith

/-- The keys with short coefficients. -/
def shortKeys : Finset Pair := One.boxSet 5 (-4) 8 ×ˢ One.boxSet 6 (-4) 8
theorem card_shortKeys : #shortKeys ≤ 2 ^ 9000 := by
  simp only [shortKeys, One.boxSet, card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  decide +kernel
theorem abs_of_size {n : ℕ} {v : Fin n → ℤ} (h : size v ≤ 4) (i) : |v i| ≤ 4 := by
  have := (le_sup (f := fun i => (v i).natAbs) (mem_univ i)).trans h
  rw [← Int.natCast_natAbs]; omega
theorem size_of_abs {n : ℕ} {v : Fin n → ℤ} (h : ∀ i, |v i| ≤ 4) : size v ≤ 4 :=
  Finset.sup_le fun i _ => by have := h i; rw [← Int.natCast_natAbs] at this; omega
theorem passes_short {ρ : Row} {s : Pair} (h : ρ.Passes s) : size s.1 ≤ 4 ∧ size s.2 ≤ 4 :=
  ⟨size_of_abs fun i => by simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using (h.1 (finProdFinEquiv.symm i).1).1 (finProdFinEquiv.symm i).2, h.2.1⟩
theorem mem_box {n : ℕ} {v : Vec n ℤ} (h : size v ≤ 4) : v ∈ One.boxSet n (-4) 8 :=
  One.mem_boxSet.2 fun i => by have := abs_le.1 (abs_of_size h i); push_cast; omega
attribute [local irreducible] One.boxSet in
theorem passes_mem {ρ : Row} {s : Pair} (h : ρ.Passes s) : s ∈ shortKeys := by
  rw [shortKeys, mem_product]; exact ⟨mem_box (passes_short h).1, mem_box (passes_short h).2⟩
attribute [local irreducible] shortKeys

theorem XW_nonneg {σ : Slots} (h : σ.delta < 1) (ρ : Row) (s : Pair) (c : Chal) : 0 ≤ XW σ ρ s c := by
  unfold XW; split_ifs
  · exact div_nonneg (Int.cast_nonneg (sum_nonneg fun _ _ => x_nonneg _ _)) (by linarith)
  · exact le_rfl
theorem XY_nonneg {σ : Slots} (h : σ.delta < 1) (ρ : Row) (s : Pair) (c : Chal) : 0 ≤ XY σ ρ s c :=
  div_nonneg (Int.cast_nonneg (sum_nonneg fun _ _ => x_nonneg _ _)) (by linarith)
/-- Each challenge of full weight is an answer of SampleInBall. -/
theorem ball_reached {c : Chal} (hc : c ∈ Ball) : ∃ o, sampleInBall o = c := by
  by_contra n
  have := mass_suffices hc
  rw [(mean_ind_eq_zero _ _).2 fun o _ k => n ⟨o, k.2⟩, zero_mul] at this
  have r := runs_out
  have s := mean_ind_add_not (unif Out) Challenge.Suffices
  rw [← this, zero_add] at s
  rw [s, ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul] at r
  exact absurd r (not_le.2 (one_lt_pow₀ ENNReal.one_lt_two (by norm_num)))

theorem exp_le_inv_pow (n : ℕ) : ENNReal.ofReal (Real.exp (-n)) ≤ (2 ^ n)⁻¹ := by
  rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ENNReal.inv_le_inv, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
    ← Real.exp_one_pow]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ zero_le_two (by linarith [Real.exp_one_gt_d9]) n)
theorem final_size {N : ℕ} (h : 10000 ≤ N) : (2 : ℝ≥0∞) * (2 ^ 9000 * ((2 ^ (8 * N))⁻¹ + 2 ^ 512 * (2 ^ (8 * N))⁻¹)) ≤ (2 ^ N)⁻¹ := by
  have a : (2 ^ (8 * N) : ℝ≥0∞)⁻¹ + 2 ^ 512 * (2 ^ (8 * N))⁻¹ ≤ 2 ^ 513 * (2 ^ (8 * N))⁻¹ := by
    rw [pow_succ 2 512, mul_two, add_mul]
    exact add_le_add_left (le_mul_of_one_le_left zero_le (one_le_pow₀ (ENNReal.one_lt_two.le))) _
  refine (mul_le_mul_right (mul_le_mul_right a _) _).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add, ENNReal.le_inv_iff_mul_le, mul_right_comm, ← pow_add, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact pow_le_pow_right₀ one_le_two (by omega))

/-- One of the two means passes its figure with a tiny chance. -/
theorem one_mean (ρ : Row) (g : Pair → Chal → ℝ) {b : ℝ} (hb : ∀ s, ρ.Passes s → 𝔼 c ∈ Ball, g s c ≤ b / 1.01)
    (h0 : ∀ s, ρ.Passes s → ∀ o, 0 ≤ g s (sampleInBall o)) (hM : ∀ s, ρ.Passes s → ∀ o, g s (sampleInBall o) ≤ 2 ^ 103 * (b / 1.01)) :
    mean (unif (Seed ⊕ Dig × Tops → Out)) (fun T => ind (∃ s, ρ.Passes s ∧ ∃ m : Dig,
      b < 𝔼 a : Tops, g s (sampleInBall (T (.inl (cut (T (.inr (m, a))))))))) ≤
      2 ^ 9000 * ((2 ^ (8 * 2 ^ 260))⁻¹ + 2 ^ 512 * (2 ^ (8 * 2 ^ 260))⁻¹) := by
  have b0 (s) (h : ρ.Passes s) : 0 ≤ b / 1.01 := le_of_mul_le_mul_left (by rw [mul_zero]; exact (h0 s h 0).trans (hM s h 0))
    (show (0 : ℝ) < 2 ^ 103 by positivity)
  have t := two_stages (B := Dig) (C := Tops) cut expect_cut {s ∈ shortKeys | ρ.Passes s} (fun s o => g s (sampleInBall o)) (b := 1.0001 * (b / 1.01))
    (fun s hs => h0 s (mem_filter.1 hs).2) (fun s hs o => (hM s (mem_filter.1 hs).2 o).trans (by
      have := b0 s (mem_filter.1 hs).2; nlinarith))
    fun s hs => expect_ball (g s) (hb s (mem_filter.1 hs).2) (h0 s (mem_filter.1 hs).2) (hM s (mem_filter.1 hs).2) fun c hc => by
      obtain ⟨o, rfl⟩ := ball_reached hc; exact h0 s (mem_filter.1 hs).2 o
  refine ((mean_mono _ fun T _ => ind_mono fun ⟨s, hs, m, hm⟩ => ⟨s, mem_filter.2 ⟨passes_mem hs, hs⟩, m, lt_of_le_of_lt (by
    have := b0 s hs; have e : b = 1.01 * (b / 1.01) := by field_simp
    generalize b / 1.01 = z at *; linarith) hm⟩).trans t).trans ?_
  have e (n k : ℕ) (h : 8 * 2 ^ 260 * 2 ^ 121 ≤ k) : ENNReal.ofReal (Real.exp (-(k / 2 ^ 121))) ≤ (2 ^ (8 * 2 ^ 260))⁻¹ := by
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_))) (exp_le_inv_pow _)
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast h
  refine mul_le_mul' ?_ (add_le_add (e 0 _ ?_) (mul_le_mul' card_Dig.le (e 0 _ ?_)))
  · exact_mod_cast (card_filter_le _ _).trans card_shortKeys
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide +kernel
  · have : Fintype.card Tops = 16 ^ 1536 := by exact_mod_cast card_tops
    rw [this]; decide +kernel

theorem randomTypical : RandomTypical := fun σ ρ Λ δ' D H₀ hδ room h1 h2 => by
  let j : Seed ⊕ Dig × Tops → D := Sum.elim (fun c => ⟨_, h1 c⟩) fun z => ⟨_, h2 z.1 z.2⟩
  have inj : Injective j := by
    have len (c : Seed) (z : Dig × Tops) : List.ofFn c ≠ List.ofFn z.1 ++ w1Encode z.2 := fun e => by
      have := congrArg List.length e
      simp only [List.length_ofFn, List.length_append] at this; omega
    rintro (c | z) (c' | z') e <;> have e := congrArg Subtype.val e
    · exact congrArg _ (List.ofFn_injective e)
    · exact absurd e (len _ _)
    · exact absurd e.symm (len _ _)
    · obtain ⟨a, b⟩ := List.append_inj e (by simp only [List.length_ofFn])
      exact congrArg _ (Prod.ext (List.ofFn_injective a) (w1Encode_injective b))
  have ch (T : D → Out) (m : Dig) (a : Tops) : challenge (fun y => if h : y ∈ D then T ⟨y, h⟩ else H₀ y) (List.ofFn m) a =
      sampleInBall ((T ∘ j) (.inl (cut ((T ∘ j) (.inr (m, a)))))) := by
    simp only [challenge, dif_pos (h2 m a), take_eq, dif_pos (h1 _)]; rfl
  have a := one_mean ρ (Phi σ ρ) (fun s h => (room s h).1) (fun s h o => ((room s h).2.2 o).1) fun s h o => ((room s h).2.2 o).2.1
  have b := one_mean ρ (fun s c => XW σ ρ s c + XY σ ρ s c) (fun s h => (room s h).2.1)
    (fun s _ o => add_nonneg (XW_nonneg hδ _ _ _) (XY_nonneg hδ _ _ _)) fun s h o => ((room s h).2.2 o).2.2
  rw [← mean_unif_comp inj] at a b
  rw [← mean_ind]
  refine le_trans ?_ (((add_le_add a b).trans_eq (two_mul _).symm).trans (final_size (by decide +kernel)))
  refine le_trans (mean_mono _ fun T _ => ind_mono fun h => ?_) (mean_ind_or_le _ _ _)
  simp only [Typical, ch, not_forall, not_and_or, not_le] at h
  obtain ⟨s, hs, m, h | h⟩ := h
  exacts [.inl ⟨s, hs, m, h⟩, .inr ⟨s, hs, m, h⟩]
end ExactSeeds.Filter.Proof
