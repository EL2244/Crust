import RimeCapped.Keygen.Witness.Tables
/-! # The premises at the eight rows -/
set_option exponentiation.threshold 600
noncomputable section
namespace RimeCapped.Keygen.Wit
open Classical Finset Function Common Real
open scoped ENNReal
def toyScheme : Scheme := ⟨Key, Key, Unit, fun k => (k, k), fun _ _ _ _ => some (), fun _ _ _ _ => true⟩
def toyKem : Kem := ⟨Unit, Unit, Unit, fun _ => ((), ()), fun _ => true, fun _ _ => ((), 0), fun _ _ => 0⟩
theorem coins_countable {A B : Type} [Finite A] [Finite B] (n : ℕ) : Countable ((A → Pair) × (B → Option (Vec 6 ℤ)) × Fin (n + 1)) := inferInstance
theorem row_widths : ∀ r ∈ rows, 0 < r.X1 ∧ r.X1 ≤ 2 ^ 31 ∧ 0 < r.X2 ∧ r.X2 ≤ 2 ^ 31 ∧ r.nc ≤ 2 ^ 30 ∧ 0 < r.T := by decide
theorem width_ok {X : ℕ} (h : 0 < X) (h' : X ≤ 2 ^ 31) : (1024 * √(X / 2 ^ 20 : ℝ)) ≠ 0 ∧ (1024 * √(X / 2 ^ 20 : ℝ)) ^ 2 ≤ 2 ^ 31 := by
  have p : (0 : ℝ) < X := by exact_mod_cast h
  have p' : (X : ℝ) ≤ 2 ^ 31 := by exact_mod_cast h'
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
theorem fin_index (ρ : Row) (X : Finset Pair) : Finite (Mat × X × Places ρ.m) := inferInstance
theorem met_gen (ρ : Row) (κ : Choice) (f : Strings → Option Pair) (g : (Fin 3 → Block) → Option (Places ρ.m × Challenge))
    (cl : Close κ.piece (sure (f <$> unif Strings)) ρ.piece)
    (hg : ∀ E, share ρ E ≤ ((g <$> unif (Fin 3 → Block)).toOuterMeasure {s | ∀ y ∈ s, E y}).toReal)
    (h2 : 0 < κ.nonce) (h3 : 0 ≤ κ.finer) (h4 : 0 < κ.d0) (a5 : ρ.nc ≤ 2 ^ 30) (W : World ρ.T) (hW : W.h ∉ W.C) (hI : W.identity = toyScheme)
    (hR : W.qRun ≤ 2 ^ 256) : ∃ D : Draws ρ, D.Near κ ∧ Premises ⟨f, g⟩ W D := by
  obtain ⟨X, -, hX⟩ := RimeCapped.Wit.window (RimeCapped.Wit.exactNonce ρ) (r := .ofReal (exp (-κ.nonce)))
    (ENNReal.ofReal_lt_one.2 (exp_lt_one_iff.2 (neg_lt_zero.2 h2))) ∅
  have ne (A) : (RimeCapped.Wit.exactNonce ρ A).toOuterMeasure {x | x ∈ X} ≠ 0 := ((ENNReal.ofReal_pos.2 (exp_pos _)).trans_le (hX A)).ne'
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / κ.d0)
  have hn : 1 ≤ (n + 1) * κ.d0 := by rw [div_le_iff₀ h4] at hn; nlinarith
  generalize hp : g <$> unif (Fin 3 → Block) = pr at hg
  generalize hq : f <$> unif Strings = pc at cl
  refine ⟨{ RimeCapped.Wit.windowed ρ pr X n with piece := pc }, ⟨cl, fun A _ => ?_, fun A _ y hy I => ?_, ?_, hg⟩, ⟨hq, hp, a5, ?_, hW, ?_, hR⟩⟩
  · exact (RimeCapped.Wit.windowed_nonce (pr := pr) (X := X) (n := n) A).symm ▸ RimeCapped.Wit.close_given h2.le (hX A)
  · have hy : y ∈ (given (RimeCapped.Wit.exactNonce ρ A) (· ∈ X)).support := RimeCapped.Wit.windowed_nonce (pr := pr) (X := X) (n := n) A ▸ hy
    exact (RimeCapped.Wit.windowed_finer (pr := pr) (n := n) A (given_passes (ne A) hy) I).symm ▸ RimeCapped.Wit.close_self h3 _
  · exact funext (RimeCapped.Wit.windowed_accept (pr := pr) (X := X) (n := n)) ▸ RimeCapped.Wit.accepts_below hn
  · have := fin_index ρ X
    exact coins_countable (A := Mat) (B := Mat × X × Places ρ.m) n
  · obtain ⟨C, h, I, K, F, a, b⟩ := W
    cases hI
    exact fun _ _ _ _ _ _ => rfl
theorem under_gen {α β : Type} [Fintype β] [Nonempty β] (X : Finset α) (hX : X.Nonempty) (c : #X * 2 ^ 100 ≤ Fintype.card β) : ∃ g : β → Option α,
    (∀ E : α → Prop, (#{y ∈ X | E y} / #X : ℝ) ≤ ((g <$> unif β).toOuterMeasure {s | ∀ y ∈ s, E y}).toReal) ∧
      1 ≤ (Option.isSome <$> (g <$> unif β)) true + .ofReal (1 / 2 ^ 100) := by
  obtain ⟨g, up, low⟩ := approx (β := β) (PMF.uniformOfFinset X hX) X
  refine ⟨g, fun E => ?_, ?_⟩
  · set q := g <$> unif β
    have a := toReal_event_compl q {s | ∀ y ∈ s, E y}
    have b : q.toOuterMeasure {s | ∀ y ∈ s, E y}ᶜ ≤ (PMF.uniformOfFinset X hX).toOuterMeasure {y | E y}ᶜ := by
      rw [← mean_ind_set, ← mean_ind_set, mean_option]
      rw [ind_neg (by simp), mul_zero, zero_add]
      exact ENNReal.tsum_le_tsum fun y => mul_le_mul' (up y) (ind_mono (by simp))
    have d := ENNReal.toReal_mono (event_ne_top _ _) b
    rw [a, toReal_event_compl, PMF.toOuterMeasure_uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at d
    refine le_trans (le_of_eq (by congr 3)) (sub_le_sub_iff_left _ |>.1 d)
  · have s : ∑ x ∈ X, PMF.uniformOfFinset X hX x = 1 := by
      rw [← PMF.toOuterMeasure_apply_finset]; exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (by simp)
    refine (s.ge.trans low).trans (add_le_add le_rfl (ENNReal.div_le_of_le_mul' ?_))
    generalize Fintype.card β = N at c
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((#X * 2 ^ 100 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 c
    rw [mul_one_div, le_div_iff₀ (by positivity)]; exact_mod_cast this
theorem card_tape : Fintype.card (Fin 3 → Block) = ((2 ^ 8) ^ 136) ^ 3 := by
  simp only [Fintype.card_fun, Fintype.card_fin]; congr 2
theorem card_places (m : ℕ) : Fintype.card (Places m) ≤ 2 ^ (6 * 256) := (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
theorem card_ball : #Ball ≤ (2 ^ 2) ^ 256 := by
  refine (card_filter_le _ _).trans ?_
  rw [Fintype.card_piFinset_const]; exact Nat.pow_le_pow_left (by decide) _
theorem pw {a b : ℕ} (h : a ≤ 2 ^ (6 * 256)) (h' : b ≤ (2 ^ 2) ^ 256) : a * b * 2 ^ 100 ≤ ((2 ^ 8) ^ 136) ^ 3 := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h')).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by decide)
/-- A sampler on three blocks that meets the premise on samples and runs out with chance at most 2^-100. -/
theorem pair_ok (ρ : Row) [Nonempty (Places ρ.m)] (hB : Ball.Nonempty) : ∃ g : (Fin 3 → Block) → Option (Places ρ.m × Challenge),
    (∀ E, share ρ E ≤ ((g <$> unif (Fin 3 → Block)).toOuterMeasure {s | ∀ y ∈ s, E y}).toReal) ∧
      1 ≤ (Option.isSome <$> (g <$> unif (Fin 3 → Block))) true + .ofReal (1 / 2 ^ 100) := by
  have cb := card_ball
  simp only [share]
  generalize Ball = B at *
  obtain ⟨g, a, b⟩ := under_gen (β := Fin 3 → Block) ((univ : Finset (Places ρ.m)) ×ˢ B) (univ_nonempty.product hB)
    (by rw [card_product, card_univ, card_tape]; exact pw (card_places _) cb)
  refine ⟨g, fun E => ?_, b⟩
  have := a E
  rw [card_product, card_univ, Nat.cast_mul] at this
  convert this
theorem row_piece (r : Ints) (t : Tests r) : (r.row t).piece = gauss₂ (1024 * √(r.X1 / 2 ^ 20 : ℝ)) (1024 * √(r.X2 / 2 ^ 20 : ℝ)) := if_neg (by simp)
theorem row_m : ∀ r ∈ rows, r.m ≤ 256 := by decide
theorem met : Met := by
  intro r hr t nonce finer h2 h3
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := row_widths r hr
  obtain ⟨f, hf, cl⟩ := piece_ok (width_ok a1 a2).1 (width_ok a3 a4).1 (width_ok a1 a2).2 (width_ok a3 a4).2
  rw [← row_piece r t] at cl
  have : Nonempty (Places (r.row t).m) := Early.nonempty_places (row_m r hr)
  obtain ⟨g, hg, hg'⟩ := pair_ok (r.row t) Ball_nonempty
  obtain ⟨D, n, p⟩ := met_gen (r.row t) (r.choice nonce finer) f g cl hg h2 h3 (by simp [Ints.choice]) a5
    ⟨∅, ⟨0, a6⟩, toyScheme, toyKem, fun _ _ _ _ => 0, 2 ^ 24, 2 ^ 24⟩ (notMem_empty _) rfl (Nat.pow_le_pow_right (by decide) (by decide))
  exact ⟨D, _, _, n, p, p.piece ▸ hf, p.pair ▸ hg', rfl, rfl⟩
end RimeCapped.Keygen.Wit

