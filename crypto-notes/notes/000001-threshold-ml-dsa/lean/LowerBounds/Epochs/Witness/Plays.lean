import LowerBounds.Epochs.Main
/-! # Witnesses and controls at 17 of 25 -/
noncomputable section
namespace LowerBounds.Epochs.Witness
open Finset LowerBounds.Looks
open scoped BigOperators

theorem size_eq {H : Type} [SeminormedAddCommGroup H] {E : ℕ} {N T : Fin E → ℕ} (X : Scheme H N T) {e : Fin E} {c : ℝ}
    (hT : 0 < T e) (hN : T e ≤ N e) (h : ∀ p ∈ pairs (N e) (T e), ‖X.part e p.1 p.2‖ ^ 2 = c) : X.size e = c :=
  (expect_congr rfl h).trans (expect_const (pairs_nonempty hT hN) _)

theorem size_le {H : Type} [SeminormedAddCommGroup H] {E : ℕ} {N T : Fin E → ℕ} (X : Scheme H N T) {e : Fin E} {c : ℝ}
    (hT : 0 < T e) (hN : T e ≤ N e) (h : ∀ S i, ‖X.part e S i‖ ^ 2 ≤ c) : X.size e ≤ c :=
  expect_le (pairs_nonempty hT hN) fun _ _ => h _ _

/-- **Witness.** Some scheme with parts of squared length at most 2.74 keeps each error at 1 for 1, 8 and 29 epochs, at 16, 12 and 8 reads. -/
theorem met : ∀ r L, (r, L) ∈ [(16, 1), (12, 8), (8, 29)] →
    ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin L => 25) fun _ => 17),
      X.meanError (fun _ => r) = 1 ∧ 𝔼 e, X.size e ≤ 2.74 := fun r L h => by
  have hr : r < 17 ∧ 1 ≤ L := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    omega
  have h3 : many 25 17 r L ≤ 2.74 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := h
    exacts [(lasts _ _ 1.25 0.005 (by simp)).2.1, (lasts _ _ 8.8 0.05 (by simp)).2.1, (lasts _ _ 29 0.5 (by simp)).2.1]
  obtain ⟨n, X, -, h1, -, h2⟩ := attained.2 L 25 17 r hr.2 hr.1 (by decide)
  have := sets_nonempty (N := 25) (r := r) (by omega)
  have : Nonempty (Fin L) := ⟨⟨0, hr.2⟩⟩
  exact ⟨n, X, (expect_congr rfl fun u _ => h1 u).trans (expect_const univ_nonempty _), expect_le univ_nonempty fun e _ =>
    (size_eq X (by norm_num) (by norm_num) (h2 e)).trans_le h3⟩

/-- **Witness.** A move from 17 of 25 with 16 read to 13 of 19 with 12 read meets the premises, with parts of squared length at most 4.3
and 4.0, where one epoch alone allows 2.21 and 2.05. -/
theorem moved : Sized ![25, 19] ![17, 13] ![16, 12] ∧ ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) ![25, 19] ![17, 13]),
    1 ≤ X.meanError ![16, 12] ∧ X.size 0 ≤ 4.3 ∧ X.size 1 ≤ 4.0 := by
  have hs : Sized ![25, 19] ![17, 13] ![16, 12] := by unfold Sized; decide
  obtain ⟨n, X, -, h1, -, h2⟩ := attained.1 2 _ _ _ 0.035 ![0.486, 0.479] hs
    ⟨by norm_num, fun e => by fin_cases e <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have : ∀ e, Nonempty (Sets (![25, 19] e) (![16, 12] e)) := fun e => sets_nonempty ((hs e).1.le.trans (hs e).2)
  have a : G 25 17 16 ≤ _ := (Real.sqrt_le_iff.1 (t17_16.between ok17_16).2).2
  have b : G 19 13 12 ≤ _ := (Real.sqrt_le_iff.1 (t13_12.between ok13_12).2).2
  refine ⟨hs, n, X, le_expect univ_nonempty fun u _ => h1 u, ?_, ?_⟩ <;>
    refine (size_eq X (Nat.zero_lt_of_lt (hs _).1) (hs _).2 (h2 _)).trans_le ?_ <;>
    norm_num at a b ⊢ <;> linarith

theorem two_epochs : 4.31 < many 25 17 16 2 := by linarith [(abs_lt.1 table.2.1).1]

theorem one_epoch : 2.2 < many 25 17 16 1 ∧ many 25 17 16 1 < 2.22 := by
  rw [(numbers 25 17 16 (by decide) (by decide)).2.2.2.2.1]
  have := abs_lt.1 (table.1 17 25 16 2.039 2.210 (by simp [columns])).2
  constructor <;> linarith [this.1, this.2]

/-- **Control.** If the reader takes the same set in both epochs, the old sharing may stay: each error is 1, and parts stay under 2.22,
where the bound for independent sets is over 4.31. -/
theorem sameSet : 4.31 < many 25 17 16 2 ∧ ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin 2 => 25) fun _ => 17),
    X.part 0 = X.part 1 ∧ (∀ U : Sets 25 16, X.error (r := fun _ => 16) (fun _ => U) = 1) ∧ ∀ e, X.size e < 2.22 := by
  obtain ⟨n, X, -, h1, -, h2⟩ := attained.2 1 25 17 16 le_rfl (by decide) (by decide)
  refine ⟨two_epochs, n, ⟨X.key, fun _ => X.part 0⟩, rfl, fun U => Eq.trans ?_ (h1 fun _ => U), fun e =>
    (size_eq _ (by norm_num) (by norm_num) (h2 0)).trans_lt one_epoch.2⟩
  unfold Scheme.error
  congr 3
  ext x
  exact ⟨fun ⟨_, h⟩ => ⟨0, h⟩, fun ⟨e, h⟩ => ⟨0, Subsingleton.elim e 0 ▸ h⟩⟩

/-- **Control.** If only one set of 17 signs, parts under 2.74 keep each error at 1 for two epochs at 16 reads, where all sets of 25 allow one. -/
theorem oneSet : ∃ (n : ℕ) (X : Scheme (EuclideanSpace ℝ (Fin n)) (fun _ : Fin 2 => 17) fun _ => 17),
    (∀ u : Reader (fun _ => 17) fun _ => 16, X.error u = 1) ∧ ∀ e, X.size e < 2.74 := by
  obtain ⟨n, X, -, h1, -, h2⟩ := attained.2 2 17 17 16 (by decide) (by decide) le_rfl
  refine ⟨n, X, h1, fun e => (size_eq X (by norm_num) (by norm_num) (h2 e)).trans_lt ?_⟩
  refine (many_le (y := 1) (z := 1.5) (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩) (by norm_num) (by norm_num)).trans_lt (by norm_num)
  rw [G_all (by decide)]
  norm_num

theorem dist_zero {s : Set ℝ} (h : s ⊆ {0}) : Metric.infDist (1 : ℝ) (Submodule.span ℝ s) = 1 := by
  rw [Submodule.span_eq_bot.2 h]; simp

/-- **Control.** If parts may read the sets of the reader, each reader meets a scheme with exact sums, the error 1 and parts of squared
length at most 1 in all epochs, where the bound for one epoch is over 2.2. -/
theorem active (E : ℕ) (u : Reader (fun _ : Fin E => 25) fun _ => 16) : 2.2 < many 25 17 16 1 ∧
    ∃ X : Scheme ℝ (fun _ : Fin E => 25) fun _ => 17, (∀ e S, ∑ i ∈ S.1, X.part e S i = X.key) ∧ X.error u = 1 ∧ ∀ e, X.size e ≤ 1 := by
  have sums : ∀ e (S : Sets 25 17), ∑ i ∈ S.1, even 16 (S, i) (u e) = 1 := fun e S => by
    simpa [ones] using congrArg (fun v : Vec 25 17 => v (u e)) (sum_even' (r := 16) (by decide) S)
  refine ⟨one_epoch.1, ⟨1, fun e S i => even 16 (S, i) (u e)⟩, sums, dist_zero ?_, fun e =>
    size_le _ (by norm_num) (by norm_num) fun S i => ?_⟩
  · rintro _ ⟨e, S, ⟨i, hi, rfl⟩ | rfl⟩
    · simp [even, (mem_inter.1 hi).2]
    · simp [sums]
  · simp only [even, Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
    split_ifs
    · simp
    · simpa using Nat.cast_inv_le_one _

/-- **Control.** If the reader sees no part, an even split keeps the error 1 with parts of squared length 1/289. -/
theorem noParts (E : ℕ) : ∃ X : Scheme ℝ (fun _ : Fin E => 25) fun _ => 17,
    Metric.infDist X.key (Submodule.span ℝ {x | ∃ e S, x = X.key - ∑ i ∈ S.1, X.part e S i}) = 1 ∧ ∀ e, X.size e = 1 / 289 := by
  refine ⟨⟨1, fun _ _ _ => 1 / 17⟩, dist_zero ?_, fun e => ?_⟩
  · rintro _ ⟨e, S, rfl⟩
    simp [S.2]
  · exact size_eq _ (by norm_num) (by norm_num) (by norm_num)

/-- **Control.** If the reader sees no difference, parts of 0 keep the error 1. -/
theorem noDifferences (E : ℕ) : ∃ X : Scheme ℝ (fun _ : Fin E => 25) fun _ => 17,
    Metric.infDist X.key (Submodule.span ℝ {x | ∃ e S i, x = X.part e S i}) = 1 ∧ ∀ e, X.size e = 0 := by
  refine ⟨⟨1, fun _ _ _ => 0⟩, dist_zero ?_, fun e => by simp [Scheme.size]⟩
  rintro _ ⟨e, S, i, rfl⟩
  rfl

end LowerBounds.Epochs.Witness
