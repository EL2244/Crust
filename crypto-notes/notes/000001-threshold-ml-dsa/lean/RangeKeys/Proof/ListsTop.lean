import RangeKeys.Proof.FewTop
import RangeKeys.Proof.ListsPlan
import RangeKeys.Proof.AtRows
/-! # The claims on lists chosen during the game, from the hops -/
set_option exponentiation.threshold 1100
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {E : Fin G.f ↪ Party G} {w : ℕ}

theorem bare_fit (h : G.Fit E w) : (bare G).Fit E 0 :=
  ⟨h.size, h.corrupt, fun _ _ _ _ e => e, trivial, fun _ _ => trivial, fun _ _ _ => trivial⟩
theorem counted_under (k n : ℕ) : (Rules.counted k).under id n = Rules.counted (k + n) := by
  simp only [Rules.under, Gains.under, Rules.counted, Gains.counted, id, Rules.mk.injEq, Gains.mk.injEq, true_and]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> (repeat (first | funext _)) <;> (push_cast; ring)
theorem reduces_of (h1 : Splits) (h2 : Simulates) (h3 : Counts) (h4 : Opens) : Reduces := fun G Y X E w hY 𝒜 n m v hA hv =>
  let c := h3 G Y X E w hY 𝒜 n m v hA hv
  ⟨(h1 G Y X E w hY 𝒜).trans (add_le_add le_rfl (h2 G Y X E w hY 𝒜)), c.1, c.2, h4 G Y X E 𝒜⟩
theorem unforgeable_of (h : Reduces) (few : FewSessions) : Unforgeable := fun G Y X E w hY hX W eS μ fit 𝒜 n m v hA hv =>
  let ⟨a, b, c, d⟩ := h G Y X E w hY 𝒜 n m v hA hv
  a.trans (add_le_add le_rfl (few (bare G) (bareDealing X) E 0 (bare_fit hY.base) hX W eS μ fit _ _ m _ _ b d c))
theorem quantumly_of (h : Unforgeable) : Quantumly := fun G Y X E w hY hX W eS μ fit 𝒜 k d j n m hc hA =>
  h G Y X E w hY hX W eS μ fit _ n m _ hA ((rulesMeet _ _ _ _ _).2 𝒜 k d j hc)
theorem classically_of (H : Hops) (ranks : Ranks) (rc : RankCounts) (h : Reduces) : Classically := fun G Y X E w hY hX W eS μ fit 𝒜 k n m hA hk => by
  intro c
  obtain ⟨a, b, d, d'⟩ := h G Y X E w hY 𝒜 n m _ hA ((rulesMeet _ _ _ _ _).1 𝒜 k hk)
  rw [counted_under] at d
  have e := few_gains H ranks rc (bare G) (bareDealing X) E 0 (bare_fit hY.base) hX W eS μ fit _ _ _ m _ b d' d
  have ec : c = 2 * ((k + Y.added w n : ℕ) : ℝ) + (bare G).extra 0 (sent G n) m := by simp only [c, Pool.calls]; push_cast; ring
  simp only [← ec] at e
  refine a.trans ?_
  simp only [add_assoc] at e ⊢
  exact add_le_add le_rfl e
theorem atRows_of (hC : Classically) : AtRows := by
  intro G Y X E w hY hX r hr hU 𝒜 k n m hA hk hc
  obtain ⟨fit, -, -, fac⟩ := Rows.rowsFit r hr.1 G.L
  rw [← hr.signer] at fit fac
  have h := hC G Y X E w hY hX _ _ _ fit 𝒜 k n m hA hk
  have l : latticeFew (G := bare G) E (toFirst E 𝒜) Y.most r.widths (1 / 2 ^ 77) ≤
      1.004 * stockFew (G := bare G) E (toFirst E 𝒜) Y.most r.widths := by
    refine le_of_le_of_eq ?_ (mul_sum ..).symm
    exact sum_le_sum fun τ _ => Rows.lattice_le (fac hr.2.2.2.2.2.2) _ (Rows.stmsis_nonneg _)
  have m1 : m ≤ Y.calls w k n m := by
    unfold Pool.calls Setting.extra
    nlinarith [Nat.zero_le (2 * G.N * G.Λ + G.N * 0), Nat.zero_le (sent G n), Nat.zero_le (k + Y.added w n)]
  have c0 : (Y.calls w k n m : ℝ) ≤ 2 ^ 130 := by exact_mod_cast hc
  have c1 : (m : ℝ) ≤ 2 ^ 130 := by exact_mod_cast m1.trans hc
  have c2 : (G.L : ℝ) ≤ 4640 := by exact_mod_cast hr.2.2.2.2.2.2.trans (Rows.cap_le r hr.1)
  have c3 : (Y.most : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hU
  have t1 : (Y.calls w k n m : ℝ) ^ 2 / 2 ^ 512 ≤ (2 ^ 130) ^ 2 / 2 ^ 512 := by gcongr
  have t2 : 2 * (Y.calls w k n m : ℝ) / (q : ℝ) ^ 17 ≤ 2 * 2 ^ 130 / (q : ℝ) ^ 17 := by gcongr
  have t3 : (Y.most : ℝ) * G.L * ((Y.calls w k n m : ℝ) + 4 * G.L + 8 * m + 4) * (16 / 2 ^ 1000) ≤
      2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) := by gcongr
  have t4 : ((2 : ℝ) ^ 128) ^ 2 / 2 ^ 512 + 2 * 2 ^ 130 / (q : ℝ) ^ 17 +
      2 ^ 40 * 4640 * (2 ^ 130 + 4 * 4640 + 8 * 2 ^ 130 + 4) * (16 / 2 ^ 1000) ≤ 1 / 2 ^ 249 := by norm_num [q]
  simp only at h
  linarith
end RangeKeys.Lists
