import Pingo.Game.Contents.Plan
import Pingo.Game.Drawn.Exact
import Common.Tools.Mean
/-! The claims on forgery, from the hops, for any chance `φ`. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function Real
open Common Common.Threshold Coin

/-- `MiddleDrawn` for the chance `φ`. -/
def MiddleDrawnAt (φ : Contents.Chance) : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (h : Handed Γ) (some : 0 < Γ.row.active)
  (deal : PMF (Dealt Γ × Pair)) (A : Adversary (scheme Γ) (Forgery (types Γ))) (N : Budget) (L : ℕ) (α : ℝ),
  Γ.Sound C h deal → N.Holds A → 2 ≤ α → α ≤ 2 ^ 12 →
  φ Γ C A ≤ N.small + exp (N.masks Γ.row α) * (test Γ C h some).forgery ⟨N.a, N.r, L⟩ deal (reduction C h some A) ^ (1 - 1 / α)
theorem middleDrawnAt_of {φ} (w : Contents.WireHopAt φ) (c : WireCounts) (i : InnerHops) : MiddleDrawnAt φ := by
  intro Γ C h some deal A N L α hp hN h2 h12
  replace hp : Γ.SoundOn C h deal := ⟨hp.row, hp.few, hp.draws, hp.twists, hp.deal, hp.fits⟩
  have h1 := w Γ C h deal A N hp hN
  have h3 := i Γ C h some deal (wired C h A) N (2 * N.calls) L α hp h2 h12 (c Γ C h A N hp.row hN)
  have e : reduction C h some A = simulated C h some (wired C h A) := rfl
  rw [e]
  have : (N.calls : ℝ) / 2 ^ 252 + ((2 * N.calls : ℕ) : ℝ) / 2 ^ 253 = N.calls / 2 ^ 251 := by push_cast; ring
  unfold Budget.small
  linarith
theorem middleAt_of {φ} (w : Contents.WireHopAt φ) (c : WireCounts) (i : InnerHops) : Contents.MiddleAt φ :=
  fun Γ C h some deal A N L α hp => middleDrawnAt_of w c i Γ C h some deal A N L α hp.sound
theorem middleDrawn_of (w : WireHop) (c : WireCounts) (i : InnerHops) : MiddleDrawn := middleDrawnAt_of (φ := forgery) w c i
theorem middle_of (w : WireHop) (c : WireCounts) (i : InnerHops) : Middle := middleAt_of (φ := forgery) w c i

theorem spoilt_le (g : JointTest.GoodMatrices) {Γ : Family} {C h deal} (hp : Γ.Proper C h deal) :
    JointTest.spoilt deal (Scores.Good Γ C h) ≤ 1 / 2 ^ 219 := by
  unfold JointTest.spoilt
  have key : (mean (Common.unif (Rho × Mat)) fun a => mean deal fun d => ind ¬ Scores.Good Γ C h d.1 (a, d.2)) ≤
      mean (Common.unif Mat) fun A => ind ¬ Smoothing.Even (1 / 2 ^ 110) (√32 * 1183) 1183 A := by
    rw [mean_unif_prod]
    refine mean_le _ fun ρ _ => mean_mono _ fun A _ => mean_le _ fun d hd => ind_mono fun hn he => hn ⟨?_, he⟩
    refine hp.fits d.swap ?_
    rw [hp.deal, PMF.mem_support_map_iff]; exact ⟨d, hd, rfl⟩
  have := key.trans g
  refine (ENNReal.toReal_mono (by simp) this).trans (le_of_eq ?_)
  simp

theorem toKeyOnlyAt_of {φ} (m : Contents.MiddleAt φ) (c : ReductionCalls) (s : Scores.Meets) (f : JointTest.Forges)
    (g : JointTest.GoodMatrices) : Contents.ToKeyOnlyAt φ := by
  intro Γ C h some deal pass R Z t α α' A N L hp hR hN h2 h12 h2' h28 hL hZ ht hl htl x h4
  have h1 := m Γ C h some _ A N L α hp hN h2 h12
  have hm := s Γ C h some Z α' t hp.row hp.draws hp.few hZ h2' h28 ht hl htl
  have h3 := f (test Γ C h some) _ _ ⟨N.a, N.r, L⟩ deal pass R (reduction C h some A) N.calls N.acts hm hL hR
    (c Γ C h some A N hp.row hN)
  have h5 := spoilt_le g hp
  have hR0 : 0 ≤ R := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})) (not_le.1 hn).le
    linarith
  have hk : 0 ≤ (Scores.figures Γ.row Z α' t).k := zero_le_one.trans hm.ranges.1
  have hM : 0 ≤ (Scores.figures Γ.row Z α' t).M := zero_le_one.trans hm.ranges.2.2.2.1
  have hlf : 0 ≤ JointTest.loopFactor (Scores.figures Γ.row Z α' t) L := by
    unfold JointTest.loopFactor JointTest.smoothFactor
    have : Real.exp (-L / 1025) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      linarith [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 this) (by norm_num : (0 : ℝ) ≤ 1025)])
    have h1 := hm.ranges.2.2.2.2.2.1; have h2 := hm.ranges.2.2.2.2.2.2.1
    exact div_nonneg (pow_nonneg (div_nonneg (by linarith) (by linarith)) _) (by linarith)
  have hko : 0 ≤ JointTest.keyOnly (deal.map fun d => (h.seen d.1, d.2)) (forger C h some A N L) := ENNReal.toReal_nonneg
  have hf0 : 0 ≤ (test Γ C h some).forgery ⟨N.a, N.r, L⟩ (given deal pass) (reduction C h some A) := ENNReal.toReal_nonneg
  have e1 : 0 ≤ 1 - 1 / α := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have e2 : 0 ≤ 1 - 1 / α' := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine h1.trans ?_
  unfold Budget.bound
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hf0 (h3.trans ?_) e1) (Real.exp_nonneg _))
  refine add_le_add (add_le_add (add_le_add h5 le_rfl) le_rfl) (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg (mul_nonneg (pow_nonneg hlf _) hR0) (add_nonneg hko (div_nonneg (sq_nonneg _)
      (pow_nonneg zero_le_two _)))) (mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) (mul_nonneg (pow_nonneg hlf _) hR0)) e2) ?_)
  have : 0 ≤ Z := by linarith
  exact mul_nonneg (pow_nonneg (mul_nonneg this (pow_nonneg hk _)) _) (Real.rpow_nonneg hM _)
theorem toKeyOnly_of (m : Middle) (c : ReductionCalls) (s : Scores.Meets) (f : JointTest.Forges)
    (g : JointTest.GoodMatrices) : ToKeyOnly := toKeyOnlyAt_of (φ := forgery) m c s f g

theorem unforgeable_of (k : ToKeyOnly) (e : JointTest.Ends) : Unforgeable :=
  fun Γ C h some deal pass R Z t α α' A N L hp hR hN h2 h12 h2' h28 hL hZ ht hl htl =>
    k Γ C h some deal pass R Z t α α' A N L hp hR hN h2 h12 h2' h28 hL hZ ht hl htl _ ((e _ _).1 _)
end Pingo.Game
