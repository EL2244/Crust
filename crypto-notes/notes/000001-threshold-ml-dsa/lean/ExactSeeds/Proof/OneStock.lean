import ExactSeeds.Proof.OnePlan
import Common.Tools.Norm
/-! # A good draw of the real run is a pass of the stock signer

On a good draw no part overflows and the count lets the response open, so the stock pass on the same nonce gives the same
signature. The high bits and the low part are read off `A z - c t`, which is `w - c s₂`. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (law fixedHash Plain cAt ctAt)
open scoped BigOperators ENNReal

/-- A value that passes under a shift keeps its high bits and moves its low part when the shift is taken off. -/
theorem unshift (hL : LowTest) (w : Fq) (e : ℤ) (he : |e| ≤ 196) (h : ¬ Refused (leakAt (kindW w) (distW w) e)) :
    top (w - e) = top w ∧ kappa (w - e) = kappa w + e := by
  obtain ⟨a1, a2⟩ := hL w e he
  obtain ⟨b1, b2⟩ := hL (w - e) 0 (by norm_num)
  simp only [Int.cast_zero, sub_zero, add_zero] at b1 b2
  have small : |(decompose (w - e)).2| < 261888 - 196 := by
    by_contra hn
    exact h (a1.2 hn)
  obtain ⟨-, c2, c3, -⟩ := a2 h
  obtain ⟨d1, -, d3, -⟩ := b2 fun hr => b1.1 hr small
  exact ⟨d1.trans c2.symm, d3.trans c3.symm⟩

/-- The near places read the kinds alone. -/
theorem near_of_kinds {n : ℕ} {l l' : Leak n} (h : ∀ i, (l i).1 = (l' i).1) : near l = near l' := by
  ext i
  simp only [near, mem_filter, h i]
theorem leakAt_kind (k : Kind) (a e e' : ℤ) : (leakAt k a e).1 = (leakAt k a e').1 := .trans (b := k) rfl rfl
/-- An overflow reads no shift. -/
theorem over_shift (σ : Slots) (w : Vec 6 Fq) (y : Vec 5 ℤ) (e e' : Vec 6 ℤ) (d d' : Vec 5 ℤ) :
    σ.Over (leakW w e) (leakY y d) ↔ σ.Over (leakW w e') (leakY y d') := by
  rw [Slots.Over, Slots.Over, near_of_kinds (l := leakW w e) (l' := leakW w e') fun _ => leakAt_kind ..,
    near_of_kinds (l := keptOf (leakY y d)) (l' := keptOf (leakY y d')) fun _ => leakAt_kind ..,
    near_of_kinds (l := freshOf (leakY y d)) (l' := freshOf (leakY y d')) fun _ => leakAt_kind ..]

variable {H : Bytes → Out} {S : Setting} {A : Mat} {s : Pair} {mu : Bytes} {y : Vec 5 ℤ}

/-- On a good draw the stock pass gives the signature that the attempt releases. -/
theorem pass_of_good (hL : LowTest) (hC : CountRule) (hE : Exact) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4)
    (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (hg : KeyGood H S A s mu (y, A.app (modq y))) :
    pass (fixedHash H) A s mu y = pure (some (sigOn H A s mu (y, A.app (modq y)))) := by
  obtain ⟨g1, g2, g3⟩ := hg
  have hx := hE H S.σ 0 A s mu y 0 k1 k2 hy fun _ => ⟨le_rfl, le_rfl⟩
  have no : ¬ S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) := by
    rw [over_shift S.σ _ _ 0 (shiftW H s mu (tops (A.app (modq y)))) 0 (shiftY H s mu (tops (A.app (modq y))))]
    rintro (h | h | h)
    · exact g1.1 h
    · exact g2.1.1 h
    · exact g2.2.1 h
  rw [if_neg no] at hx
  rw [← hx]
  have range : ∀ k, 197 ≤ lowPart (A.app (modq y)) (shiftW H s mu (tops (A.app (modq y)))) k ∧
      lowPart (A.app (modq y)) (shiftW H s mu (tops (A.app (modq y)))) k ≤ G - 197 := fun k =>
    ((hL _ _ (abs_scale_key _ k2 k)).2 (g1.2 k)).2.2.2
  have rel := (hC 0 (tops (A.app (modq y))) (scale (cAt H mu (tops (A.app (modq y)))) (low (image A s))) _ 0 range
    (fun _ => ⟨le_rfl, le_rfl⟩) fun k => abs_scale_low _ _ k).2 g3
  simp only [honest, challengeOf, fixedHash, LowerBounds.Exact.prog_pure_bind]
  refine congrArg pure ((if_pos ?_).trans rfl)
  exact ⟨g1, g2, rel⟩

/-- On a good draw the plan is read off the signature. -/
theorem planOf_good (hL : LowTest) (k2 : size s.2 ≤ 4) (hg : KeyGood H S A s mu (y, A.app (modq y))) :
    planOf H A (image A s) (sigOn H A s mu (y, A.app (modq y))) =
      keyPlan H S s mu (y, A.app (modq y)) (some (sigOn H A s mu (y, A.app (modq y)))) := by
  obtain ⟨g1, g2, -⟩ := hg
  set w := A.app (modq y) with hw
  set c := cAt H mu (tops w) with hc
  have e : A.app (modq y + scale c (modq s.1)) - scale c (image A s) = fun k => w k - ((scale c s.2 k : ℤ) : Fq) := by
    rw [Common.app_add, Common.app_scale, show image A s = A.app (modq s.1) + modq s.2 from rfl, Common.scale_add,
      scale_modq c s.2]
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, modq, hw]
    ring
  have un : ∀ k, top (w k - ((scale c s.2 k : ℤ) : Fq)) = top (w k) ∧
      kappa (w k - ((scale c s.2 k : ℤ) : Fq)) = kappa (w k) + scale c s.2 k := fun k =>
    unshift hL _ _ (abs_scale_key _ k2 k) (g1.2 k)
  have e1 : tops (A.app (modq y + scale c (modq s.1)) - scale c (image A s)) = tops w := by
    rw [e]; exact funext fun k => (un k).1
  have e2 : (fun k => kappa ((A.app (modq y + scale c (modq s.1)) - scale c (image A s)) k)) =
      lowPart w (shiftW H s mu (tops w)) := by
    rw [e]; exact funext fun k => (un k).2
  have ec : sampleInBall (H (ctAt H mu (tops w))) = c := rfl
  simp only [planOf, sigOn, assemble, keyPlan, planOn, ec, ← hc]
  rw [e1, e2, if_pos g1, if_pos g2]

theorem stockPass_of (hL : LowTest) (hC : CountRule) (hE : Exact) (hS : Split) : StockPass := by
  intro H S A s mu Φ k1 k2
  rw [hS, LowerBounds.Exact.law_sample_bind, mean_bind, realDraw, mean_map']
  refine mean_mono _ fun y hy => ?_
  by_cases hg : KeyGood H S A s mu (y, A.app (modq y))
  · have range : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288 := fun i => by
      have := boxInt_range hy i
      omega
    rw [ind_pos hg, one_mul, pass_of_good hL hC hE k1 k2 range hg, LowerBounds.Exact.law_pure, mean_pure, Option.elim_some,
      planOf_good hL k2 hg]
  · rw [ind_neg hg, zero_mul]
    exact zero_le
end ExactSeeds.Proof.One
