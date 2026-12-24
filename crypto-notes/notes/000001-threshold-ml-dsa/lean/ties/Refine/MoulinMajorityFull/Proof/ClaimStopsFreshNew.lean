import Quantum.Proof.BaseFormTop
import Refine.MoulinMajorityFull.Proof.ClaimStopsFresh
import Refine.MoulinMajorityFull.Proof.ClaimStopsSource
import Refine.MoulinMajorityFull.Proof.ClaimStopsTop
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open scoped ENNReal
variable {α β γ : Type}

abbrev ρB : ℝ≥0∞ := ENNReal.ofReal (2 / 2 ^ 255)

theorem side_le (w : Point) (k : Point.Ans w → Prog FAll FAns (β × Bool)) (c : ℝ≥0∞) (T : Bytes → Option MoulinMajority.Stream)
    (hk : ∀ v T', (lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true)
      (Common.down Point.dist (k v) T') T).toOuterMeasure {r | r.1.1.2 = true} ≤ c) :
    ∀ T', (lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true)
      (Common.down Point.dist (.ask (.inr w) fun v => k v : Prog FAll FAns (β × Bool)) T') T).toOuterMeasure
        {r | r.1.1.2 = true} ≤ c := by
  intro T'
  simp only [Common.down]
  split
  · exact hk _ _
  · simp only [lawWith, PMF.toOuterMeasure_bind_apply]
    exact tsum_pmf_le _ _ _ fun v _ => hk _ _

theorem flag_fresh : ∀ (q : Prog Point Point.Ans β) (n : ℕ) (S : List Bytes), Law.Calls (fun _ => true) q n →
    Law.Calls (fun z => isSource z && !decide (∃ x ∈ S, z = .inr (.g (label "source") x))) q 0 →
    ∀ (T' : Side Point.Ans) (T : Bytes → Option MoulinMajority.Stream), (∀ x ∈ S, ∀ v, T x = some v → ¬ Blank v) →
      (lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true) (Common.down Point.dist (readFlag q) T') T).toOuterMeasure
        {r | r.1.1.2 = true} ≤ n * ρB := by
  intro q
  induction q with
  | ret b => intro n S _ _ T' T _; simp [readFlag, Common.down, lawWith]
  | draw p f ih =>
    intro n S hn hs T' T hT
    simp only [readFlag, Common.down, lawWith, PMF.toOuterMeasure_bind_apply]
    exact tsum_pmf_le _ _ _ fun b hb => ih b n S (hn b hb) (hs b hb) T' T hT
  | ask z f ih =>
    intro n S hn hs T' T hT
    have h1 : 1 ≤ n := by simpa using hn.1
    have hn' : ∀ v, Law.Calls (fun _ => true) (f v) (n - 1) := fun v => by simpa using hn.2 v
    have step : ((n - 1 : ℕ) : ℝ≥0∞) * ρB + ρB ≤ n * ρB := by
      rw [← add_one_mul]; gcongr; exact_mod_cast (by omega : n - 1 + 1 ≤ n)
    have hs' : ∀ v, Law.Calls (fun z => isSource z && !decide (∃ x ∈ S, z = .inr (.g (label "source") x))) (f v) 0 :=
      fun v => by simpa using hs.2 v
    have down1 : ∀ v T'', (lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true)
        (Common.down Point.dist (readFlag (f v)) T'') T).toOuterMeasure {r | r.1.1.2 = true} ≤ n * ρB := fun v T'' =>
      (ih v (n - 1) S (hn' v) (hs' v) T'' T hT).trans (le_self_add.trans step)
    rcases z with z | ((y) | ⟨l, y⟩ | ⟨key, l, y⟩)
    · exact side_le (.inl z) _ _ T down1 T'
    · exact side_le (.inr (.hash y)) _ _ T down1 T'
    · simp only [readFlag]
      split
      · rename_i hl
        subst hl
        have hy : y ∈ S := by simpa [isSource] using hs.1
        have hmap : ∀ v T'' Tt, (lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true)
            (Common.down Point.dist ((fun r => (r.1, decide (Blank v) || r.2)) <$> readFlag (f v)) T'') Tt).toOuterMeasure
              {r | r.1.1.2 = true} =
            (lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true)
            (Common.down Point.dist (readFlag (f v)) T'') Tt).toOuterMeasure {r | (decide (Blank v) || r.1.1.2) = true} := by
          intro v T'' Tt
          rw [down_map, distWith_map, PMF.toOuterMeasure_map_apply]
          rfl
        simp only [Common.down, lawWith, Quantum.freshHost, Quantum.lazyHost]
        cases hTy : T y with
        | some v =>
          have hv : ¬ Blank v := hT y hy v hTy
          simp only [PMF.pure_bind]
          rw [hmap]
          simp only [hv, decide_false, Bool.false_or]
          exact (ih v (n - 1) S (hn' v) (hs' v) T' T hT).trans (le_self_add.trans step)
        | none =>
          rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply]
          have hF : ∀ v (Tt : Bytes → Option MoulinMajority.Stream), (¬ Blank v → ∀ x ∈ S, ∀ w, Tt x = some w → ¬ Blank w) →
              ((lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty) (Y := MoulinMajority.Stream) true)
              (Common.down Point.dist ((fun r => (r.1, decide (Blank v) || r.2)) <$> readFlag (f v)) T') Tt).toOuterMeasure
                {r | r.1.1.2 = true}) ≤ (if Blank v then 1 else 0) + ((n - 1 : ℕ) : ℝ≥0∞) * ρB := by
            intro v Tt hTt
            by_cases hb : Blank v
            · rw [if_pos hb]
              refine le_add_right ?_
              calc _ = ∑' x, Set.indicator {r | r.1.1.2 = true} (lawWith (Quantum.freshHost (X := Bytes) (D := Fin 3 → Sixty)
                      (Y := MoulinMajority.Stream) true) (Common.down Point.dist ((fun r => (r.1, decide (Blank v) || r.2)) <$> readFlag (f v)) T')
                      Tt) x := PMF.toOuterMeasure_apply _ _
                _ ≤ ∑' x, _ := ENNReal.tsum_le_tsum (Set.indicator_le_self _ _)
                _ = 1 := PMF.tsum_coe _
            · rw [if_neg hb, zero_add, hmap]
              simp only [hb, decide_false, Bool.false_or]
              exact ih v (n - 1) S (hn' v) (hs' v) T' _ (hTt hb)
          calc ∑' v, (unif MoulinMajority.Stream) v * _ ≤ ∑' v, (unif MoulinMajority.Stream) v * ((if Blank v then 1 else 0) + ((n - 1 : ℕ) : ℝ≥0∞) * ρB) :=
                ENNReal.tsum_le_tsum fun v => by
                  gcongr
                  dsimp only [Function.comp_apply]
                  apply hF
                  intro hv x hx w hw
                  by_cases e : x = y
                  · subst e; simp only [update_self, Option.some.injEq] at hw; exact hw ▸ hv
                  · simp only [Function.update_apply, e, if_false] at hw; exact hT x hx w hw
            _ = ∑' v, (unif MoulinMajority.Stream) v * (if Blank v then 1 else 0) + ∑' v, (unif MoulinMajority.Stream) v * (((n - 1 : ℕ) : ℝ≥0∞) * ρB) := by
                rw [← ENNReal.tsum_add]; congr 1; funext v; rw [mul_add]
            _ = (unif MoulinMajority.Stream).toOuterMeasure {s | Blank s} + ((n - 1 : ℕ) : ℝ≥0∞) * ρB := by
                rw [outer_eq_tsum, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
            _ ≤ ρB + ((n - 1 : ℕ) : ℝ≥0∞) * ρB := by gcongr; exact blank_le
            _ ≤ n * ρB := by rw [add_comm]; exact step
      · exact side_le (.inr (.g l y)) _ _ T down1 T'
    · exact side_le (.inr (.prf key l y)) _ _ T down1 T'
end Refine.MoulinMajorityFull
