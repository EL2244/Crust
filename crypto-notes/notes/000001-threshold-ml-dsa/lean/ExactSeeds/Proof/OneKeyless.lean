import ExactSeeds.Proof.OneBoxes
import ExactSeeds.Proof.OneJoin
/-! # Plans that are not good, in the middle run

A plan with a mark is a function of the high bits and the leaks, so its mass reads no shift. A plan with no mark has at most
the mass of draws at which all places pass, and there the low part is uniform for each shift. -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open scoped BigOperators ENNReal

/-- Both tests show nothing exactly if all places pass and no part overflows. -/
theorem clear_iff (σ : Slots) (lw : Leak 6) (ly : Leak 5) :
    σ.low.Clear lw ∧ σ.ClearY ly ↔ (AllPass lw ∧ AllPass ly) ∧ ¬ σ.Over lw ly := by
  have := forall_parts (fun x => ¬ Refused x) ly
  simp only [Slots.ClearY, Sorting.Clear, Slots.Over, AllPass, this]
  tauto

section
variable (S : Setting) (t : Vec 6 Fq) (c : Tops → Chal) (Φ : Plan → ℝ≥0∞)
/-- The mass of a plan with a mark, from the high bits and the leaks. -/
def marked (r : Tops × Leak 6 × Leak 5) : ℝ≥0∞ :=
  ind (¬ (S.σ.low.Clear r.2.1 ∧ S.σ.ClearY r.2.2)) *
    Φ ⟨r.1, c r.1, if S.σ.low.Clear r.2.1 then none else some r.2.1, if S.σ.ClearY r.2.2 then none else some r.2.2, 0, none⟩
/-- The mass of a plan with no mark and too many hints, from the high bits and the low part. -/
def many (w1 : Tops) (u : Vec 6 ℤ) : ℝ≥0∞ := ind (¬ Few t w1 (c w1) u) * Φ ⟨w1, c w1, none, none, u, none⟩

theorem notGood_eq (blind : Blind Φ) (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ) (x : Draw) :
    ind (¬ Good S t c eW eY x) * Φ (planOn S c eW eY x none) =
      marked S c Φ (tops x.2, leakW x.2 (eW (tops x.2)), leakY x.1 (eY (tops x.2))) +
        ind (S.σ.low.Clear (leakW x.2 (eW (tops x.2))) ∧ S.σ.ClearY (leakY x.1 (eY (tops x.2)))) *
          many t c Φ (tops x.2) (lowPart x.2 (eW (tops x.2))) := by
  by_cases h : S.σ.low.Clear (leakW x.2 (eW (tops x.2))) ∧ S.σ.ClearY (leakY x.1 (eY (tops x.2)))
  · simp only [marked, many, planOn, Good, h.1, h.2, and_self, true_and, if_true, not_true_eq_false, ind_neg id,
      ind_pos trivial, zero_mul, zero_add, one_mul]
  · rw [ind_neg h, zero_mul, add_zero, marked, ind_pos h, ind_pos fun g : Good S t c eW eY x => h ⟨g.1, g.2.1⟩]
    refine congrArg _ (blind (planOn S c eW eY x none) 0 fun g => h ⟨?_, ?_⟩).symm
    · by_contra n
      have := g.1
      simp only [planOn, if_neg n, reduceCtorEq] at this
    · by_contra n
      have := g.2
      simp only [planOn, if_neg n, reduceCtorEq] at this

/-- Where all places pass, the mass of the high bits and the low part reads no shift. -/
theorem mean_pass (hB : LowBox) (hN : NonceLeak) (F : Tops → Vec 6 ℤ → ℝ≥0∞) (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ)
    (he : ∀ a k, |eW a k| ≤ 196) :
    (mean middleDraw fun x => ind (AllPass (leakW x.2 (eW (tops x.2))) ∧ AllPass (leakY x.1 (eY (tops x.2)))) *
      F (tops x.2) (lowPart x.2 (eW (tops x.2)))) =
      (mean (nonce 5) fun y => ind (AllPass (leakY y 0))) *
        ((523383 / 8380417) ^ 1536 * ∑ a, mean (boxInt 6 197 523382) (F a)) := by
  rw [mean_middle', ← hB eW F he, ← mean_mul]
  refine mean_congr _ fun w _ => ?_
  rw [← hN (eY (tops w)) fun l => ind (AllPass l), ← mean_mul_const]
  refine mean_congr _ fun y _ => ?_
  rw [ind_and, mul_comm (ind _) (ind _), mul_assoc]
end

theorem keyless_of (hB : LowBox) (hN : NonceLeak) (hL : MiddleLeaks) : Keyless := by
  intro S t c eW eY Φ he blind
  have zero : ∀ (a : Tops) k, |(0 : Tops → Vec 6 ℤ) a k| ≤ 196 := fun _ _ => by simp
  have right (x : Draw) : refusedMass S t c Φ x = marked S c Φ (tops x.2, leakW x.2 0, leakY x.1 0) +
      ind (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0)) * many t c Φ (tops x.2) (lowPart x.2 0) := by
    rw [refusedMass, notGood_eq S t c Φ blind, add_assoc]
    refine congrArg₂ _ rfl ?_
    rw [ind_congr (clear_iff _ _ _)]
    by_cases p : AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0)
    · by_cases o : S.σ.Over (leakW x.2 0) (leakY x.1 0)
      · simp [many, ind, p, o]
      · simp [many, ind, p, o]
    · have p' : ∀ q : Prop, ¬ (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ q) := fun q h => p ⟨h.1, h.2.1⟩
      simp [ind, p, p']
  have e : mean middleDraw (refusedMass S t c Φ) = _ := congrArg _ (funext right)
  rw [e, mean_add]
  simp only [notGood_eq S t c Φ blind, mean_add]
  refine add_le_add (mean_leaks hL eW eY _).le ?_
  refine le_trans (mean_mono _ fun x _ => mul_le_mul_left (ind_mono fun h => ((clear_iff _ _ _).1 h).1) _) (le_of_eq ?_)
  exact (mean_pass hB hN _ eW eY he).trans (mean_pass hB hN _ 0 0 zero).symm
end ExactSeeds.Proof.One
