import ExactSeeds.Proof.OnePlan
import ExactSeeds.Proof.OneJoin
/-! # The values of a strategy under the true and the simulated answers, written out as means -/
noncomputable section
namespace ExactSeeds.Proof.One
open Classical Finset Common Common.Regularity Online
open LowerBounds.Exact (law fixedHash Plain cAt ctAt muOf law_bind law_map law_pure law_sample law_sample_bind)
open scoped BigOperators ENNReal

theorem mean_real (A : Mat) (F : Draw → ℝ≥0∞) :
    mean (realDraw A) F = mean (nonce 5) fun y => F (y, A.app (modq y)) := mean_map' _ _ _

theorem mean_opening (S : Setting) (t : Vec 6 Fq) (w1 : Tops) (c : Chal) (u : Vec 6 ℤ) (clear : Bool) (named : Vec 6 ℤ)
    (F : Vec 6 ℤ × Option Band → ℝ≥0∞) :
    mean (law (opening S t w1 c u clear named)) F = mean (unif Gate) fun m => F (opened S t w1 c u clear named m) := by
  simp only [opening, law_sample_bind, law_pure, mean_bind, mean_pure]
  rfl

theorem mean_after {f : ℕ} {δ : Type} (σ : Strategy f) (core : PlainCore δ) (w1 : Tops) (h : δ) (F : Shown → ℝ≥0∞) :
    mean (law (σ.after core w1 h)) F = mean (law (core.low h (σ.lieW w1))) fun o1 =>
      mean (law (core.nonce h o1.isNone (σ.lieY w1 o1))) fun o2 =>
        if o1 = none then mean (law (core.window h o2.isNone (σ.named w1 o2))) fun v => F (w1, o1, o2, v)
        else F (w1, o1, o2, 0, none) := by
  simp only [Strategy.after, law_bind, mean_bind]
  refine mean_congr _ fun o1 _ => mean_congr _ fun o2 _ => ?_
  split_ifs
  · simp only [law_bind, mean_bind, law_pure, mean_pure]
  · simp only [law_bind, mean_bind, law_pure, mean_pure]

theorem mean_play {f : ℕ} {δ : Type} (σ : Strategy f) (core : PlainCore δ) (F : Shown × δ → ℝ≥0∞) :
    mean (law (σ.play core)) F = mean (law (core.make 0 none)) fun h => mean (law (core.top h σ.msg)) fun x =>
      mean (law (σ.after core x.1 x.2)) fun v => F (v, x.2) := by
  simp only [Strategy.play, law_bind, mean_bind, law_pure, mean_pure]

section Simulated
variable (H : Bytes → Out) (S : Setting) (L : ℕ) (a : Rho × Mat) (s : Pair) (σ : Strategy S.f)
  (G : Shown → Option Sig → ℝ≥0∞)

/-- The simulated answers after a plan give its worth. -/
theorem after_signed (p : Plan) :
    (mean (law (σ.after (signed H S L a s) p.w1 p)) fun v => G v (if v.Clear then p.sig else none)) =
      worth S (image a.2 s) σ G p := by
  rw [mean_after]
  have gate (o2 : Option (Leak 5)) (F : Vec 6 ℤ × Option Band → ℝ≥0∞) :
      mean (law ((signed H S L a s).window p o2.isNone (σ.named p.w1 o2))) F =
        if o2 = none then mean (unif Gate) fun m => F (opened S (image a.2 s) p.w1 p.c p.u o2.isNone (σ.named p.w1 o2) m)
        else mean (boxInt 6 197 523382) fun u => mean (unif Gate) fun m =>
          F (opened S (image a.2 s) p.w1 p.c u o2.isNone (σ.named p.w1 o2) m) := by
    cases o2 <;> simp [signed, simulated, law_bind, mean_opening]
  simp only [gate]
  by_cases h1 : σ.lieW p.w1 = none
  · cases h2 : p.low with
    | none =>
      by_cases h3 : σ.lieY p.w1 none = none
      · cases h4 : p.nonce <;> simp [signed, simulated, worth, h1, h2, h3, h4, Shown.Clear]
      · simp [signed, simulated, worth, h1, h2, h3, law_map, Shown.Clear]
    | some lw => simp [signed, simulated, worth, h1, h2, law_map, Shown.Clear]
  · simp [signed, simulated, worth, h1, law_map, Shown.Clear]

theorem top_signed (p : Plan) (m : Bytes) (F : Tops × Plan → ℝ≥0∞) :
    mean (law ((signed H S L a s).top p m)) F = mean (law ((signed H S L a s).top p m)) fun x => F (x.2.w1, x.2) := by
  simp only [signed, simulated, law_bind, mean_bind]
  refine mean_congr _ fun mu _ => mean_congr _ fun z _ => ?_
  split_ifs <;> simp only [law_bind, mean_bind, law_pure, mean_pure]

/-- The simulated value is the mean worth of the plan. -/
theorem value_signed :
    (mean (law (σ.play (signed H S L a s))) fun x => G x.1 (if x.1.Clear then (signed H S L a s).release x.2 else none)) =
      mean (law ((signed H S L a s).top .blank σ.msg)) fun x => worth S (image a.2 s) σ G x.2 := by
  rw [mean_play, show (signed H S L a s).make 0 none = pure .blank from rfl, law_pure, mean_pure, top_signed]
  exact mean_congr _ fun x _ => after_signed H S L a s σ G x.2
end Simulated

section Worth
variable {S : Setting} {t : Vec 6 Fq} {σ : Strategy S.f} {G : Shown → Option Sig → ℝ≥0∞}
theorem worth_le_one (hG : ∀ v o, G v o ≤ 1) (p : Plan) : worth S t σ G p ≤ 1 := by
  unfold worth
  dsimp only
  split_ifs
  · cases p.low
    · cases p.nonce
      · exact mean_le_one _ fun _ => hG _ _
      · exact mean_le_one _ fun _ => mean_le_one _ fun _ => hG _ _
    · exact mean_le_one _ fun _ => hG _ _
  · cases p.low
    · exact mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => hG _ _
    · exact mean_le_one _ fun _ => hG _ _
  · exact mean_le_one _ fun _ => mean_le_one _ fun _ => hG _ _

theorem worth_blind : Blind (worth S t σ G) := by
  rintro ⟨w1, c, lw, ly, u, sig⟩ u' h
  cases lw
  · cases ly
    · exact absurd ⟨rfl, rfl⟩ h
    · simp only [worth, Option.elim_none, Option.elim_some]
  · simp only [worth, Option.elim_some]

/-- Where the strategy lies, the worth of a plan reads neither its low part nor its signature. -/
theorem worth_lie {w1 : Tops} (h : ¬ σ.Honest w1) (c : Chal) (u u' : Vec 6 ℤ) (sig sig' : Option Sig) :
    worth S t σ G ⟨w1, c, none, none, u, sig⟩ = worth S t σ G ⟨w1, c, none, none, u', sig'⟩ := by
  unfold worth
  by_cases h1 : σ.lieW w1 = none
  · have h2 : ¬ σ.lieY w1 none = none := fun h2 => h ⟨h1, h2⟩
    simp only [if_pos h1, if_neg h2]
  · simp only [if_neg h1]
end Worth

section Truth
variable (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair) (σ : Strategy S.f) (G : Shown → Option Sig → ℝ≥0∞)

theorem mean_make (F : Online.Truth → ℝ≥0∞) :
    mean (law ((detached H S a s).make 0 none)) F = mean (nonce 5) fun y => F ⟨y, [], 0⟩ := by
  rw [mean_nonce_join]
  simp only [detached, real, Option.elim_none, law_bind, law_sample, law_pure, mean_bind, mean_pure]

/-- What a release gives on a draw. -/
def released (A : Mat) (mu : Bytes) (x : Draw) : Option Sig :=
  if Few (image A s) (tops x.2) (cAt H mu (tops x.2)) (lowPart x.2 (shiftW H s mu (tops x.2))) then some (sigOn H A s mu x)
  else none

/-- The true value is a mean over the nonce and the gate. -/
theorem value_detached :
    let mu := muOf H a (image a.2 s) σ.msg
    (mean (law (σ.play (detached H S a s))) fun x => G x.1 (if x.1.Clear then (detached H S a s).release x.2 else none)) =
      mean (realDraw a.2) fun x => mean (unif Gate) fun m => G (shownOn H S a.2 s mu σ x m)
        (if (shownOn H S a.2 s mu σ x m).Clear then released H s a.2 mu x else none) := by
  intro mu
  rw [mean_play, mean_make, mean_real]
  refine mean_congr _ fun y _ => ?_
  have top : (detached H S a s).top ⟨y, [], 0⟩ σ.msg = pure (tops (a.2.app (modq y)),
      ⟨y, ctAt H mu (tops (a.2.app (modq y))), cAt H mu (tops (a.2.app (modq y)))⟩) := rfl
  have rel : (detached H S a s).release ⟨y, ctAt H mu (tops (a.2.app (modq y))), cAt H mu (tops (a.2.app (modq y)))⟩ =
      released H s a.2 mu (y, a.2.app (modq y)) := by
    simp only [detached, real, released, sigOn]
    refine if_congr ?_ (Eq.refl _) (Eq.refl _)
    simp only [Few, lowPart, shiftW]
    exact Iff.of_eq (by congr)
  rw [top, law_pure, mean_pure, mean_after]
  simp only [rel]
  generalize released H s a.2 mu (y, a.2.app (modq y)) = sig
  simp only [detached, real, law_pure, mean_pure, mean_opening, shownOn]
  unfold lowPart
  generalize a.2.app (modq y) = w
  by_cases hc : σ.lieW (tops w) = none ∧
      S.σ.low.Clear (leakW w (scale ((σ.lieW (tops w)).getD (cAt H mu (tops w))) s.2))
  · simp only [if_pos hc, if_true]
  · simp only [if_neg hc, reduceCtorEq, if_false, mean_const]

/-- The true value on a draw is the worth of its plan if the draw is good and nobody lies, and else the rest. -/
theorem split_value (A : Mat) (mu : Bytes) (x : Draw) :
    (mean (unif Gate) fun m => G (shownOn H S A s mu σ x m)
        (if (shownOn H S A s mu σ x m).Clear then released H s A mu x else none)) =
      ind (KeyGood H S A s mu x ∧ σ.Honest (tops x.2)) *
        worth S (image A s) σ G (keyPlan H S s mu x (some (sigOn H A s mu x))) + rest H S A s mu σ G x := by
  unfold rest
  by_cases h : KeyGood H S A s mu x ∧ σ.Honest (tops x.2)
  · rw [ind_pos h, ind_neg (not_not.2 h), one_mul, zero_mul, add_zero]
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
    have r : released H s A mu x = some (sigOn H A s mu x) := if_pos h3
    simp only [shiftW, shiftY] at h1 h2
    simp only [shownOn, worth, planOn, shiftW, shiftY, h4, h5, Option.getD_none, h1, h2, and_self, if_true,
      Option.isNone_none, Option.elim_none, Shown.Clear, r]
  · rw [ind_neg h, ind_pos h, one_mul, zero_mul, zero_add]
    refine mean_congr _ fun m _ => congrArg _ ?_
    rw [ite_eq_right_iff, released]
    rintro ⟨c1, c2⟩
    refine if_neg fun few => h ?_
    have d1 : σ.lieW (tops x.2) = none ∧
        S.σ.low.Clear (leakW x.2 (scale ((σ.lieW (tops x.2)).getD (cAt H mu (tops x.2))) s.2)) := by
      by_contra c
      simp only [shownOn, if_neg c] at c1
      cases c1
    simp only [shownOn, if_pos d1, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at c2
    obtain ⟨-, d2, d3⟩ := c2
    obtain ⟨d0, d1⟩ := d1
    rw [d0] at d1
    rw [d2] at d3
    exact ⟨⟨d1, d3, few⟩, d0, d2⟩
end Truth
end ExactSeeds.Proof.One
