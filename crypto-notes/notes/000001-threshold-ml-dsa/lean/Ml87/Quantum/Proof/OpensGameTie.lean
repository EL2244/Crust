import Ml87.Quantum.Proof.OpensAt
import Ml87.Quantum.Proof.SquaredSteps
import Quantum.Proof.BaseMean
import Common.Prog
import Common.Oracle
import Ml87.Common.Tools.Mean
import Ml87.Common.Dist
-- A copy of `Quantum.Proof.OpensGameTie` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Opens: from the bound at each value of the public data to the bound for a tree that plays the two games -/
noncomputable section
namespace Quantum.Opened.Game
open Classical Common Common.Tell Finset Matrix
open scoped ENNReal
variable {Q α Z Y J K C : Type} {R : Q → Type} {S : Regs} [Fintype Y] [Fintype J] [Fintype K]
variable (G : Opening R Z Y J K C) (z : Z) (o : Q → Bool) (b : Bool)

/-- The handler of game b at the draws ω. -/
def hostAt (ω : Z × Y × (J → K)) (c : Bool × Q) (s : List Q) : R c.2 × List Q :=
  if asks o c then (G.oracle ω s c.2, s) else G.step b ω c.2 s
def valAt (ω : Z × Y × (J → K)) (s : List Q) (f : Prog (Bool × Q) (Flag R) S.V) : S.V :=
  Joint.value (fun c : Bool × Q => some (G.oracle ω s c.2)) f
omit [Fintype Y] [Fintype J] [Fintype K] in
theorem law_names (ω : Z × Y × (J → K)) (s : List Q) {a} (f : Prog (Bool × Q) (Flag R) S.V) (hf : Names G o a f) :
    lawWith (fun c s => .pure (hostAt G o b ω c s)) f s = .pure (valAt G ω s f, s) := by
  induction f with
  | ret v => rfl
  | draw p k ih => exact hf.elim
  | ask c k ih =>
    have e : hostAt G o b ω c s = (G.oracle ω s c.2, s) := if_pos hf.1
    rw [lawWith, PMF.pure_bind, e]
    exact ih _ (hf.2.2 _)
omit [Fintype Y] [Fintype J] [Fintype K] in
theorem tsum_keep {W B : Type} [Fintype W] (e : ℝ≥0∞) (g : W → B) (F : B → W → (S.Basis → ℂ) → ℝ≥0∞)
    (h0 : ∀ r w, F r w 0 = 0) (Ψ : W → S.Basis → ℂ) :
    ∑' r, e * ∑ w, F r w (if g w = r then Ψ w else 0) = e * ∑ w, F (g w) w (Ψ w) := by
  rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [tsum_eq_single (g w) fun r hr => by rw [if_neg hr.symm, h0], if_pos rfl]
theorem tie (win : α → List Q → Prop) (t : Tree S (Bool × Q) (Flag R) α) (Ψ : St J K Y S) (xs) :
    real G z o b win t Ψ xs = (Fintype.card ((J → K) × Y) : ℝ≥0∞)⁻¹ *
      ∑ w : (J → K) × Y, t.form (fun c s => .pure (hostAt G o b (z, w.2, w.1) c s)) (valAt G (z, w.2, w.1))
        (fun y => ind (win y.1 y.2)) (Ψ w) xs := by
  induction t generalizing Ψ xs with
  | ret a =>
    simp only [real, Tree.form, nrm, ← mul_sum, ind]
    split_ifs
    · rw [one_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => mass_nonneg _]
      rcases Nat.eq_zero_or_pos (Fintype.card ((J → K) × Y)) with h | h
      · have := Fintype.card_eq_zero_iff.1 h
        simp
      · rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 h), ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
    · simp
  | draw p k ih =>
    simp only [real, Tree.form, ih, mul_left_comm (p _), ENNReal.tsum_mul_left]
    congr 1
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [mul_sum]
  | act m op k ih => simp only [real, Tree.form, ih, ← mul_sum]; rw [sum_comm]
  | layer l f k ih => exact ih ..
  | ask c k ih =>
    simp only [real, Tree.form, ih, Telling.tsum_pure]
    by_cases hc : asks o c
    · simp only [if_pos hc, keep, hostAt]
      exact tsum_keep _ _ (fun r w ψ => (k r).form _ _ _ ψ xs) (fun _ _ => form_zero ..) Ψ
    · simp only [if_neg hc, keep, hostAt]
      exact tsum_keep _ _ (fun r w ψ => (k r).form _ _ _ ψ (c.2 :: xs)) (fun _ _ => form_zero ..) Ψ
/-- The chance at the draws ω. -/
def at1 (t : Tree S (Bool × Q) (Flag R) α) (ψ : S.Basis → ℂ) (win : α → List Q → Prop) (ω : Z × Y × (J → K)) : ℝ≥0∞ :=
  Quantum.mean (fun c s => .pure (hostAt G o b ω c s)) (t.shadow ψ) [] fun y => ind (win y.1 y.2)
omit [Fintype Y] [Fintype J] [Fintype K] in
theorem at1_add (t : Tree S (Bool × Q) (Flag R) α) (ψ win ω) :
    at1 G o b t ψ win ω + at1 G o b t ψ (fun a xs => ¬ win a xs) ω = 1 :=
  Telling.valued.2.2 _ _ _ _ _ _ _ fun y => win y.1 y.2
omit [Fintype Y] [Fintype J] [Fintype K] in
theorem at1_ne_top (t : Tree S (Bool × Q) (Flag R) α) (ψ win ω) : at1 G o b t ψ win ω ≠ ⊤ :=
  (ENNReal.add_ne_top.1 (at1_add G o b t ψ win ω ▸ ENNReal.one_ne_top)).1
theorem real_toReal {t : Tree S (Bool × Q) (Flag R) α} {ψ q d h} (unit : mass ψ = 1)
    (caps : t.Caps (asks o) (fun f => Names G o (named G f) f) q d h) (win : α → List Q → Prop) :
    real G z o b win t (fun _ => ψ) [] ≠ ⊤ ∧ (real G z o b win t (fun _ => ψ) []).toReal =
      (∑ w : Y × (J → K), (at1 G o b t ψ win (z, w)).toReal) / Fintype.card (Y × (J → K)) := by
  have e (ω : Z × Y × (J → K)) : t.form (fun c s => .pure (hostAt G o b ω c s)) (valAt G ω) (fun y => ind (win y.1 y.2)) ψ [] =
      at1 G o b t ψ win ω := by
    rw [← formed _ _ _ _ _ t _ _ q d h _ _ _ ψ [] caps fun f s hf => law_names G o b ω s f hf, unit]
    simp [at1]
  rw [tie]
  simp only [e]
  have fin := fun w : (J → K) × Y => at1_ne_top G o b t ψ win (z, w.2, w.1)
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Fintype.card ((J → K) × Y)) with h | h
    · have := Fintype.card_eq_zero_iff.1 h
      simp
    · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast h.ne')) (ENNReal.sum_ne_top.2 fun w _ => fin w)
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum fun w _ => fin w,
      ← (Equiv.prodComm Y (J → K)).sum_comp, Fintype.card_congr (Equiv.prodComm (J → K) Y), div_eq_inv_mul]
    rfl
theorem gameOpens_of (hz : AtZ) : GameOpens := by
  intro Q α Z Y J K C R S _ _ _ _ _ _ _ G o t ψ q d h win law unit caps Pr
  set e : ℝ := 16 * (√(d * q) + h) ^ 2 / Fintype.card K
  have e2 : 32 * (√(d * q) + h) ^ 2 / Fintype.card K = 2 * e := by simp only [e]; ring
  have e0 : 0 ≤ e := by positivity
  have cw : (0 : ℝ) < Fintype.card (Y × (J → K)) := Nat.cast_pos.2 Fintype.card_pos
  have cz : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.2 Fintype.card_pos
  let P := fun z b (E : α → List Q → Prop) => (∑ w : Y × (J → K), (at1 G o b t ψ E (z, w)).toReal) / Fintype.card (Y × (J → K))
  have one (z b E) : P z b E + P z b (fun a xs => ¬ E a xs) = 1 := by
    simp only [P]
    rw [← add_div, ← sum_add_distrib, div_eq_one_iff_eq cw.ne']
    rw [sum_congr rfl fun w _ => by
      rw [← ENNReal.toReal_add (at1_ne_top G o b t ψ _ _) (at1_ne_top G o b t ψ _ _), at1_add, ENNReal.toReal_one]]
    simp
  have line (z) (E : α → List Q → Prop) : P z true E - P z false E ≤ e := by
    have k := hz Q α Z Y J K C R S G z o t ψ q d h E law unit caps
    have r := fun b E => real_toReal G z o b unit caps E
    have k' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨(r _ _).1, (r _ _).1⟩, ENNReal.ofReal_ne_top⟩) k
    rw [ENNReal.toReal_add (r _ _).1 (r _ _).1, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨(r _ _).1, (r _ _).1⟩)
      ENNReal.ofReal_ne_top, ENNReal.toReal_add (r _ _).1 (r _ _).1, e2, ENNReal.toReal_ofReal (by positivity)] at k'
    simp only [(r _ _).2] at k'
    have a := one z true E
    have b := one z false E
    simp only [P] at a b ⊢
    linarith
  have both (z) : |P z true win - P z false win| ≤ e := by
    have a := line z fun a xs => ¬ win a xs
    have b := one z true win
    have c := one z false win
    exact abs_le.2 ⟨by linarith, line z win⟩
  have pr (b) : Pr b = (∑ z, P z b win) / Fintype.card Z := by
    simp only [Pr, chanceOn, Telling.valued.1]
    refine (Telling.mean_unif _ fun ω => at1_ne_top G o b t ψ win ω).trans ?_
    rw [Fintype.sum_prod_type, Fintype.card_prod Z, ← sum_div, Nat.cast_mul, mul_comm, div_div]
  rw [pr, pr, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos cz, div_le_iff₀ cz]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ => both z).trans (le_of_eq ?_))
  simp [mul_comm]
end Quantum.Opened.Game
