import RobustTables.Proof.PassesJoined.JoinLazy

/-! # Blame with joined accounts and the run on messages: the claims from their steps -/
noncomputable section
namespace RobustTables.Passes.Onward
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Knit
open Firm.Joint (RunWire Stage lifted hand accountingOn accounting wider Record onRun Matter Board sourcesOf Ties flat Allowed Follows Net Dossier ending noted fails toll Adds Gathers Admitted)
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys Keys logged Told Holding)
open RobustTables.Knitting (Fns Under Links Hid Records Seats Note Log mid low more keysIn noting Clash summaryOf Asked lowered tower feignedActs falseOf Tracks Named)
open RobustTables.Blame (Count moveFee counting Safely Calm Sub Ideal Peeps peer peeping trim Placed apart)
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Knit} [Fintype X.R.Slot] [Fintype X.R.R₁] [J.Reader] {C : Finset p.Party}
namespace Joining
open Ending
set_option linter.unusedSectionVars false
/-- The steps on whole runs. -/
structure Steps : Prop where
  (unsworn : Unsworn) (blanked : Blanked) (clashes : Clashes) (knots : Knots) (rarely : Rarely) (signed : Signed) (forget : Forget)
  (counted : Counted) (recorded : Recorded) (first : First) (stages : Stages) (walk : Walk)
variable {U : Sets p.Party p.f} {Q : ℕ} {ε δ : ℝ} {h h' m : ℕ} (η : Laws) (key : Key) {α : Type} {A : J.Player C α}
variable (U Q A) in
/-- The chance of a test with no bad event, over the hidden streams. -/
def calm (test : X.Look α) : ℝ≥0∞ := mean (wordStreams (J.R.words C)) fun w₁ => mean (tallyStreams (J.R.tallying C)) fun w₂ =>
  mean (Knitting.drawn η (watched U (w₁, w₂) Q key A test)) fun r => ind (r.1 ∧ ¬ r.2.Bad)
theorem price_nonneg (h' m : ℕ) : 0 ≤ J.R.price C h' m := by unfold Course.price; positivity
/-- The game of the run holds a test at a bad event, at twice the price of the run, or with neither. -/
theorem ran_le (k : Steps) (test : X.Look α) (fine : X.Fine C U.1 ε) (ok : J.Ok C) (signs : Ledger.Signs J.Y.Γ δ) (calls : A.Calls h h' m) :
    lazy η.1 (closed η.2 (ranTest U Q key (unsworn U A) test)) (fun _ => none) True ≤
      .ofReal (mishaps J δ h' m + 2 * J.R.price C (h' + m) ((J.Y.most + 2) * m)) + calm U Q η key A test := by
  refine (k.blanked p X J C U Q ε η key _ A test h h' m fine ok calls).trans ?_
  have := price_nonneg (J := J) (C := C) (h' + m) ((J.Y.most + 2) * m)
  rw [ENNReal.ofReal_add (mishaps_nonneg signs.1) (by positivity), add_right_comm]
  refine add_le_add ?_ le_rfl
  rw [add_comm, calm, ← mean_add_const]
  refine mean_mono _ fun w₁ _ => ?_
  rw [← mean_add_const]
  exact mean_mono _ fun w₂ _ => (bad_le k.clashes k.knots k.rarely k.signed k.forget η test fine ok signs calls).trans_eq (add_comm ..)
theorem calm_sum {tests : ℕ → X.Look α} {I : Finset ℕ} {D : ℝ≥0∞}
    (e : ∀ w, ∑ i ∈ I, mean (Knitting.drawn η (watched U w Q key A (tests i))) (fun r => ind (r.1 ∧ ¬ r.2.Bad)) ≤ D) : ∑ i ∈ I, calm U Q η key A (tests i) ≤ D := by
  simp only [calm]
  rw [← mean_sum]
  refine mean_le _ fun w₁ _ => ?_
  rw [← mean_sum]
  exact mean_le _ fun w₂ _ => e _
theorem fails_unpadded (H : Bytes → Out) (next : Books p → Turn p) {σ : Type} (r : Books p × J.Net σ) (F W V) : Law.Calls Padded (Joint.fails C U.1 H key next r F W V) 0 :=
  calls_of_safely (P := fun _ => True) ((honestly_unpadded ..).bind fun _ _ => trivial)
/-- All terms lie within the toll. -/
theorem toll_ge : (h' * ε + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm) + (mishaps J δ h' m + 2 * J.R.price C (h' + m) ((J.Y.most + 2) * m)) +
    X.slip ε (h' + m : ℕ) ((J.Y.most + 2) * m) ≤ J.toll C ε δ h' m := by
  have sq : ((h' : ℝ) + m) ^ 2 / Fintype.card J.Y.Dg ≤ (h' + (J.Y.deep + 3) * m) ^ 2 / Fintype.card J.Y.Dg := by
    gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) J.Y.deep]
  simp only [Joint.toll, mishaps, mul_div_assoc]
  linarith
theorem rest_nonneg (s : 0 ≤ δ) : 0 ≤ mishaps J δ h' m + 2 * J.R.price C (h' + m) ((J.Y.most + 2) * m) :=
  add_nonneg (mishaps_nonneg s) (mul_nonneg zero_le_two (price_nonneg ..))

theorem progress (k : Steps) (budget : Blame.Budget) : JoinedProgress := by
  intro p X J _ _ _ C U Z Q ε δ H ν key next n h h' m fine ok room signs calls
  have kit : Kit J C U ε next := ⟨k.recorded, k.counted, k.first, k.stages, k.walk, fine, ok, room⟩
  obtain ⟨a, c⟩ := k.unsworn p X J C U Q ε (fun z => pure (H z), ν) key _ _ (Joint.fails C U.1 H key next) h h' m fine ok calls (fails_unpadded key H next)
  refine ⟨a.trans ?_, c⟩
  have hε : 0 ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
  have k₀ : 0 ≤ X.slip ε (h' + m : ℕ) ((J.Y.most + 2) * m) := by unfold Firm.slip bits; positivity
  have b := (ran_le (Q := Q) (fun z => pure (H z), ν) key k (Joint.fails C U.1 H key next) fine ok signs calls).trans (add_le_add le_rfl
    (mean_le _ fun w₁ _ => mean_le _ fun w₂ _ => fails_lazy (w := (w₁, w₂)) H ν budget kit calls))
  rw [← ENNReal.ofReal_add (rest_nonneg signs.1) k₀] at b
  have d := ENNReal.toReal_le_of_le_ofReal (add_nonneg (rest_nonneg signs.1) k₀) b
  have t := toll_ge (J := J) (C := C) (ε := ε) (δ := δ) (h' := h') (m := m)
  simp only [Knit.price]
  linarith
theorem price_eq (E : Env (J.Oracle C) Oracle.Val) (G) (ε : ℝ) (h' m : ℕ) : Knit.price E G ε h' m = ∑ j, (J.Y.Γ.scheme Oracle.Val).euf E (Scheme.forger G j) +
    (h' * ε + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm) := by simp only [Knit.price, add_assoc]
/-- The last step, on real numbers. -/
theorem last_step {S T D a k t z Q : ℝ} (hQ : 0 ≤ Q) (le : a + k ≤ t) (h : S ≤ D + (Q * k + z) + T + Q * a) : S ≤ D + T + Q * t + z := by
  have := mul_le_mul_of_nonneg_left le hQ
  linarith
/-- The sum over tests. -/
theorem sum_le (k : Steps) (tests : ℕ → X.Look α) (un : ∀ i a F W V, Law.Calls Padded (tests i a F W V) 0) (fine : X.Fine C U.1 ε) (ok : J.Ok C)
    (signs : Ledger.Signs J.Y.Γ δ) (calls : A.Calls h h' m) {D : ℝ} {L : ℕ} (hD : 0 ≤ D) (d : ∑ i ∈ range L, calm U Q η key A (tests i) ≤ .ofReal D) :
    ∑ i ∈ range L, (J.Y.Γ.beside p.N False (J.oracles C η.1 η.2)).Pr (looked U Q key A (tests i)) ≤
      D + ∑ i ∈ range L, ∑ j, (J.Y.Γ.scheme Oracle.Val).euf (J.oracles C η.1 η.2) (Scheme.forger (looked U Q key A (tests i)) j) +
        L * ((h' * ε + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm) + (mishaps J δ h' m + 2 * J.R.price C (h' + m) ((J.Y.most + 2) * m))) :=
  sum_real (s := fun i => lazy η.1 (closed η.2 (ranTest U Q key (unsworn U A) (tests i))) (fun _ => none) True) (x := fun i => calm U Q η key A (tests i))
    (rest_nonneg signs.1) hD (fun i => (k.unsworn p X J C U Q ε η key _ A (tests i) h h' m fine ok calls (un i)).1.trans_eq (by rw [price_eq]))
    (fun i => ran_le η key k (tests i) fine ok signs calls) d
theorem foul (k : Steps) (budget : FoulBudget) (few : GivenFew) : JoinedFoul := by
  intro p X J _ _ _ C U Z Q L ε δ ρ β H ν key next n h h' m fine ok room signs calls h1 hρ rule
  have kit : Kit J C U ε next := ⟨k.recorded, k.counted, k.first, k.stages, k.walk, fine, ok, room⟩
  have a (i : ℕ) := k.unsworn p X J C U Q ε (fun z => pure (H z), ν) key _ _ (exceeds C U.1 key i (·.toNet)) h h' m fine ok calls (exceeds_unpadded C U.1 key i _)
  refine ⟨?_, leaves_serve (P := fun B : Firm.Books p => B.given.length ≤ min Q (β * n)) (few p X Q β next n fun B b a e => (rule B b a e).1) _ _, fun i => (a i).2⟩
  have d := calm_sum (U := U) (Q := Q) (A := Knit.together Z Q next n) (I := range L) (tests := fun i => exceeds C U.1 key i (·.toNet)) (fun z => pure (H z), ν) key fun w =>
    foul_lazy (w := w) H ν budget kit calls h1 hρ rule L
  have all := sum_le (fun z => pure (H z), ν) key k (fun i => exceeds C U.1 key i (·.toNet)) (fun i => exceeds_unpadded C U.1 key i _) fine ok signs calls
    (foul_nonneg (β := β) (Q := Q) (L := L) (h' := h' + m) (m := (J.Y.most + 2) * m) fine.ok h1 hρ) d
  exact last_step (Nat.cast_nonneg L) toll_ge all
end Joining

end RobustTables.Passes.Onward

namespace RobustTables
open Passes Passes.Onward
theorem joinedProgress_of (k : Joining.Steps) : JoinedProgress := Joining.progress k Blame.budget
theorem joinedFoul_of (k : Joining.Steps) : JoinedFoul := Joining.foul k foulBudget givenFew
end RobustTables
