import RobustTables.Proof.PassesJoined.Ends
import RobustTables.Proof.Passes.Foul.Budget
import RobustTables.Proof.Passes.Foul.BudgetGiven
import RobustTables.Proof.Blame.Budget

/-! # Blame with joined accounts and the run on messages: the steps joined -/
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
open RobustTables.Blame (idealRun Budget)
open Luck (mixed lazy_le_of_fixed lazy_le_mixed cellLaw)
set_option linter.unusedSectionVars false

section General
variable {Z Z' Z'' α : Type} {V : Z → Type} {V' : Z' → Type} {V'' : Z'' → Type}
/-- The calls of the second and third family. -/
def Further : (Z ⊕ Z') ⊕ Z'' → Prop | .inl (.inl _) => False | _ => True
/-- The values of `g` in place of these calls. -/
def planted (g : (z : (Z ⊕ Z') ⊕ Z'') → Two (Two V V') V'' z) : (z : (Z ⊕ Z') ⊕ Z'') → Prog Z V (Two (Two V V') V'' z)
  | .inl (.inl z) => call z | .inl (.inr z) => pure (g (.inl (.inr z))) | .inr z => pure (g (.inr z))
/-- Functions from both parts. -/
def joint (a : (z : Z) → V z) (g : (z : (Z ⊕ Z') ⊕ Z'') → Two (Two V V') V'' z) : (z : (Z ⊕ Z') ⊕ Z'') → Two (Two V V') V'' z
  | .inl (.inl z) => a z | .inl (.inr z) => g (.inl (.inr z)) | .inr z => g (.inr z)
theorem fixed_planted (a : (z : Z) → V z) (g : (z : (Z ⊕ Z') ⊕ Z'') → Two (Two V V') V'' z) (c : Prog ((Z ⊕ Z') ⊕ Z'') (Two (Two V V') V'') α) :
    fixed a (c.via (planted g)) = fixed (joint a g) c := by
  induction c with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => rcases z with (z | z) | z <;> exact ih _
theorem mixed_planted (μ : (z : (Z ⊕ Z') ⊕ Z'') → PMF (Two (Two V V') V'' z)) (g : (z : (Z ⊕ Z') ⊕ Z'') → Two (Two V V') V'' z)
    (c : Prog ((Z ⊕ Z') ⊕ Z'') (Two (Two V V') V'') α) (T : Tab (Two (Two V V') V'')) :
    (lawWith (mixed μ Further g) c T).map Prod.fst = lazy (fun z => μ (.inl (.inl z))) (c.via (planted g)) fun z => T (.inl (.inl z)) := by
  induction c generalizing T with
  | ret x => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]; rfl
  | ask z k ih =>
    rcases z with (z | z) | z
    · show _ = lazy _ (.ask z fun v => (k v).via (planted g)) _
      simp only [lawWith, lazy, PMF.map_bind, ih]
      cases e : T (.inl (.inl z)) with
      | some v => rw [Luck.mixed_some μ _ g id e, PMF.pure_bind]
      | none =>
        rw [Luck.mixed_none μ _ g id e, PMF.bind_map]
        refine congrArg _ (funext fun v => congrArg _ (funext fun y => ?_))
        by_cases c : y = z
        · subst c; simp
        · rw [update_of_ne c]; exact @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using c) _ _
    · rw [lawWith, Luck.mixed_fixed μ Further g (z := .inl (.inr z)) trivial, PMF.pure_bind]
      exact ih _ T
    · rw [lawWith, Luck.mixed_fixed μ Further g (z := .inr z) trivial, PMF.pure_bind]
      exact ih _ T
theorem ind_split (a b c d e : Prop) : ind a ≤ ind b + ind c + ind d + ind e + ind (a ∧ ¬ (b ∨ c ∨ d ∨ e)) := by simp only [ind]; split_ifs <;> simp_all
end General

instance countableVal (z : J.Oracle C) : Countable (Oracle.Val z) := by
  rcases z with (z | (_ | _) | _) | (_ | _ | _ | _ | (_ | _ | _)) | _
  exacts [Luck.countable_val z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance]
variable {U : Sets p.Party p.f} {w : Hid J C} {Q : ℕ} {key : Key} {Z : J.Cheats C} {next : Books p → Turn p} {ε δ ρ : ℝ} {β n h h' m : ℕ} (H : Bytes → Out) (ν : Shares → PMF Pair)
theorem laws_eq : (fun z => Knitting.laws J C (fun z => pure (H z), ν) (.inl (.inl z))) = cellLaw H ν := by
  funext z; rcases z with ((z | z) | z) | z <;> rfl
/-- The test on soundness, with no bad event. -/
theorem fails_lazy (budget : Budget) (k : Kit J C U ε next) (calls : (Knit.together Z Q next n).Calls h h' m) :
    mean (Knitting.drawn (fun z => pure (H z), ν) (watched U w Q key (Knit.together Z Q next n) (Joint.fails C U.1 H key next))) (fun r => ind (r.1 ∧ ¬ r.2.Bad)) ≤
      .ofReal (X.slip ε (h' + m : ℕ) ((J.Y.most + 2) * m)) := by
  refine lazy_le_mixed _ Further _ _ fun g => ?_
  rw [watched, mean_lawWith_sample_seq]
  refine mean_le _ fun b hb => ?_
  rw [← mean_map (f := Prod.fst) (g := fun r : Prop × Sim J C => ind (r.1 ∧ ¬ r.2.Bad)), mixed_planted]
  refine le_trans ?_ (budget p X C U.1 (cheats U w Z (extras g) b) Q ε H ν key next n h (h' + m) ((J.Y.most + 2) * m) k.fine)
  erw [laws_eq]
  refine lazy_le_of_fixed _ _ _ _ _ fun a => ?_
  rw [fixed_planted]
  exact fails_le (g := joint a g) k hb calls
variable (U w Q key) in
def tallied (A : J.Player C (Books p × J.Net Z.σ)) : J.Code C (ℕ × Sim J C) := do talliedFrom U w Q key A (← sample (J.Y.Γ.start p.N))
theorem watched_eq (A : J.Player C (Books p × J.Net Z.σ)) (i : ℕ) :
    watched U w Q key A (exceeds C U.1 key i (·.toNet)) = (fun r => (i < r.1, r.2)) <$> tallied U w Q key A := by
  simp only [watched, watchedFrom, tallied, talliedFrom, exceeds_eq, lift, via_map, _root_.map_bind, Functor.map_map]
/-- The tests on the count, with no bad event, summed. -/
theorem foul_lazy (budget : FoulBudget) (k : Kit J C U ε next) (calls : (Knit.together Z Q next n).Calls h h' m) (h1 : X.luck ε < 1) (hρ : 0 ≤ ρ) (rule : X.Audits next β ρ) (L : ℕ) :
    ∑ i ∈ range L, mean (Knitting.drawn (fun z => pure (H z), ν) (watched U w Q key (Knit.together Z Q next n) (exceeds C U.1 key i (·.toNet)))) (fun r => ind (r.1 ∧ ¬ r.2.Bad)) ≤
      .ofReal (p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) + (L * X.slip ε (h' + m : ℕ) ((J.Y.most + 2) * m) + (Q - L : ℕ) * levy ε (h' + m) ((J.Y.most + 2) * m))) := by
  simp only [watched_eq, Knitting.drawn, Luck.lazy_map, mean_map]
  rw [← mean_sum]
  refine lazy_le_mixed _ Further _ _ fun g => ?_
  rw [tallied, mean_lawWith_sample_seq]
  refine mean_le _ fun b hb => ?_
  rw [← mean_map (f := Prod.fst) (g := fun r : ℕ × Sim J C => ∑ i ∈ range L, ind (i < r.1 ∧ ¬ r.2.Bad)), mixed_planted]
  refine le_trans ?_ (budget p X C U.1 (cheats U w Z (extras g) b) Q L ε ρ β H ν key next n h (h' + m) ((J.Y.most + 2) * m) k.fine h1 hρ rule)
  erw [laws_eq]
  refine lazy_le_of_fixed _ _ _ _ _ fun a => ?_
  rw [fixed_planted, mean_sum]
  refine (sum_le_sum fun i _ => foul_le (g := joint a g) k hb calls i).trans ?_
  rw [← mean_sum]
  exact mean_mono _ fun r _ => sum_tests ..

variable (J) in
/-- The price of the bad events. -/
def mishaps (δ : ℝ) (h' m : ℕ) : ℝ := (h' + m) ^ 2 / Fintype.card J.Y.Sm + ((h' + (J.Y.deep + 3) * m) * J.Y.fooled + (h' + (J.Y.deep + 3) * m) ^ 2 / Fintype.card J.Y.Dg) +
  m * δ + ((h' + 2 * m) * (15 / J.R.least) + (h' + 2 * m) ^ 2 / Fintype.card J.R.Dg)
theorem mishaps_nonneg (s : 0 ≤ δ) : 0 ≤ mishaps J δ h' m := by
  have f : 0 ≤ J.Y.fooled := by unfold Ledger.fooled; positivity
  unfold mishaps; positivity
/-- A test in the simulated run holds at a bad event, or with none. -/
theorem bad_le (clashes : Clashes) (knots : Knots) (rarely : Rarely) (signed : Signed) (forget : Forget) (η : Laws) {α : Type} {A : J.Player C α} (test : X.Look α)
    (fine : X.Fine C U.1 ε) (ok : J.Ok C) (signs : Ledger.Signs J.Y.Γ δ) (calls : A.Calls h h' m) :
    mean (Knitting.drawn η (simRun U w Q key A test)) (fun r => ind r.1) ≤
      .ofReal (mishaps J δ h' m) + mean (Knitting.drawn η (watched U w Q key A test)) fun r => ind (r.1 ∧ ¬ r.2.Bad) := by
  have same (g) (φ : Prop × Note J C × Trail J → ℝ≥0∞) :
      mean (fixed g (simRun U w Q key A test)) φ = mean (fixed g (watched U w Q key A test)) fun r => φ (r.1, r.2.note, r.2.trail) := by
    rw [← forget p X J C U w Q ε key g fine ok, mean_map]
  refine (lazy_le_of_fixed _ _ (watched U w Q key A test) _ (fun r => ind r.1) fun g => (same g _).le).trans ?_
  refine (mean_mono _ (g' := fun r => ind (Clash summaryOf r.2.note) + ind (Freed r.2.chains) + ind r.2.failed + ind (Knotted r.2.trail) + ind (r.1 ∧ ¬ r.2.Bad))
    fun r _ => ind_split ..).trans ?_
  rw [mean_add, mean_add, mean_add, mean_add]
  refine add_le_add ?_ le_rfl
  have a₁ := (lazy_le_of_fixed _ (watched U w Q key A test) (simRun U w Q key A test) (fun r => ind (Clash summaryOf r.2.note)) (fun r => ind (Clash summaryOf r.2.1))
    fun g => Eq.ge (same g _)).trans (clashes p X J C U Q ε η key _ A test h h' m fine ok calls w)
  have a₂ := rarely p X J C U Q ε η key _ A test h h' m fine ok calls w
  have a₃ := (lazy_le_of_fixed (Knitting.laws J C η) _ (pure ()) _ (fun _ => m * ENNReal.ofReal δ) fun g =>
    (signed p X J C U w Q ε key g fine ok _ A test h h' m δ signs calls).trans (mean_const _ _).ge).trans (mean_const _ _).le
  have a₄ := (lazy_le_of_fixed _ (watched U w Q key A test) (simRun U w Q key A test) (fun r => ind (Knotted r.2.trail)) (fun r => ind (Knotted r.2.2))
    fun g => Eq.ge (same g _)).trans (knots p X J C U Q ε η key _ A test h h' m fine ok calls w)
  refine (add_le_add (add_le_add (add_le_add a₁ a₂) a₃) a₄).trans (le_of_eq ?_)
  have f : 0 ≤ J.Y.fooled := by unfold Ledger.fooled; positivity
  have s := signs.1
  have d : (0 : ℝ) < Fintype.card J.Y.Dg := by exact_mod_cast Fintype.card_pos
  have d' : (0 : ℝ) < Fintype.card J.Y.Sm := by exact_mod_cast Fintype.card_pos
  have d'' : (0 : ℝ) < Fintype.card J.R.Dg := by exact_mod_cast Fintype.card_pos
  have l : (0 : ℝ) < J.R.least := by exact_mod_cast ok.least
  have e : ENNReal.ofReal J.Y.fooled = ∑ c : Ring, 15 / (residues (J.Y.carrier c) : ℝ≥0∞) := by
    rw [Ledger.fooled, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    refine sum_congr rfl fun c _ => ?_
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast SeedEngine.Proof.Check.residues_pos (Λ := J.Y.carrier c)), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have n₁ : ((h' : ℝ) + m) = ((h' + m : ℕ) : ℝ) := by push_cast; rfl
  have n₂ : ((h' : ℝ) + (J.Y.deep + 3) * m) = ((h' + (J.Y.deep + 3) * m : ℕ) : ℝ) := by push_cast; rfl
  have n₃ : ((h' : ℝ) + 2 * m) = ((h' + 2 * m : ℕ) : ℝ) := by push_cast; rfl
  rw [mishaps, n₁, n₂, n₃, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos d, ENNReal.ofReal_div_of_pos d', ENNReal.ofReal_div_of_pos d'', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos l, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_pow (by positivity), e]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
end Joining

end RobustTables.Passes.Onward
