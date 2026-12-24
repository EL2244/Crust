import RobustTables.Proof.Blame.Ends
import SeedEngine.Proof.CheckRing

/-! # Blame with accounts as messages: the steps joined -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open Luck (mixed lazy_le_of_fixed lazy_le_mixed cellLaw)

section General
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}
/-- The values of `g` in place of the second family of calls. -/
def planted (g : (z : Z ⊕ Z') → Two V V' z) : (z : Z ⊕ Z') → Prog Z V (Two V V' z) | .inl z => call z | .inr z => pure (g (.inr z))
/-- Functions from both parts. -/
def joint (a : (z : Z) → V z) (g : (z : Z ⊕ Z') → Two V V' z) : (z : Z ⊕ Z') → Two V V' z | .inl z => a z | .inr z => g (.inr z)
theorem fixed_planted (a : (z : Z) → V z) (g : (z : Z ⊕ Z') → Two V V' z) (c : Prog (Z ⊕ Z') (Two V V') α) :
    fixed a (c.via (planted g)) = fixed (joint a g) c := by
  induction c with
  | ret x => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => cases z <;> exact ih _
theorem mixed_planted (μ : (z : Z ⊕ Z') → PMF (Two V V' z)) (g : (z : Z ⊕ Z') → Two V V' z) (c : Prog (Z ⊕ Z') (Two V V') α) (T : Tab (Two V V')) :
    (lawWith (mixed μ (·.isRight) g) c T).map Prod.fst = lazy (fun z => μ (.inl z)) (c.via (planted g)) fun z => T (.inl z) := by
  induction c generalizing T with
  | ret x => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]; rfl
  | ask z k ih =>
    rcases z with z | z
    · show _ = lazy _ (.ask z fun v => (k v).via (planted g)) _
      simp only [lawWith, lazy, PMF.map_bind, ih]
      cases e : T (.inl z) with
      | some v => rw [Luck.mixed_some μ _ g (by simp) e, PMF.pure_bind]
      | none =>
        rw [Luck.mixed_none μ _ g (by simp) e, PMF.bind_map]
        refine congrArg _ (funext fun v => congrArg _ (funext fun y => ?_))
        by_cases c : y = z
        · subst c; simp
        · rw [update_of_ne c]; exact @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa using c) _ _
    · rw [lawWith, Luck.mixed_fixed μ (·.isRight) g (z := .inr z) rfl, PMF.pure_bind]
      exact ih _ T
theorem ind_split (a b c d : Prop) : ind a ≤ ind b + ind c + ind d + ind (a ∧ ¬ (b ∨ c ∨ d)) := by simp only [ind]; split_ifs <;> simp_all
end General

instance (z : Y.Oracle C) : Countable (Oracle.Val z) := by
  rcases z with z | (_ | _ | _ | _ | (_ | _ | _)) | _
  exacts [Luck.countable_val z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance]
/-- The test at the end calls no oracle for pads. -/
theorem fails_unpadded (C' : Finset p.Party) (H key next) {σ : Type} (a : Books p × Y.Net σ) (F W V) : Law.Calls Padded (fails C C' H key next a F W V) 0 := by
  let ok (z : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) : Prop := Padded z = false
  have ahead (z : X.Ahead) : Safely ok (fun _ => True) (own (V := Ahead.Val) (A := Two (Two (fun _ => Out) Table.Val) After.Val) z) := Safely.call rfl
  have made (A n j c) : Safely ok (fun _ => True) (remake Firm.early A n j c) := by
    refine (ahead (.inl _)).bind fun _ _ => Safely.bind (P := fun _ => True) (Safely.each fun l => .ite (fun _ => ?_) fun _ => ?_) fun _ _ => ?_
    exacts [ahead (.inl (.pad ..)), trivial, trivial]
  have true' (n j) : Safely ok (fun _ => True) (Firm.truth C' F V n j) := (ahead (.inr n)).map fun _ _ => trivial
  have safe : Safely ok (fun _ => True) (fails C C' H key next a F W V) :=
    (Safely.foldlM (P := fun _ => True) (fun _ _ n _ => (Safely.each fun j => (true' n j).bind fun _ _ => made ..).map fun _ _ => trivial) trivial).bind
      fun _ _ => trivial
  generalize fails C C' H key next a F W V = c at safe
  induction c with
  | ret _ => trivial
  | draw l k ih => exact fun b _ => ih b (safe b)
  | ask z k ih => exact ⟨by simp [show Padded z = false from safe.1], fun r => by simpa using ih r (safe.2 r)⟩

/-- The simulated run fails only at a bad event, or if the ideal run fails within the counts. -/
theorem sim_le (clashes : Clashes) (budget : Budget) (recorded : Recorded) (forget : Forget) (counted : Counted) (rarely : Rarely) (signed : Signed)
    (first : First) (walk : Walk) {C' : Finset p.Party} {Z : Y.Cheats C} {Q : ℕ} {ε δ : ℝ} (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key) {next : Books p → Turn p} {n h h' m : ℕ}
    (fine : X.Fine C C' ε) (ok : Y.Ok C) (signs : Signs Y.Γ δ) (calls : (Ledger.together Z Q next n).Calls h h' m) :
    let k : ℕ := h' + (Y.deep + 3) * m
    mean (Sworn.drawn (fun z => pure (H z), ν) (simRun C' Q key (Ledger.together Z Q next n) (fails C C' H key next))) (fun r => ind r.1) ≤
      ((h' + m : ℕ) : ℝ≥0∞) ^ 2 / Fintype.card Y.Sm + (k * (∑ c : Ring, 15 / (residues (Y.carrier c) : ℝ≥0∞)) + (k : ℝ≥0∞) ^ 2 / Fintype.card Y.Dg) +
        m * ENNReal.ofReal δ + .ofReal (X.slip ε (h' + m) ((Y.most + 2) * m)) := by
  intro k
  set A := Ledger.together Z Q next n
  set test := fails (σ := Z.σ) (Y := Y) C C' H key next
  set η : Laws := (fun z => pure (H z), ν)
  have same (g) (φ : Prop × Note Y C → ℝ≥0∞) : mean (fixed g (simRun C' Q key A test)) φ = mean (fixed g (watched C' Q key A test)) fun r => φ (r.1, r.2.note) := by
    rw [← forget p X Y C C' Q ε key g fine ok, mean_map]
  refine (lazy_le_of_fixed _ _ (watched C' Q key A test) _ (fun r => ind r.1) fun g => (same g _).le).trans ?_
  refine (mean_mono _ (g' := fun r => ind (Clash summaryOf r.2.note) + ind (Freed r.2.chains) + ind r.2.failed + ind (r.1 ∧ ¬ r.2.Bad)) fun r _ => ?_).trans ?_
  · exact ind_split ..
  rw [mean_add, mean_add, mean_add]
  refine add_le_add (add_le_add (add_le_add ?_ (rarely p X Y C C' Q ε η key _ A test h h' m fine ok calls)) ?_) ?_
  · exact (lazy_le_of_fixed _ _ (simRun C' Q key A test) _ (fun r => ind (Clash summaryOf r.2)) fun g => (same g _).ge).trans
      (clashes p X Y C C' Q η key _ A test h h' m calls).2
  · exact (lazy_le_of_fixed _ _ (pure ()) _ (fun _ => m * ENNReal.ofReal δ) fun g =>
      (signed p X Y C C' Q ε key g fine ok _ A test h h' m δ signs calls).trans (mean_const _ _).ge).trans (mean_const _ _).le
  refine lazy_le_mixed _ (·.isRight) _ _ fun g => ?_
  rw [watched, mean_lawWith_sample_seq]
  refine mean_le _ fun b hb => ?_
  rw [← mean_map (f := Prod.fst) (g := fun r : Prop × Sim Y C => ind (r.1 ∧ ¬ r.2.Bad)), mixed_planted]
  refine le_trans ?_ (budget p X C C' (cheats C' Z (extras g) b) Q ε H ν key next n h (h' + m) ((Y.most + 2) * m) fine)
  have laws : (fun z => laws Y C η (.inl z)) = cellLaw H ν := by
    funext z; rcases z with ((z | z) | z) | z <;> rfl
  rw [laws]
  refine lazy_le_of_fixed _ _ _ _ _ fun a => ?_
  rw [fixed_planted]
  exact fixed_le (g := joint a g) recorded counted first walk fine ok hb calls

theorem swornProgress_of (sim : SwornSim) (feigned : Feigned) (clashes : Clashes) (budget : Budget) (recorded : Recorded) (forget : Forget) (counted : Counted)
    (rarely : Rarely) (signed : Signed) (first : First) (walk : Walk) : SwornProgress := by
  intro p X Y C C' Z Q ε δ H ν key next n h h' m fine ok signs calls
  obtain ⟨a, -, c⟩ := sim p X Y C C' Q ε (fun z => pure (H z)) ν key _ _ (fails C C' H key next) h h' m fine ok calls (fails_unpadded C' H key next)
  refine ⟨a.trans ?_, c⟩
  have b := sim_le clashes budget recorded forget counted rarely signed first walk H ν key fine ok signs calls
  have e := feigned p X Y C C' Q (fun z => pure (H z), ν) key _ (Ledger.together Z Q next n) (fails C C' H key next)
  rw [Env.Pr, Env.law_random, ← e, ← mean_ind_true, Sworn.drawn, Luck.lazy_map, mean_map]
  have hε : 0 ≤ ε := le_trans (by unfold bits; positivity) fine.ok.salts
  have slip : 0 ≤ X.slip ε (h' + m) ((Y.most + 2) * m) := by unfold Firm.slip bits; positivity
  have pos (n : ℕ) (hn : 0 < n) (x : ℝ≥0∞) (hx : x ≠ ⊤) : x / n ≠ ⊤ := ENNReal.div_ne_top hx (by exact_mod_cast hn.ne')
  have t₁ := pos _ (Fintype.card_pos (α := Y.Sm)) (((h' + m : ℕ) : ℝ≥0∞) ^ 2) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have t₂ (c : Ring) := pos _ (SeedEngine.Proof.Check.residues_pos (Λ := Y.carrier c)) 15 (by simp)
  have t₃ : ((h' + (Y.deep + 3) * m : ℕ) : ℝ≥0∞) * ∑ c : Ring, 15 / (residues (Y.carrier c) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.2 fun c _ => t₂ c)
  have t₄ := pos _ (Fintype.card_pos (α := Y.Dg)) (((h' + (Y.deep + 3) * m : ℕ) : ℝ≥0∞) ^ 2) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
  have t₅ := ENNReal.add_ne_top.2 ⟨t₃, t₄⟩
  have t₆ := ENNReal.add_ne_top.2 ⟨t₁, t₅⟩
  have t₇ : (m : ℝ≥0∞) * ENNReal.ofReal δ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have t₈ := ENNReal.add_ne_top.2 ⟨t₆, t₇⟩
  have d := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t₈, ENNReal.ofReal_ne_top⟩) b
  rw [ENNReal.toReal_add t₈ ENNReal.ofReal_ne_top, ENNReal.toReal_add t₆ t₇, ENNReal.toReal_mul (a := m), ENNReal.toReal_ofReal signs.1, ENNReal.toReal_add t₁ t₅, ENNReal.toReal_add t₃ t₄, ENNReal.toReal_ofReal slip,
    ENNReal.toReal_mul, ENNReal.toReal_sum fun c _ => t₂ c] at d
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at d
  push_cast at d
  have sq : ((h' : ℝ) + m) ^ 2 / Fintype.card Y.Dg ≤ (h' + (Y.deep + 3) * m) ^ 2 / Fintype.card Y.Dg := by
    gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) Y.deep]
  rw [Sworn.drawn] at d
  simp only [fooled, mul_div_assoc]
  linarith

end RobustTables.Blame
