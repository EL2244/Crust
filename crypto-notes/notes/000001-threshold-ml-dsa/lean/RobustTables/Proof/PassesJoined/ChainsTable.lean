import RobustTables.Proof.PassesJoined.Plan
import RobustTables.Proof.Blame.ChainsTable
import RobustTables.Proof.Joined.FormsRounds

/-! # Blame with joined accounts and the run on messages: a potential on the record of chains -/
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
set_option linter.unusedSectionVars false
open SeedEngine.Proof.Chain (Safe Rounds sz answer sz_empty)
open RobustTools.Proof.Kept (On rounds_on step_le)
namespace Lucky

variable (J) in
/-- The chance for one call. -/
def once : ℝ≥0∞ := ∑ c : Ring, 15 / (residues (J.Y.carrier c) : ℝ≥0∞)
/-- The state of a transcript. -/
abbrev Shut : Named' J → Val J C → J.Y.Dg → (J.accounting C).Talk → Prop := fun x v st t => Safe' x.1 v st t
theorem shut_nil (x : Named' J) (v : Val J C) (st) : Shut x v st [] := fun _ => ⟨fun _ => .inl rfl, fun _ ⟨_, _, _, h, _⟩ => by simp at h⟩
theorem shut_rounds (ok : J.Ok C) (v : Val J C) : Rounds (fun x => Shut x v) (once J) := fun x st t e h => by
  by_cases valid : Groups.Valid (G := (J.accounting C).toChecks) v.1
  swap
  · exact mean_le _ fun a _ => (ind_neg fun n => n fun k => absurd k valid).le.trans zero_le
  by_cases hx : x.1 ∈ C
  · have r := (joinedRounds (J.accounting C).toChecks v.1 t (v.2 st) (Knitting.fine_of ok).1 valid ((h valid).1 hx)).2 e
    refine le_trans (mean_ind_mono _ fun c _ n k => n fun _ => ⟨fun _ => k, fun e => (e hx).elim⟩) (r.trans ?_)
    exact sum_le_sum fun c _ => ENNReal.div_le_div_right (by norm_num) _
  · exact le_trans (mean_ind_mono _ fun c _ n => by_contra fun k => n fun _ => ⟨fun e => (hx e).elim, fun _ => k⟩)
      (RobustTools.Proof.stopsRarely (J.accounting C).toChecks (flat C v.1) t e ((h valid).2 hx))
/-- The record is clean, and each transcript in it is caught. -/
def Unspoilt (R : Chains J C) : Prop := Proof.Chain.Clean R.1 ∧ Safe R.1 (On Shut R.2)
/-- What is left of the chance, with `n` calls to come. -/
def worth (n : ℕ) (R : Chains J C) : ℝ≥0∞ := if Unspoilt R then min 1 (n * once J + n * (2 * sz R.1 + n) / Fintype.card J.Y.Dg) else 1
theorem worth_le_one (n) (R : Chains J C) : worth n R ≤ 1 := by unfold worth; split_ifs; exacts [min_le_left .., le_rfl]
theorem worth_mono (R : Chains J C) (a b : ℕ) (h : a ≤ b) : worth a R ≤ worth b R := by
  unfold worth; split_ifs
  · gcongr
  · exact le_rfl
theorem freed_le (R : Chains J C) : ind (Freed R) ≤ worth 0 R := by
  by_cases h : Freed R
  · obtain ⟨x, v, st, d, t, l, e, n⟩ := h
    rw [worth, if_neg fun f : Unspoilt R => n (f.2 x st d t l v e)]; exact ind_le_one _
  · rw [ind_neg h]; exact zero_le
theorem worth_start (n : ℕ) : worth (J := J) (C := C) n (fun _ => none, fun _ => none) ≤ n * once J + (n : ℝ≥0∞) ^ 2 / Fintype.card J.Y.Dg := by
  have f : Unspoilt (J := J) (C := C) (fun _ => none, fun _ => none) := ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ c => nomatch c.name⟩
  rw [worth, if_pos f, sz_empty, mul_zero, zero_add, sq]
  exact min_le_right ..
/-- One call on the record, after which the values are `s`. -/
theorem worth_call (ok : J.Ok C) (n : ℕ) (R : Chains J C) {s : Named' J → Option (Val J C)} (hs : Unspoilt R → Safe R.1 (On Shut s)) (z) :
    mean (ro (answer (J.accounting C).Coins) z R.1) (fun r => worth n (r.2, s)) ≤ worth (n + 1) R := by
  by_cases f : Unspoilt R
  swap
  · rw [worth, if_neg f]; exact mean_le_one _ fun _ => worth_le_one ..
  rw [worth, if_pos f]
  refine le_min (mean_le_one _ fun _ => worth_le_one ..) (step_le (fun x g v _ => shut_nil x v g) (rounds_on (shut_rounds ok) s) f.1 (hs f) z n _
    (fun _ => worth_le_one ..) fun r _ a b => ?_)
  rw [worth, if_pos ⟨a, b⟩]
  exact min_le_right ..
/-- The values at a name that was not called are free. -/
theorem safe_name {R : Chains J C} (named : ∀ x, R.2 x = none → R.1 (.name x) = none) (x v) (f : Unspoilt R) :
    Safe R.1 (On Shut (update R.2 x (R.2 x <|> some v))) := fun x' g₀ g t c v' hv' => by
  by_cases e : x' = x
  · subst e
    cases k : R.2 x' with
    | none => have := c.name; rw [named _ k] at this; cases this
    | some w => rw [update_self, k] at hv'; exact f.2 _ _ _ _ c v' (k.trans hv')
  · rw [update_of_ne e] at hv'; exact f.2 _ _ _ _ c v' hv'
end Lucky

end RobustTables.Passes.Onward
