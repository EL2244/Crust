import RobustTables.Proof.Blame.Plan
import RobustTools.Proof.FormsNamed
import RobustTools.Proof.FormsRounds
import MoulinCores.Proof.Counts

/-! # Blame with accounts as messages: a potential on the record of chains -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Ledger
open MoulinCores (Chal bits Costs costs_iff)
open RobustTools (Checks Accounting Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn
open SeedEngine.Proof.Chain (Tb Leads)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Ledger} {C : Finset p.Party}
open SeedEngine.Proof.Chain (Clean Safe Rounds sz answer sz_empty)
open RobustTools.Proof.Kept (On rounds_on step_le)
namespace Lucky

/-- A potential whose index counts the costs that are left. -/
theorem mean_le_left {Z σ α : Type} {V : Z → Type} {h : (x : Z) → σ → PMF (V x × σ)} {w : Z → ℕ} {Φ : ℕ → σ → ℝ≥0∞} {I : σ → Prop}
    (mono : ∀ s a b, a ≤ b → Φ a s ≤ Φ b s) (hi : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2)
    (hh : ∀ x s n, I s → mean (h x s) (fun r => Φ n r.2) ≤ Φ (n + w x) s) {c : Prog Z V α} {k : ℕ} (hc : Costs w c k) (n : ℕ) {s : σ} (i : I s) :
    mean (lawWith h c s) (fun r => Φ n r.2) ≤ Φ (n + k) s := by
  induction c generalizing k s with
  | ret a => exact (mean_pure _ _).le.trans (mono _ _ _ (Nat.le_add_right ..))
  | draw l f ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b hb => ih b (hc b hb) i)
  | ask x f ih =>
    refine (mean_bind _ _ _).le.trans ((mean_mono _ fun r hr => ih r.1 (hc.2 r.1) (hi x s i r hr)).trans ((hh x s _ i).trans (mono _ _ _ ?_)))
    have := hc.1; omega

variable (Y) in
/-- The chance for one call. -/
def once : ℝ≥0∞ := ∑ c : Ring, 15 / (residues (Y.carrier c) : ℝ≥0∞)
/-- The state of a transcript. -/
abbrev Shut : Named' X → Val Y C → Y.Dg → (Y.accounting C).Talk → Prop := fun x v st t => Safe' x.1 v st t
theorem shut_nil (x : Named' X) (v : Val Y C) (st) : Shut x v st [] := fun _ => ⟨fun _ => .inl rfl, fun _ ⟨_, _, _, h, _⟩ => by simp at h⟩
theorem shut_rounds (ok : Y.Ok C) (v : Val Y C) : Rounds (fun x => Shut x v) (once Y) := fun x st t e h => by
  by_cases valid : Checks.Valid (G := (Y.accounting C).toChecks) v.1
  swap
  · exact mean_le _ fun a _ => (ind_neg fun n => n fun k => absurd k valid).le.trans zero_le
  by_cases hx : x.1 ∈ C
  · refine le_trans (mean_ind_mono _ fun c _ n k => n fun _ => ⟨fun _ => k, fun e => (e hx).elim⟩)
      (((RobustTools.Proof.accountRounds _ v.1 t (v.2 st) ok.fine.1 valid ((h valid).1 hx)).2 e).trans ?_)
    exact sum_le_sum fun c _ => ENNReal.div_le_div_right (by norm_num) _
  · exact le_trans (mean_ind_mono _ fun c _ n => by_contra fun k => n fun _ => ⟨fun e => (hx e).elim, fun _ => k⟩)
      (RobustTools.Proof.stopsRarely _ v.1 t e ((h valid).2 hx))
/-- The record is clean, and each transcript in it is caught. -/
def Fresh (R : Chains Y C) : Prop := Clean R.1 ∧ Safe R.1 (On Shut R.2)
/-- What is left of the chance, with `n` calls to come. -/
def worth (n : ℕ) (R : Chains Y C) : ℝ≥0∞ := if Fresh R then min 1 (n * once Y + n * (2 * sz R.1 + n) / Fintype.card Y.Dg) else 1
theorem worth_le_one (n) (R : Chains Y C) : worth n R ≤ 1 := by unfold worth; split_ifs; exacts [min_le_left .., le_rfl]
theorem worth_mono (R : Chains Y C) (a b : ℕ) (h : a ≤ b) : worth a R ≤ worth b R := by
  unfold worth; split_ifs
  · gcongr
  · exact le_rfl
theorem freed_le (R : Chains Y C) : ind (Freed R) ≤ worth 0 R := by
  by_cases h : Freed R
  · obtain ⟨x, v, st, d, t, l, e, n⟩ := h
    rw [worth, if_neg fun f : Fresh R => n (f.2 x st d t l v e)]; exact ind_le_one _
  · rw [ind_neg h]; exact zero_le
theorem worth_start (n : ℕ) : worth (Y := Y) (C := C) n (fun _ => none, fun _ => none) ≤ n * once Y + (n : ℝ≥0∞) ^ 2 / Fintype.card Y.Dg := by
  have f : Fresh (Y := Y) (C := C) (fun _ => none, fun _ => none) := ⟨fun _ _ _ _ h => (nomatch h), fun _ _ _ _ c => nomatch c.name⟩
  rw [worth, if_pos f, sz_empty, mul_zero, zero_add, sq]
  exact min_le_right ..
/-- One call on the record, after which the values are `s`. -/
theorem worth_call (ok : Y.Ok C) (n : ℕ) (R : Chains Y C) {s : Named' X → Option (Val Y C)} (hs : Fresh R → Safe R.1 (On Shut s)) (z) :
    mean (ro (answer (Y.accounting C).Coins) z R.1) (fun r => worth n (r.2, s)) ≤ worth (n + 1) R := by
  by_cases f : Fresh R
  swap
  · rw [worth, if_neg f]; exact mean_le_one _ fun _ => worth_le_one ..
  rw [worth, if_pos f]
  refine le_min (mean_le_one _ fun _ => worth_le_one ..) (step_le (fun x g v _ => shut_nil x v g) (rounds_on (shut_rounds ok) s) f.1 (hs f) z n _
    (fun _ => worth_le_one ..) fun r _ a b => ?_)
  rw [worth, if_pos ⟨a, b⟩]
  exact min_le_right ..
/-- The values at a name that was not called are free. -/
theorem safe_name {R : Chains Y C} (named : ∀ x, R.2 x = none → R.1 (.name x) = none) (x v) (f : Fresh R) :
    Safe R.1 (On Shut (update R.2 x (R.2 x <|> some v))) := fun x' g₀ g t c v' hv' => by
  by_cases e : x' = x
  · subst e
    cases k : R.2 x' with
    | none => have := c.name; rw [named _ k] at this; cases this
    | some w => rw [update_self, k] at hv'; exact f.2 _ _ _ _ c v' (k.trans hv')
  · rw [update_of_ne e] at hv'; exact f.2 _ _ _ _ c v' hv'
end Lucky

end RobustTables.Blame
