import RobustTables.Proof.Passes.Foul.Plan
import RobustTables.Proof.Blame.Join

/-! # A count as a sum of tests: general steps -/
noncomputable section
namespace RobustTables.Passes
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Blame (Safely)
open scoped ENNReal
variable {p : Profile} {X : Firm p}

/-- The number of given attempts that are not clean. -/
def fouls (C C' : Finset p.Party) (key : Key) {τ σ : Type} (net : τ → X.Net σ) (r : Books p × τ) (F : X.Front) (V : Vault p) : X.Whole ℕ := do
  let m ← honestly C' key F V (r.1.given.map (·.attempt))
  pure (r.1.given.countP fun y => decide (¬ Clean C (net r.2) y.attempt (m y.attempt)))
theorem exceeds_eq (C C' : Finset p.Party) (key : Key) (i : ℕ) {τ σ : Type} (net : τ → X.Net σ) (r F W V) :
    exceeds C C' key i net r F W V = (i < ·) <$> fouls C C' key net r F V := by
  simp only [exceeds, fouls, _root_.map_bind, LawfulApplicative.map_pure]
/-- The Commits of honest code call no oracle for pads after the message. -/
theorem honestly_unpadded (C' : Finset p.Party) (key : Key) (F : X.Front) (V l) : Safely (fun z => Padded z = false) (fun _ => True) (honestly C' key F V l) := by
  let ok (z : ((Bytes ⊕ Table X.R) ⊕ X.After) ⊕ X.Ahead) : Prop := Padded z = false
  have ahead (z : X.Ahead) : Safely ok (fun _ => True) (own (V := Ahead.Val) (A := Two (Two (fun _ => Out) Table.Val) After.Val) z) := Safely.call rfl
  have made (A n j c) : Safely ok (fun _ => True) (remake Firm.early A n j c) := by
    refine (ahead (.inl _)).bind fun _ _ => Safely.bind (P := fun _ => True) (Safely.each fun l => .ite (fun _ => ?_) fun _ => ?_) fun _ _ => ?_
    exacts [ahead (.inl (.pad ..)), trivial, trivial]
  have true' (n j) : Safely ok (fun _ => True) (Firm.truth C' F V n j) := (ahead (.inr n)).map fun _ _ => trivial
  exact Safely.foldlM (P := fun _ => True) (fun _ _ n _ => (Safely.each fun j => (true' n j).bind fun _ _ => made ..).map fun _ _ => trivial) trivial
theorem calls_of_safely {Z α : Type} {V : Z → Type} {o : Z → Bool} {P : α → Prop} {c : Prog Z V α} (safe : Safely (fun z => o z = false) P c) : Law.Calls o c 0 := by
  induction c with
  | ret _ => trivial
  | draw l k ih => exact fun b _ => ih b (safe b)
  | ask z k ih => exact ⟨by simp [show o z = false from safe.1], fun r => by simpa using ih r (safe.2 r)⟩
theorem exceeds_unpadded (C C' : Finset p.Party) (key : Key) (i : ℕ) {τ σ : Type} (net : τ → X.Net σ) (r F W V) : Law.Calls Padded (exceeds C C' key i net r F W V) 0 :=
  calls_of_safely (P := fun _ => True) ((honestly_unpadded ..).bind fun _ _ => trivial)
/-- The tests that a count passes are no more than the count. -/
theorem sum_tests (Q c : ℕ) (P : Prop) [Decidable P] : ∑ i ∈ range Q, ind (i < c ∧ P) ≤ if P then ((min Q c : ℕ) : ℝ≥0∞) else 0 := by
  split_ifs with h
  · calc _ ≤ ∑ i ∈ range Q, if i ∈ range c then (1 : ℝ≥0∞) else 0 := sum_le_sum fun i _ => by
          by_cases e : i < c
          · rw [if_pos (mem_range.2 e)]; exact ind_le_one _
          · rw [ind_neg fun k => e k.1]; exact zero_le
      _ ≤ _ := by
          rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast le_min ((card_le_card inter_subset_left).trans_eq (card_range Q)) ((card_le_card inter_subset_right).trans_eq (card_range c))
  · exact (sum_eq_zero fun i _ => ind_neg fun k => h k.2).le
/-- Results that a served program can give are results of the program. -/
theorem leaves_serve {Z Z' α σ : Type} {V : Z → Type} {V' : Z' → Type} {P : α → Prop} {c : Prog Z V α} (h : Leaves P c) (k : (x : Z) → σ → Prog Z' V' (V x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (c.serve k s) := by
  have seq {β γ : Type} {R : γ → Prop} {f : β → Prog Z' V' γ} (e : ∀ b, Leaves R (f b)) (d : Prog Z' V' β) : Leaves R (d >>= f) := by
    induction d with
    | ret b => exact e b
    | draw _ _ ih => exact ih
    | ask _ _ ih => exact ih
  induction c generalizing s with
  | ret a => exact h
  | draw l c ih => exact fun b => ih b (h b) s
  | ask x c ih => exact seq (f := fun r : V x × σ => (c r.1).serve k r.2) (fun r => ih r.1 (h r.1) r.2) (k x s)
/-- From bounds on each test to a bound on their sum, in real numbers. -/
theorem sum_real {Q : ℕ} {P e : ℕ → ℝ} {s x : ℕ → ℝ≥0∞} {A B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (h₁ : ∀ i, P i ≤ e i + A + (s i).toReal)
    (h₂ : ∀ i, s i ≤ .ofReal B + x i) (h₃ : ∑ i ∈ range Q, x i ≤ .ofReal D) : ∑ i ∈ range Q, P i ≤ D + ∑ i ∈ range Q, e i + Q * (A + B) := by
  have top (i) (hi : i ∈ range Q) : x i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((single_le_sum (fun _ _ => zero_le) hi).trans h₃)
  have a : ∑ i ∈ range Q, (x i).toReal ≤ D := by
    rw [← ENNReal.toReal_sum top]; exact ENNReal.toReal_le_of_le_ofReal hD h₃
  have b (i) (hi : i ∈ range Q) : P i ≤ e i + (A + B) + (x i).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, top i hi⟩) (h₂ i)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (top i hi), ENNReal.toReal_ofReal hB] at this
    linarith [h₁ i]
  have c := sum_le_sum b
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at c
  linarith
theorem foul_nonneg {ε ρ : ℝ} {β Q L h' m : ℕ} (ok : X.Ok ε) (h1 : X.luck ε < 1) (hρ : 0 ≤ ρ) :
    0 ≤ p.f * (ρ + β * X.luck ε) / (1 - X.luck ε) + (L * X.slip ε h' m + (Q - L : ℕ) * levy ε h' m) := by
  have hε : 0 ≤ ε := le_trans (by unfold MoulinCores.bits; positivity) ok.salts
  have l : 0 ≤ X.luck ε := by unfold Firm.luck MoulinCores.bits; positivity
  have s : 0 ≤ X.slip ε h' m := by unfold Firm.slip MoulinCores.bits; positivity
  have s' : 0 ≤ levy ε h' m := by unfold levy MoulinCores.bits; positivity
  exact add_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)

end RobustTables.Passes
