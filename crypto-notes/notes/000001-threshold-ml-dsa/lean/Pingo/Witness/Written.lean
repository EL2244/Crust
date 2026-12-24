import Pingo.Game.Written
import Pingo.Witness.Ramp
import Pingo.Engine.Witness.Fields
import Pingo.Scores.Twist.Main

/-! # Pingo: the premises of the figures with the loop can be met, and the cap is needed

On each row and for each set of at most `f` corrupt parties, the premises hold together with the printed strings, a field for the
engine and counts at the caps. Only the deal of zero pieces is shown to pass, so `R` has no bound here. -/
noncomputable section
namespace Pingo.Witness
open Classical Finset Real Common Common.Threshold Pingo.Coin Pingo.Looped

/-- The depth 14 with 1,048,640 trials serves each row. Each row has a listed depth, which serves it with `64 M` trials. -/
theorem ample_met : (∀ ρ ∈ rows, Ample ρ 14 1048640 ∧ ∃ k, (ρ, k) ∈ rows.zip depths) ∧
    ∀ x ∈ rows.zip depths, Ample x.1 x.2 (64 * (2 ^ x.2 + 1)) := by
  refine ⟨fun ρ row => ?_, fun x hx => ⟨⟨_, le_rfl, hx⟩, le_rfl⟩⟩
  obtain ⟨k, -, hk⟩ := (show ∀ r ∈ rows, ∃ k ∈ depths, (r, k) ∈ rows.zip depths by decide +kernel) ρ row
  exact ⟨⟨⟨k, (Game.Looped.depthsHold.2.1 _ hk).1, hk⟩, by norm_num⟩, k, hk⟩

/-- Each row has a field for the engine. -/
theorem arith_met {Γ : Family} (row : Γ.row ∈ rows) : ∃ κ : Arith Γ, κ.Fit :=
  have size := Coin.Proof.rowSizes.2 _ row
  ⟨{ K := Engine.Witness.Large, place := Engine.Witness.places (size.corrupt.2.2.2.trans (by norm_num)), node := Engine.Witness.node,
     bit := Engine.Witness.exists_bit.choose, le := size.active.2.1 },
    Engine.Witness.card_large, Engine.Witness.exists_bit.choose_spec, Engine.Witness.node_inj⟩

/-- Counts whose relayed form lies at the caps. -/
def full (h p : ℕ) : Budget := ⟨2 ^ 128 - 2 ^ 80, 2 ^ 80, h * 2 ^ 62, 2 ^ 77, 2 ^ 72, p * 2 ^ 64, h * 2 ^ 64⟩
theorem full_capped (h p : ℕ) : (full h p).relayed.Capped h p :=
  ⟨by norm_num [full, Budget.relayed], le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
/-- An adversary that gives a fixed output. -/
def idle {Γ : Family} (κ : Arith Γ) : Adversary (whole κ) (Forgery (types Γ)) := fun v =>
  pure ⟨holding v.1, ([], []), [], 0, fun _ => false⟩
theorem idle_covers {Γ : Family} (κ : Arith Γ) (N : Budget) : N.Covers (idle κ) := fun _ =>
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
theorem rate_of {α : Type} {deal : PMF α} {pass : α → Prop} (some : ∃ d ∈ deal.support, pass d) :
    ∃ R, (deal.toOuterMeasure {d | pass d}).toReal * R = 1 := ⟨_, mul_inv_cancel₀
  (ENNReal.toReal_ne_zero.2 ⟨event_ne_zero_iff.2 (some.imp fun _ h => h.symm), mean_ind _ _ ▸ mean_ind_ne_top _ _⟩)⟩

/-- The premises of `StockLoopedSized`, and so those of `WholeLooped`, hold together at both sets of caps. -/
theorem stock_written_met {ρ : Row} (row : ρ ∈ rows) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (h p : ℕ) :
    ∃ _ : Nonempty Scores.KeptWords, let K := allSets ρ.N ρ.f flat
    let Γ := design ρ (few_signers row) Scores.printed Unit ((given K.deal (AllPass ρ)).map Prod.swap)
    ∃ (x : K.ι) (R : ℝ) (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), 0 < ρ.active ∧ Ample ρ 14 1048640 ∧
      (∀ u A, #A = ρ.active → (A ∩ K.holders u).Nonempty) ∧ Disjoint (K.holders x) C ∧
      (K.deal.toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 ∧ κ.Fit ∧ (full h p).Covers A ∧ (full h p).relayed.Capped h p ∧
      Γ.Proper C (ownParts Γ C ()) (given K.deal (AllPass ρ)) ∧ Scores.Rotations Γ.tw (1 + 2 ^ (-21.5 : ℝ)) (2 ^ (-169.9 : ℝ)) := by
  have := Scores.printedHolds.1
  refine ⟨this, ?_⟩
  intro K Γ
  obtain ⟨x, -, -, -, some, -, -, meet, apart, pass, -⟩ := premises_met row few
  obtain ⟨R, rate⟩ := rate_of pass
  obtain ⟨κ, fit⟩ := arith_met (Γ := Γ) row
  exact ⟨x, R, κ, idle κ, some, (ample_met.1 ρ row).1, meet, apart, rate, fit, idle_covers κ _, full_capped h p,
    (Game.stockKey.1 ρ _ Scores.printed K C x row few Scores.printedHolds.2.1 meet apart pass).1, Scores.printedHolds.2.2⟩

/-- The premises of `RampLooped` hold together at both sets of caps. `ContinuousLooped` adds a range of widths alone. -/
theorem ramp_written_met {ρ : Row} (row : ρ ∈ rows) (ramp : ρ.key = .ramp) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (h p : ℕ) :
    ∃ _ : Nonempty Scores.KeptWords, let K := rampOf ρ
    let Γ := design ρ (few_signers row) Scores.printed Pair ((given (K.deal ρ flat) (AllPass ρ)).map Prod.swap)
    ∃ (U : Finset (Fin ρ.N)) (R : ℝ) (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), 0 < ρ.active ∧
      Ample ρ 14 1048640 ∧ C ⊆ U ∧ #U = ρ.f ∧ ((K.deal ρ flat).toOuterMeasure {d | AllPass ρ d}).toReal * R = 1 ∧ κ.Fit ∧
      (full h p).Covers A ∧ (full h p).relayed.Capped h p := by
  have := Scores.printedHolds.1
  refine ⟨this, ?_⟩
  intro K Γ
  obtain ⟨U, R, -, -, some, hC, hU, -, -, -, rate, -⟩ := ramp_met row ramp few
  obtain ⟨κ, fit⟩ := arith_met (Γ := Γ) row
  exact ⟨U, R, κ, idle κ, some, (ample_met.1 ρ row).1, hC, hU, rate, fit, idle_covers κ _, full_capped h p⟩

/-- Control: with a cap of at most `51 M` trials, the price alone passes the figure for the lack on each row. -/
theorem cap_needed : ∀ x ∈ Bound.lines, ∀ k n : ℕ, 0 < n → n ≤ 51 * (2 ^ k + 1) → ∀ Z : ℝ, 1 ≤ Z →
    (x.2.lack3 + 0.5) / 1000 < 2 ^ 72 * (Z * price k n - 1) := by
  intro x hx k n pos h Z hZ
  have l : (x.2.lack3 : ℝ) ≤ 261 := by exact_mod_cast (show ∀ x ∈ Bound.lines, x.2.lack3 ≤ 261 by decide) x hx
  obtain ⟨p, o⟩ := Game.Looped.one_le_price k pos
  have a : exp (-1) ^ 51 ≤ exp (-n / (2 ^ k + 1) : ℝ) := by
    rw [← exp_nat_mul, exp_le_exp, le_div_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 51 * (2 ^ k + 1) := by exact_mod_cast h
    push_cast; linarith
  have b : (0.36787944116 : ℝ) ^ 51 ≤ exp (-1) ^ 51 := pow_le_pow_left₀ (by norm_num) exp_neg_one_gt_d9.le _
  have c : (0.3 / 2 ^ 72 : ℝ) ≤ 0.36787944116 ^ 51 := by norm_num
  have d : 1 + 0.3 / 2 ^ 72 ≤ price k n := (le_div_iff₀ p).2 (by linarith [c.trans (b.trans a)])
  linarith [le_mul_of_one_le_left (zero_le_one.trans o) hZ]
end Pingo.Witness
