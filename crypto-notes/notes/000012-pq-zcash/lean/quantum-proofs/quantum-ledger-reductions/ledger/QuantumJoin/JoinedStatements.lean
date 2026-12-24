import QuantumJoin.EndToEnd
import QuantumJoin.KeyEndToEnd
/-! # The engine, block proof, payment proof and ledger joined: supply_bound_first, supply_bound_second and win_bound_form, end to end -/
open Finset Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace LedgerJoin.JoinResults
open QuantumRewinding QueryEngine BindingLedger BindingLedger.Par Run
variable {W X Y Pt K Rs Pl Key Wd Mx : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key]
  {π : Key → ℝ} {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {pl : X → Pl}

variable {Γ : ℕ} {β : Bg} {ϵ : ℝ} {S : ∀ κ, Seal (𝒯 κ) pl Γ β} {P : Key → Mx → Par Wd} {R : Run S P}
  (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) (hS : ∀ κ, (S κ).Ok ϵ)
/-- The word facts from invalid_col and charge_collides; two named slots cover Sup, Dbl, Dev. -/
alias W_all := Led.All.W
alias W_one := Led.One.W
alias W_charge := Run.charge_W
alias three_named := Out.three
alias names_exist := Out.names_exist
alias two_charged := Run.charge_count
/-- At real widths Find's outputs are collisions of H. -/
alias finds_on_H := LedH.finds
/-- The terms, for plugging in: 2^-63 (loose_le); false_lin for False; once_lin for False or Flag. -/
alias loose_le := Run.pr_bind
alias false_lin := Run.false_lin
alias once_lin := Run.once_lin
alias either_le := Run.either_le
/-- win_bound_form (three events) and key validity (W_key) as the engine uses it. -/
alias win_bound_form := KeyRoute.Run.win_bound_form
alias W_key := KeyRoute.Led.WK
/-- The finders of win_bound_form output collisions of H. -/
alias twin_on_H := KeyRoute.Led.twin
alias col_on_H := KeyRoute.col_H
include π0 π1 hS
/-- For any engine: the events excluded by no_equal_cm_no_sup; Sup, Dbl, Dev; all six down to Forge, Miss and a repeated coin. -/
theorem ledger_first : ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ (R.of κ w g).EvA) ≤
    kap β Γ (Fintype.card Y) ϵ + R.pLoose π + R.pFalse π + (R.colω π + R.col254 π) := first π0 π1 hS
theorem ledger_second (s : Bool) : ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ ((R.of κ w g).EvA ∨ (R.of κ w g).EvB)) ≤
    kap β Γ (Fintype.card Y) ϵ + R.pLoose π + R.pEither π s + (R.colω π + R.col254 π) := second π0 π1 hS s
theorem ledger_six (s : Bool) (Rev : Key → W → ℕ → Prop) (J : ∀ κ a, W → Job (P κ a)) (frz : Key → W → (Pt → Vl K k Rs) → Prop)
    (hf : ∀ κ b, (S κ).Pi b → frz κ b.1.1 b.2 → (J κ _ b.1.1).Frz (R.view κ b) (Rev κ b.1.1) ∧
      ((J κ _ b.1.1).Shown (R.view κ b) (fun _ => True) → (J κ _ b.1.1).Shown (R.view κ b) (· ∈ (R.out κ _ b.1.1).slots))) :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ ((R.of κ w g).EvA ∨ (R.of κ w g).EvB ∨
      Lost (R.of κ w g).A (R.of κ w g).lg (R.of κ w g).ch ∨ (R.of κ w g).EvT (Rev κ w) ∨ frz κ w g)) ≤
    kap β Γ (Fintype.card Y) ϵ + R.pLoose π + R.pEither π s +
      (pr π 𝒯 (fun κ b => (R.view κ b).Clr ((J κ _ b.1.1).wide (R.view κ b)) ((J κ _ b.1.1).short (R.view κ b))) +
      (pr π 𝒯 (fun κ b => (R.view κ b).Forge (Rev κ b.1.1)) + (pr π 𝒯 (fun κ b => Miss (R.view κ b).A (R.view κ b).lg) +
       pr π 𝒯 fun κ b => (J κ _ b.1.1).Repeat (R.view κ b)))) :=
  all_events π0 π1 hS s Rev J frz hf
variable {m : ℕ} {D : Key → RealWidths.Free m} {R : Run S fun κ => (D κ).par} (u : ∀ E, share (fun v => E (R.μ v)) = share E)
  {ν : QueryEngine.Num} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {L : ∀ κ, LedH (U κ).M (D κ)} (E : Engine π ν U)
  (a : R.All U fun κ => (L κ).led) (x : ν.Xb = 0) {y : ℝ} (l : Lin ν y)
section
include u E a x l
/-- First bound at real widths, on the linear bound: eps_a. -/
theorem supply_bound_first : ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ (R.of κ w g).EvA) ≤ kap β Γ (Fintype.card Y) ϵ +
    1 / 2 ^ 63 + (ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2) + (R.colω π + R.col254 π) :=
  (first π0 π1 hS).trans (by linarith [pr_bind π0 π1 D R u, Run.false_lin π0 π1 E a x l])
/-- Second bound: Sup, Dbl or Dev has chance at most eps_a + eps_1, with N0' = 2 and delta_W = 2^-63. -/
theorem supply_bound_second {ν' : QueryEngine.Num} {s y'} (A : Again π ν ν' (R.charge (fun κ => (L κ).led) s)) (mat : R.Mat U fun κ => (L κ).led)
    (nm : ∀ κ a w, (R.out κ a w).Names) (x' : ν'.Xb = 1 / 2 ^ 63) (l' : Lin ν' y') :
    ∑ κ, π κ * (𝒯 κ).Pr (fun w g => (S κ).acc w g ∧ (R.of κ w g).Three) ≤ kap β Γ (Fintype.card Y) ϵ + 1 / 2 ^ 63 +
      (ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2) + (R.colω π + R.col254 π) + ν'.ph y' / (1 - ν'.P.δ) ^ 2 :=
  have p := pr_bind π0 π1 D R u
  (Run.three π0 π1 hS s nm).trans (by
    linarith [Run.once_lin π0 π1 E a x A mat (p.trans x'.ge) (fun κ a w => (nm κ a w).1) l l'])
end
end LedgerJoin.JoinResults
