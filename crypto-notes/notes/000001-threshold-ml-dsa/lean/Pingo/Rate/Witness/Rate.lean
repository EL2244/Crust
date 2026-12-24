import Pingo.Rate.MainPrograms
import Pingo.Witness.Written

/-! # The premises of the claims with a number for the rate can be met, and the check refuses some deals -/
noncomputable section
namespace Pingo.Rate.Witness
open Classical Finset Real Common Common.Threshold Common.Spectrum Coin Looped Ramp Pingo.Witness

theorem some_pass {α : Type} {p : PMF α} {E : α → Prop} {R : ℝ} (h : 1 ≤ (p.toOuterMeasure {d | E d}).toReal * R) :
    ∃ d ∈ p.support, E d :=
  (event_ne_zero_iff.1 fun (z : p.toOuterMeasure {d | E d} = 0) => by rw [z] at h; norm_num at h).imp fun _ h => h.symm

/-- On each row on a ramp and for each set of at most `f` corrupt parties, the premises of the claims hold together at both sets of caps,
for each family on the row, and some deal passes under each form of rule and test. -/
theorem ramp_premises {ρ : Row} (row : ρ ∈ rows) (ramp : ρ.key = .ramp) {C : Finset (Fin ρ.N)} (few : #C ≤ ρ.f) (h p : ℕ) :
    Nonempty Scores.KeptWords ∧ ρ.T < prime ∧ 0 < ρ.active ∧ Ample ρ 14 1048640 ∧ (∃ U, C ⊆ U ∧ #U = ρ.f) ∧
    (∃ d ∈ ((rampOf ρ).deal ρ (rampRule ρ)).support, AllPass ρ d) ∧ (∃ d ∈ ((rampOf ρ).deal ρ (rampRule ρ)).support, AllRanged ρ d) ∧
    (∃ d ∈ ((rampOf ρ).deal ρ (Ramp.program ρ (1024 * scale ρ))).support, Spreads ρ d) ∧ (full h p).relayed.Capped h p ∧
    ∀ Γ : Family, Γ.row = ρ → ∃ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit ∧ (full h p).Covers A := by
  obtain ⟨U, -, -, -, some, hC, hU, -⟩ := ramp_met row ramp few
  have rate := (rampRate ρ row ramp).1
  refine ⟨Scores.printedHolds.1, few_signers row, some, (ample_met.1 ρ row).1, ⟨U, hC, hU⟩, some_pass rate,
    some_pass (rangedRate ρ row ramp),
    some_pass ((Ramp.Proof.same_rate row (Game.Ramp.checks ρ row ramp).2.2.1.1).symm ▸ rate), full_capped h p, fun Γ e => ?_⟩
  obtain ⟨κ, fit⟩ := arith_met (Γ := Γ) (e ▸ row)
  exact ⟨κ, idle κ, fit, idle_covers κ _⟩

/-- The same on the row of stock pieces, which is one of the rows. -/
theorem stock_premises : (∃ ρ ∈ rows, ρ.key = .stock) ∧ ∀ ρ ∈ rows, ρ.key = .stock → ∀ C : Finset (Fin ρ.N), #C ≤ ρ.f → ∀ h p : ℕ,
    Nonempty Scores.KeptWords ∧ ρ.T < prime ∧ 0 < ρ.active ∧ Ample ρ 14 1048640 ∧ (∃ x : Sets ρ.N ρ.f, C ⊆ x.1) ∧
    (∃ d ∈ (stockPieces ρ).deal.support, AllPass ρ d) ∧ (full h p).relayed.Capped h p ∧
    ∀ Γ : Family, Γ.row = ρ → ∃ (κ : Arith Γ) (A : Adversary (whole κ) (Forgery (types Γ))), κ.Fit ∧ (full h p).Covers A := by
  refine ⟨by decide, fun ρ row stock C few h p => ?_⟩
  have size := Coin.Proof.rowSizes.2 ρ row
  have := size.active; have := size.corrupt
  obtain ⟨U, hC, -, hU⟩ := exists_subsuperset_card_eq (subset_univ C) few (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨Scores.printedHolds.1, few_signers row, by omega, (ample_met.1 ρ row).1, ⟨⟨U, hU⟩, hC⟩, some_pass (stockRate ρ row stock),
    full_capped h p, fun Γ e => ?_⟩
  obtain ⟨κ, fit⟩ := arith_met (Γ := Γ) (e ▸ row)
  exact ⟨κ, idle κ, fit, idle_covers κ _⟩

/-- A rest with the one coefficient `c`. -/
def spike (c : ℝ) (j : Fin 11) (t : Fin 256) : ℝ := if j = 0 ∧ t = 0 then c else 0
theorem value_spike (c : ℝ) (j : Fin 11) (k : Fin 256) : Glaze.value (spike c j) k = if j = 0 then (c : ℂ) else 0 := by
  unfold Glaze.value spike
  split_ifs with h
  · rw [sum_eq_single 0] <;> simp +contextual [h]
  · simp [h]
theorem spike_fails (share) (κ : Fin 128 → ℤ) : ¬Part.Passes (rowAt 0) ⟨share, spike 10000, κ⟩ := by
  rintro ⟨-, -, low, top⟩
  set R := Part.checked (rowAt 0) ⟨share, spike 10000, κ⟩
  have v1 : (variances (rowAt 0)).1 = 4408333333 := by norm_num [variances, rowAt, rows]
  have v2 : (variances (rowAt 0)).2 = 131095094 := by norm_num [variances, rowAt, rows]
  have load (j) : R.load j = 10000 ^ 2 / 4408333333 := by
    unfold Glaze.Checked.load
    rw [sum_eq_single 0]
    · simp [R, Part.checked, value_spike, v1]
    · intro p _ h; simp [R, Part.checked, value_spike, h]
    · simp
  have res : R.reserve = max (1200 ^ 2 / 131095094) (32 * 1183 ^ 2 / 4408333333) := by simp [R, Part.checked, v1, v2]
  have r1 : R.reserve ≤ 1 / 2 := res ▸ max_le (by norm_num) (by norm_num)
  have r2 : 0 ≤ R.reserve := res ▸ le_max_of_le_left (by norm_num)
  have k (j) : (0.022 : ℝ) ≤ R.kappaSq j := le_trans (by rw [load, le_div_iff₀ (by linarith)]; nlinarith) (low j)
  have a := (Glaze.Proof.avg_const 0.022).ge.trans (Glaze.Proof.avg_mono k)
  have s : 0 ≤ Glaze.sd R.kappaSq := sqrt_nonneg _
  have l : R.len ≤ 0.07 := by
    show ((398162 : ℕ) : ℝ) / varpi ≤ _
    rw [div_le_iff₀ Squares.varpi_pos]; push_cast; linarith [varpi_mem.1]
  have l0 : 0 ≤ R.len := div_nonneg (Nat.cast_nonneg _) Squares.varpi_pos.le
  nlinarith

theorem spike_passes {c : ℝ} (h : c ^ 2 ≤ 129 ^ 2) (grid : ∃ n : ℤ, (1024 * scale (rowAt 0) : ℕ) * c = n) (share) :
    Part.Passes (rowAt 0) ⟨share, spike c, rampRule (rowAt 0) (spike c)⟩ := by
  have row : rowAt 0 ∈ rows := by decide
  have hw := (Squares.rowsWide_proof _ row).1
  have hq : reserveQ (rowAt 0) ≤ 1 / 2 := by decide +kernel
  refine passes_of_ideal (η := 0) (y := spike c) (D := 1024 * scale (rowAt 0)) row hq (by decide +kernel)
    (fun j t => by unfold spike; split_ifs; exacts [by exact_mod_cast grid, ⟨0, by simp⟩]) (fun j t => by simp) (by decide +kernel) ?_ share
  have g := gain_mem hw (by rw [reserve_eq]; simpa using (Rat.cast_le (K := ℝ)).2 hq)
  have ω := Squares.reserve_mem hw
  have e (k) : Rate.spectrum (rowAt 0) (spike c) k = c ^ 2 / 4408333333 := by
    rw [Rate.spectrum, sum_eq_single 0 (fun j _ h => by simp [value_spike, h]) (by simp)]
    simp [value_spike, show Squares.variance (rowAt 0) false = 4408333333 by decide +kernel]
  simp only [Ideal, stat, e]
  set m := max (c ^ 2 / 4408333333) ((2 : ℝ)⁻¹ ^ 20 * (1 - Squares.reserve (rowAt 0)))
  have m1 : m ≤ 4 / 10 ^ 6 := max_le (by rw [div_le_iff₀ (by norm_num)]; linarith) (by nlinarith [ω.1])
  have m0 : 0 ≤ m := le_max_of_le_left (by positivity)
  rw [show (∑ _j : Fin 128, m) / 128 = m by simp, show ((rowAt 0).Bt : ℝ) = 398162 from rfl]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, zero_div, sqrt_zero, mul_zero, add_zero]
  nlinarith [g.2, g.1]

/-- The draw with this coefficient in the piece of `V` and zeros elsewhere. -/
def lone {ρ : Row} {K : Ramp} (V : Sets ρ.N (ρ.active - 1)) (c : ℤ) : K.Draw ρ :=
  ⟨fun W => if W = V then (fun i => if i.val = 0 then 1024 * c else 0, 0) else 0, 0⟩
theorem lone_rest {ρ : Row} {K : Ramp} (shape : Shape) (V : Sets ρ.N (ρ.active - 1)) (c : ℤ) (i A) :
    ((lone V c : K.Draw ρ).part shape i A).rest = spike (if i ∉ V.1 then c / #(A \ V.1) else 0) := funext₂ fun p k => by
  have e : Pieces.coeff (fun i => if i.val = 0 then 1024 * c else 0, 0) p k = if p = 0 ∧ k = 0 then 1024 * c else 0 := by
    unfold Pieces.coeff
    split_ifs with h h' h'
    · simp [h'.1, h'.2]
    · exact if_neg fun (e : 256 * p.val + k.val = 0) => h' ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
    · simp [h'.1] at h
    · rfl
  simp only [lone, Draw.part, Pi.zero_apply, smul_zero, sum_const_zero, Game.Ramp.coeff_zero]
  rw [sum_filter, sum_eq_single V (fun W _ e => by rw [if_neg e, Game.Ramp.coeff_zero]; simp) (by simp), if_pos rfl, e, spike]
  split_ifs <;> simp <;> field_simp
theorem all_draws (d : (rampOf (rowAt 0)).Draw (rowAt 0)) : d ∈ ((rampOf (rowAt 0)).draw (rowAt 0)).support := by
  have any {x : ℕ × ℕ} (h1 : 0 < x.1) (h2 : 0 < x.2) (v) : wide x v ≠ 0 := by
    rw [wide, Gauss.gauss₂_apply]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
      (prod_ne_zero_iff.2 fun _ _ => (Gauss.gauss_pos (by positivity) ..).ne')
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨d.piece, ?_, (PMF.mem_support_bind_iff _ _ _).2 ⟨d.est, ?_, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => any (by decide) (by decide) _
  · rw [PMF.mem_support_iff, indep_apply]
    exact prod_ne_zero_iff.2 fun G _ => (PMF.mem_support_map_iff _ _ _).2 ⟨d.est G - _, any (by decide) (by decide) _, add_sub_cancel _ _⟩
theorem lone_at (shape : Shape) (c : ℤ) : ∃ (V : Sets (rowAt 0).N ((rowAt 0).active - 1)) (A : Finset _) (i : _), #A = (rowAt 0).active ∧ i ∈ A ∧
    ((lone V c : (rampOf (rowAt 0)).Draw _).store shape i A) = ⟨((lone V c : (rampOf (rowAt 0)).Draw _).part shape i A).share, spike c,
      shape (spike c)⟩ := by
  let V : Sets (rowAt 0).N ((rowAt 0).active - 1) := ⟨({0, 1} : Finset (Fin 5)), by decide⟩
  obtain ⟨i, hi⟩ : ∃ i, i ∉ V.1 := ⟨(2 : Fin 5), (by decide : (2 : Fin 5) ∉ ({0, 1} : Finset (Fin 5)))⟩
  have r := lone_rest (K := rampOf (rowAt 0)) shape V c i (insert i V.1)
  rw [if_pos hi, insert_sdiff_of_notMem _ hi, Finset.sdiff_self, insert_empty_eq, card_singleton, Nat.cast_one, div_one] at r
  exact ⟨V, _, i, by rw [card_insert_of_notMem hi, V.2]; rfl, mem_insert_self _ _,
    (if_pos (mem_insert_self _ _)).trans (congrArg (fun y => Part.mk _ y (shape y)) r)⟩

/-- Control: on the first row the dealer can draw a deal that fails under every rule for `κ`, so the rate is below 1. -/
theorem some_deal_fails (shape : Shape) : ∃ d ∈ ((rampOf (rowAt 0)).deal (rowAt 0) shape).support, ¬AllPass (rowAt 0) d := by
  obtain ⟨V, A, i, hA, hi, e⟩ := lone_at shape 10000
  exact ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨lone V 10000, all_draws _, rfl⟩, fun pass =>
    spike_fails _ _ (by exact_mod_cast (congrArg (Part.Passes (rowAt 0)) e).mp (pass A hA i hi))⟩

/-- Control: the test of range refuses a deal that passes the key check. -/
theorem range_refuses : ∃ d ∈ ((rampOf (rowAt 0)).deal (rowAt 0) (rampRule (rowAt 0))).support, AllPass (rowAt 0) d ∧ ¬AllRanged (rowAt 0) d := by
  obtain ⟨V, A, i, hA, hi, e⟩ := lone_at (rampRule (rowAt 0)) 129
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨lone V 129, all_draws _, rfl⟩, fun A hA i hi => ?_, fun r => ?_⟩
  · have r := lone_rest (K := rampOf (rowAt 0)) (rampRule (rowAt 0)) V 129 i A
    have g := (rest_near hi hA (rampRule (rowAt 0)) (lone V 129 : (rampOf (rowAt 0)).Draw _) 0 0).1
    rw [r, spike, if_pos ⟨rfl, rfl⟩] at g
    refine (congrArg (Part.Passes (rowAt 0)) ((if_pos hi).trans (congrArg (fun y => Part.mk _ y (rampRule _ y)) r))).mpr
      (spike_passes ?_ g _)
    split_ifs
    · norm_num
    · refine pow_le_pow_left₀ (by positivity) ?_ 2
      rcases Nat.eq_zero_or_pos #(A \ V.1) with h | h
      · rw [h]; norm_num
      · exact (div_le_self (by norm_num) (by exact_mod_cast h)).trans_eq (by norm_num)
  · have := (congrArg Ranged e).mp (r A hA i hi).2 0 0
    norm_num [spike] at this

theorem flat_fails (share) (κ : Fin 128 → ℤ) : ¬Part.Passes (rowAt 10) ⟨share, fun _ _ => 40 / 3, κ⟩ := by
  rintro ⟨-, -, low, top⟩
  set R := Part.checked (rowAt 10) ⟨share, fun _ _ => 40 / 3, κ⟩
  have v1 : (variances (rowAt 10)).1 = 3852083333 := by norm_num [variances, rowAt, rows]
  have v2 : (variances (rowAt 10)).2 = 152095094 := by norm_num [variances, rowAt, rows]
  have res : R.reserve = max (1200 ^ 2 / 152095094) (32 * 1183 ^ 2 / 3852083333) := by simp [R, Part.checked, v1, v2]
  have r1 : R.reserve ≤ 1 / 2 := res ▸ max_le (by norm_num) (by norm_num)
  have r2 : 0 ≤ R.reserve := res ▸ le_max_of_le_left (by norm_num)
  have k (j) : ‖Glaze.value (fun _ => (40 / 3 : ℝ)) j‖ ^ 2 / 152095094 ≤ R.kappaSq j := by
    have a : ‖Glaze.value (R.poly 10) j‖ ^ 2 / R.dev 10 ^ 2 ≤ R.load j :=
      single_le_sum (f := fun p => ‖Glaze.value (R.poly p) j‖ ^ 2 / R.dev p ^ 2) (fun _ _ => by positivity) (mem_univ 10)
    rw [show R.dev 10 ^ 2 = 152095094 by simp [R, Part.checked, v2]] at a
    have l0 : 0 ≤ R.load j := le_trans (by positivity) a
    exact a.trans (le_trans (by rw [le_div_iff₀ (by linarith)]; nlinarith) (low j))
  have a : (0.000299 : ℝ) ≤ Glaze.avg R.kappaSq := by
    refine le_trans ?_ (Glaze.Proof.avg_mono k)
    have p := Glaze.Proof.avg_value_sq (fun _ => (40 / 3 : ℝ))
    unfold Glaze.avg at p ⊢
    rw [← sum_div, div_right_comm, p]; simp; norm_num
  have s : 0 ≤ Glaze.sd R.kappaSq := sqrt_nonneg _
  have l : R.len ≤ 0.107 := by
    show ((641416 : ℕ) : ℝ) / varpi ≤ _
    rw [div_le_iff₀ Squares.varpi_pos]; push_cast; linarith [varpi_mem.1]
  have l0 : 0 ≤ R.len := div_nonneg (Nat.cast_nonneg _) Squares.varpi_pos.le
  nlinarith
/-- Control: on the row of stock pieces, some deal fails under each rule for `κ`. The proof takes all coefficients 4. -/
theorem stock_deal_fails (shape : Shape) : ∃ d ∈ (allSets (rowAt 10).N (rowAt 10).f shape).deal.support, ¬AllPass (rowAt 10) d := by
  let four : Pair := (fun _ => 4, fun _ => 4)
  have box (n : ℕ) : (fun _ => 4) ∈ (boxInt n (-4) 8).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => 8, PMF.mem_support_uniformOfFintype _, rfl⟩
  have key : four ∈ Stock.key.support := (PMF.mem_support_bind_iff _ _ _).2 ⟨_, box 5, (PMF.mem_support_bind_iff _ _ _).2
    ⟨_, box 6, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩
  refine ⟨_, (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => four, ?_, rfl⟩, fun pass => ?_⟩
  · rw [PMF.mem_support_iff, indep_apply]; exact prod_ne_zero_iff.2 fun _ _ => key
  let A : Finset (Fin 5) := {0, 1, 2}
  have hA : #A = 3 := by decide
  have hi : (0 : Fin 5) ∈ A := by decide
  have h : ((allSets 5 2 shape).part (fun _ => four) 0 A).Passes (rowAt 10) := pass A hA (0 : Fin 5) hi
  have e : ((allSets 5 2 shape).part (fun _ => four) 0 A).rest = fun _ _ => 40 / 3 := funext₂ fun p t => by
    have c : Pieces.coeff four p t = 4 := by unfold Pieces.coeff; split_ifs <;> rfl
    show ∑ U : Sets 5 2 with (0 : Fin 5) ∈ U.1ᶜ, (Pieces.coeff four p t : ℝ) / #(A ∩ U.1ᶜ) = _
    rw [sum_filter, c, sum_congr rfl (g := fun U => 4 * (held A 0 U : ℝ)⁻¹) fun U _ => by
      simp only [held]; split_ifs <;> simp [div_eq_mul_inv], sum_held hA hi fun x => 4 * x]
    norm_num
  exact flat_fails _ _ ((congrArg (fun y => Part.Passes (rowAt 10) ⟨_, y, _⟩) e).mp h)

/-- Control on the method: on the fifth row the computed shells are refused for variances that are 1% larger, and for a bound that is 1%
smaller. -/
theorem certificate_refuses : let ρ := rowAt 4; let v := restVar ρ; let c := certOf ρ
    c.check ρ (1.01 * v.1) (1.01 * v.2) = false ∧ Cert.check { c with ε := 0.99 * c.ε } ρ v.1 v.2 = false := by decide +kernel
end Pingo.Rate.Witness
