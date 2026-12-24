import Refine.RimeEarned.Proof.Round.Pick
import Refine.RimeEarned.Proof.Params
/-! # Rounding to a grid -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar rime_earned rime_earned.capped RimeCapped Fips204 Finset ControlFlow
set_option linter.unusedSectionVars false
open Fx
variable [rime_earned.Ext] {x : params.Row} {ρ : Row}

theorem Fx.coarse_grid {w : params.Row} {r : RimeCapped.Row} (ok1 : Covers r) (hl : w.l.val = r.L) (hb : w.ba.val = r.bA)
    (hh : w.ha.val = r.hA) (hc : w.ca.val = r.cA) : round.Grid.coarse w ⦃ (IsGrid · r.coarse) ⦄ := by
  obtain ⟨ok1, -, b, l, -⟩ := ok1
  have l : 16 ≤ r.L ∧ r.L ≤ 32 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at l; omega
  have el : (core.convert.num.FromU64U32.from w.l).val = r.L := (core.convert.num.FromU64U32.from_val_eq _).trans hl
  unfold round.Grid.coarse params.Row.coarse_step
  simp only [lift, bind_tc_ok]
  refine spec_bind (U64.mul_spec (by rw [el]; simp [U64.max, U64.numBits]; omega)) fun p hp => ?_
  refine spec_bind (U32.div_spec _ (by omega)) fun s hs => ?_
  refine spec_bind (shl _ _ 113 rfl (by omega)) fun k hk => ?_
  rw [up, hb, Nat.mod_eq_of_lt (by omega)] at hk
  refine new_spec ok1 _ _ _ _ _ _ _ ?_
  rw [hp, el, core.convert.num.FromU64U32.from_val_eq, hs, cell_val, hl, hh, hc, hk]; rfl
theorem coarse_spec (h : IsRow x ρ) : round.Grid.coarse x ⦃ (IsGrid · ρ.coarse) ⦄ := coarse_grid (grids_ok ρ h.1).1 h.l h.ba h.ha h.ca
theorem Fx.wide_eq (x : params.Row) : params.Row.wide x = ok { x with ba := x.bw, l := x.l0, ha := x.hw, ca := x.cw } := by
  obtain ⟨y, e, rfl⟩ := spec_imp_exists (row_clone_spec x)
  unfold params.Row.wide
  rw [e, bind_tc_ok]
theorem Fx.wide_spec (h : IsRow x ρ) {w} (hw : params.Row.wide x = ok w) : round.Grid.coarse w ⦃ (IsGrid · ρ.wide.coarse) ⦄ := by
  have : params.Row.wide x ⦃ r => r = { x with ba := x.bw, l := x.l0, ha := x.hw, ca := x.cw } ⦄ := by rw [wide_eq, spec_ok]
  rw [hw, spec_ok] at this
  subst this
  exact coarse_grid (grids_ok ρ h.1).2.1 h.l0 h.bw h.hw h.cw
theorem fine_spec (h : IsRow x ρ) : round.Grid.fine x ⦃ (IsGrid · ρ.fine) ⦄ := by
  obtain ⟨-, -, ok2, -, hd⟩ := grids_ok ρ h.1
  have hl := h.sizes.L; have hr := h.sizes.L'; have hb := h.sizes.b
  have hD : ρ.bB * ρ.dB < 2 ^ 30 := ok2.1.2.2.2.2.2.1
  have m : ρ.L * ρ.L' ≤ 32 * 4 := Nat.mul_le_mul hl.2 hr.2
  unfold round.Grid.fine
  simp only [lift, bind_tc_ok]
  refine spec_bind (U32.mul_spec (by rw [h.l, h.ratio]; simp [U32.max, U32.numBits]; omega)) fun i hi => ?_
  rw [h.l, h.ratio] at hi
  refine spec_bind (U64.mul_spec (by rw [core.convert.num.FromU64U32.from_val_eq]; simp [U64.max, U64.numBits]; omega)) fun p hp => ?_
  refine spec_bind (fine_step_spec h) fun s hs => ?_
  refine spec_bind (U64.mul_spec (by rw [core.convert.num.FromU64U32.from_val_eq, hs, h.bb]; simp [U64.max, U64.numBits]; omega))
    fun d hd' => ?_
  refine spec_bind (U64.sub_spec (by rw [h.bb, h.ba]; omega)) fun e he => ?_
  have he : e.val = ρ.bB - ρ.bA := by rw [he.1, h.bb, h.ba]
  refine spec_bind (power_over_spec _ (he ▸ hd)) fun k hk => ?_
  refine new_spec ok2 _ _ _ _ _ _ _ ?_
  rw [hp, hd', core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq, hi, hs, h.bb, h.hb, h.cb, hk, he,
    RimeCapped.Row.fine, Nat.mul_assoc]; rfl
theorem coarse_returns (h : IsRow x ρ) : ∃ y, round.Grid.coarse x = ok y := (spec_imp_exists (coarse_spec h)).imp fun _ e => e.1
theorem fine_returns (h : IsRow x ρ) : ∃ y, round.Grid.fine x = ok y := (spec_imp_exists (fine_spec h)).imp fun _ e => e.1
/-- y is the grid of row 0. -/
def IsWide (x : params.Row) (y : round.Grid) : Prop := ∃ w, params.Row.wide x = ok w ∧ round.Grid.coarse w = ok y
theorem wide_returns (h : IsRow x ρ) : ∃ w y, params.Row.wide x = ok w ∧ round.Grid.coarse w = ok y :=
  have ⟨y, e, _⟩ := spec_imp_exists (wide_spec h (wide_eq x))
  ⟨_, y, wide_eq x, e⟩
theorem IsWide.grid {y} (hy : IsWide x y) (h : IsRow x ρ) : IsGrid y ρ.wide.coarse := by
  obtain ⟨w, e, e'⟩ := hy
  have := wide_spec h e
  rwa [e', spec_ok] at this
theorem IsGroup.wide {gx g} (h : IsGroup gx g) : IsGrid gx.wide g.ρ.wide.coarse :=
  IsWide.grid ⟨_, wide_eq _, by have := h.tables.1; rwa [wide_eq, bind_tc_ok] at this⟩ h.row
theorem IsGroup.coarse {gx g} (h : IsGroup gx g) : IsGrid gx.coarse g.ρ.coarse := by
  have := coarse_spec h.row
  rwa [h.tables.2.1, spec_ok] at this
/-- The flag is 1 if Round fails, and else 0 beside the number of the point. -/
def Rounded (o : Option ℤ) (k : I32) (fail : U64) : Prop := match o with | none => fail.val = 1 | some v => fail.val = 0 ∧ k.val = v
theorem Fx.round_coarse {r : RimeCapped.Row} (h : Covers r) {y} (hy : IsGrid y r.coarse) (A : U64) (U : U128) (hA : A.val < q)
    (hU : U.val < 2 ^ 96) : round.Grid.round y A U ⦃ k fail => Rounded (r.coarse.round A.val U.val) k fail ⦄ :=
  round_spec hy h.1 A U (hA.trans_eq h.2.1.symm) hU
theorem round_fine_spec (h : IsRow x ρ) {y} (hy : round.Grid.fine x = ok y) (A : U64) (U : U128) (hA : A.val < ρ.bB * q) (hU : U.val < 2 ^ 96) :
    round.Grid.round y A U ⦃ k fail => Rounded (ρ.fine.round A.val U.val) k fail ⦄ := by
  obtain ⟨-, -, ok2, e, -⟩ := grids_ok ρ h.1
  have := fine_spec h
  rw [hy, spec_ok] at this
  exact round_spec this ok2 A U (e ▸ hA) hU
/-- The point lies among the 2 h points around the centre. -/
theorem round_range (Γ : Grid) {A U : ℕ} {k : ℤ} (h : Γ.round A U = some k) :
    (min (A / Γ.D) (Γ.N - 1) : ℕ) - (Γ.h : ℤ) < k ∧ k ≤ (min (A / Γ.D) (Γ.N - 1) : ℕ) + (Γ.h : ℤ) := by
  simp only [Grid.round] at h
  generalize hx : Finset.card _ = n at h
  have : n ≤ 2 * Γ.h := hx ▸ (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  split at h; · cases h
  cases h
  generalize min (A / Γ.D) (Γ.N - 1) = k0
  split <;> omega
end Refine.RimeEarned
