import Refine.MoulinHelped.Core.Proof.Statistic.Base
import Refine.MoulinHelped.Core.Proof.Statistic.Out
open Refine.Moulin Moulin
namespace Refine.Helped.Gate
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_core
open Refine.Moulin.Steer (map_ofFn)

theorem shift_spec (x : U64) (h : x.val < 128) : x <<< dist.CELL_LOG ⦃ r => r.val = 2 ^ 37 * x.val ⦄ := by
  unfold dist.CELL_LOG
  refine spec_mono (U64.ShiftLeft_spec x 37#u32 (by decide)) fun r e => ?_
  rw [e.1, Nat.shiftLeft_eq, Nat.mul_comm, show (37#u32).val = 37 from rfl]
  exact Nat.mod_eq_of_lt (by rw [U64.size_eq]; omega)
theorem ends_spec (j : Usize) (hj : j.val < 120) :
    statistic.ends j ⦃ r => nats r.val = [2 ^ 37 * j.val, min (2 ^ 37 * j.val + 2 ^ 37) P - 1] ⦄ := by
  have c : (UScalar.cast .U64 j).val = j.val := by scalar_tac
  unfold statistic.ends
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (shift_spec _ (by omega)) fun lo e1 => spec_bind (shift_spec _ (by decide)) fun one e2 => ?_
  rw [c] at e1
  replace e2 : one.val = 2 ^ 37 := e2
  refine spec_bind (U64.add_spec (by rw [U64.max_eq]; omega)) fun next e3 => spec_bind modulus_spec fun p hp => ?_
  refine spec_bind (Pₘ := fun x : U64 => x.val = min next.val P) ?_ fun x hx => ?_
  · split <;> rename_i d <;> rw [UScalar.lt_equiv, hp] at d
    · exact (spec_ok _).2 (min_eq_left d.le).symm
    · exact spec_mono modulus_spec fun y hy => hy.trans (min_eq_right (not_lt.1 d)).symm
  · refine spec_bind (U64.sub_spec (x := x) (y := 1#u64) ?_) fun hi e4 => (spec_ok _).2 ?_
    · rw [hx]; exact le_min (by show 1 ≤ _; omega) (by decide)
    · show [lo.val, hi.val] = _
      rw [e4.1, hx, e3, e1, e2]; rfl
theorem wide64 (x : U64) (h : x.val < 2 ^ 62) : ((UScalar.hcast .I64 x).val : Fp) = (x.val : ℕ) := by
  have : (UScalar.hcast .I64 x).val = x.val := by
    simpa only [Std.lift, spec_ok] using UScalar.hcast_inBounds_spec .I64 x (by scalar_tac)
  rw [this, Int.cast_natCast]

theorem pair {a : Array U64 2#usize} {x y : ℕ} (h : nats a.val = [x, y]) :
    (a.index_usize 0#usize ⦃ v => v.val = x ⦄) ∧ (a.index_usize 1#usize ⦃ v => v.val = y ⦄) :=
  have g := (map_ofFn _ _ ![x, y]).1 h
  ⟨spec_mono (Steer.array_get _ _ (by decide)) fun _ e => e ▸ g.2 0, spec_mono (Steer.array_get _ _ (by decide)) fun _ e => e ▸ g.2 1⟩
theorem ends_small {j : ℕ} (h : j < 120) : 2 ^ 37 * j < 2 ^ 62 ∧ min (2 ^ 37 * j + 2 ^ 37) P - 1 < 2 ^ 62 :=
  ⟨by omega, (Nat.sub_le ..).trans_lt ((min_le_left ..).trans_lt (by omega))⟩
theorem admitted_iff {r : Row} {x : Fp} {j up dn : ℕ} (eu : up = (x - (2 ^ 37 * j : ℕ)).val)
    (ed : dn = (x - (min (2 ^ 37 * j + 2 ^ 37) P - 1 : ℕ)).val) : Admitted r x j ↔ r.wlo ≤ dn ∧ dn ≤ up ∧ up < r.whi := by
  subst eu ed; rfl

/-- admitted marks the cells that the opened statistic admits. -/
theorem admitted_spec {k : params.Params} {r : Row} (h : RowIs k r) {gv : U64} {x : Fp} (hx : gv.val = x.val) :
    statistic.admitted k gv ⦃ a => ∀ j < 120, (a.val[j]! = true ↔ Admitted r x j) ⦄ := by
  unfold statistic.admitted statistic.admitted_loop
  refine Rust.range_loop _ 120 (fun i (a : Array Bool 120#usize) => ∀ j < i, (a.val[j]! = true ↔ Admitted r x j)) _ _ _
    (by unfold dist.CELLS; rfl) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
  · intro j it it' a hj e ha
    simp only [statistic.admitted_loop.body, e, bind_tc_ok, field.Fp.value, Std.lift]
    refine spec_bind (ends_spec j hj) fun ends he => ?_
    refine spec_bind (pair he).1 fun lo e0 => ?_
    refine spec_bind (Fips.small_p _) fun f ef => spec_bind (Fips.sub_p hx ef) fun up eu => ?_
    refine spec_bind (pair he).2 fun hi e1 => ?_
    refine spec_bind (Fips.small_p _) fun g eg => spec_bind (Fips.sub_p hx eg) fun dn ed => ?_
    rw [wide64 _ (e0.trans_lt (ends_small hj).1), e0] at eu
    rw [wide64 _ (e1.trans_lt (ends_small hj).2), e1] at ed
    refine spec_bind (pair h.2).1 fun a0 e2 => ?_
    refine spec_bind (Pₘ := fun y => y.1 = it' ∧ (y.2 = true ↔ Admitted r x j.val)) ?_ ?_
    · rw [admitted_iff eu ed, ← e2]
      split <;> rename_i c
      · refine spec_bind (Pₘ := fun b : Bool => b = true ↔ dn.val ≤ up.val ∧ up.val < r.whi) ?_ fun b hb =>
          (spec_ok _).2 ⟨rfl, hb.trans (and_iff_right c).symm⟩
        split <;> rename_i d
        · refine spec_bind (pair h.2).2 fun a1 e3 => (spec_ok _).2 ?_
          rw [decide_eq_true_iff, ← e3]; exact (and_iff_right d).symm
        · exact (spec_ok _).2 (iff_of_false (by simp) fun p => d p.1)
      · exact (spec_ok _).2 ⟨rfl, iff_of_false (by simp) fun p => c p.1⟩
    · rintro ⟨_, b⟩ ⟨rfl, hb⟩
      refine spec_bind (Array.update_spec a j b (by simpa using hj)) fun a' ea => (spec_ok _).2 ⟨_, rfl, fun i hi => ?_⟩
      rw [ea, Array.set_val_eq, Steer.set_get _ _ _ _ (by simpa using hj)]
      split
      · subst i; exact hb
      · exact ha i (by omega)
  · intro it a e ha
    simp only [statistic.admitted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨a, rfl, ha⟩
end Refine.Helped.Gate
