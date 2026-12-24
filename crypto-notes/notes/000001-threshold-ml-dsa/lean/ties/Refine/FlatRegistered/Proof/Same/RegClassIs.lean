-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegAbs
import Refine.FlatRegistered.Proof.Same.Most
import Refine.Flat203.Proof.Model.RegMost
/-! # A class of the registered form, and the steps that build it -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Rust Finset Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite)
open Aggregate.Registered (Sys)

/-- The class of the code is the class y of the suite, rounded or not. -/
structure ClassIs (pin : pins.registered.RegisteredPin) (y : Sys) (rounded : Bool) : Prop where
  mem : y ∈ suite.classes
  byte : pin.base.byte.val = suite.byte + y.n + if rounded then 0 else 32
  form : pin.base.form = .Whole
  digest : DigestIs pin.base true rounded
  sizes : pin.base.n.val = y.n ∧ pin.base.row_bits.val = y.r ∧ pin.top.val = y.top ∧ pin.queries.val = y.tq
  nonces : pin.base.grind_first.val = suite.g₂ ∧ pin.base.grind_roots.val = y.top - suite.less ∧ pin.grind_queries.val = y.gr
  first : pin.base.opening.row_slot_bits.val = y.lo ∧ pin.base.opening.column_word_bits.val = 0 ∧
    pin.base.opening.word_blocks.val = 1 ∧ pin.base.opening.log_inv_rate.val = y.first.rate ∧
    pin.base.opening.queries.val = y.first.queries
  second : pin.folds.log_rows.val = y.second.n ∧ pin.folds.log_inv_rate.val = y.second.rate ∧
    pin.folds.queries.val = y.second.queries
  schedule : ScheduleIs pin.base.opening y.levels y.pow

/-- The class at place i of the suite. -/
def classAt (i : ℕ) : Sys := suite.classes.getD i ⟨0, 0, 0, 0, 0, 0, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, [], []⟩

theorem no_level_eq : pins.NO_LEVEL = ok ⟨0#usize, 0#usize, 0#usize⟩ := by unfold pins.NO_LEVEL; rfl
theorem schedule_of {x : pins.Schedule} {vs : List Aggregate.Iop.Inner.Open.Level} {gs : List ℕ}
    (h1 : x.levels.len.val = vs.length ∧ vs.length ≤ 3 ∧ gs.length = vs.length + 1)
    (h2 : (x.levels.items.val.take vs.length).map (fun v => (v.fold.val, v.log_inv_rate.val, v.queries.val)) =
      vs.map fun v => (v.fold, v.rate, v.queries))
    (h3 : (x.grinding.items.val.take gs.length).map (·.val) = gs ∧ ∀ g ∈ gs, g ≤ 56) : ScheduleIs x vs gs := by
  refine ⟨h1, fun l h => ?_, fun l h => ?_⟩
  · have e := congrArg (·[l]?) h2
    have hl : l < x.levels.items.val.length := by simp; omega
    simp only [List.getElem?_map, List.getElem?_take, if_pos h, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hl,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨_, List.getElem?_eq_getElem hl, e⟩
  · have e := congrArg (·[l]?) h3.1
    have hl : l < x.grinding.items.val.length := by simp; omega
    simp only [List.getElem?_map, List.getElem?_take, if_pos h, List.getElem?_eq_getElem h, List.getElem?_eq_getElem hl,
      Option.map_some, Option.some.injEq] at e
    exact ⟨_, List.getElem?_eq_getElem hl, e, h3.2 _ (List.getElem_mem h)⟩

theorem least_top_spec (x : Usize) (h : x.val ≤ 20) : pins.registered.least_top x ⦃ t => t.val = max (x.val + 60) 68 ⦄ := by
  unfold pins.registered.least_top
  step as ⟨i, hi⟩
  split
  · step as ⟨j, hj⟩
    scalar_tac
  · simp only [WP.spec_ok]; scalar_tac
theorem class_top_spec (x r : Usize) {t : ℕ} (h : (x.val, r.val, t) ∈ [(8, 4, 68), (9, 5, 70), (10, 6, 70), (11, 7, 71), (11, 9, 71)]) :
    pins.registered.row_bits_over_fp x r ⦃ u => u.val = t ⦄ := by
  have hs : (if r < 6#usize then 64#usize >>> r else ok 1#usize : Result Usize) ⦃ u =>
      u.val = if r.val < 6 then 64 / 2 ^ r.val else 1 ⦄ := by
    split
    · have : r.val < 6 := by scalar_tac
      have hb : r.val < System.Platform.numBits := by have := System.Platform.numBits_eq; omega
      step as ⟨u, hu⟩
      rw [if_pos this, hu, Nat.shiftRight_eq_div_pow]
    · rw [if_neg (by scalar_tac)]; simp
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  unfold pins.registered.row_bits_over_fp
  step with hs as ⟨p, hp⟩
  step with least_top_spec x (by omega) as ⟨i, hi⟩
  have : 68 ≤ i.val ∧ i.val ≤ 80 := by omega
  step as ⟨j, hj⟩
  have h1 : 1 ≤ p.val ∧ p.val ≤ 4 := by rcases h with h | h | h | h | h <;> simp [hp, h.2.1]
  step as ⟨k, hk⟩
  have h2 : k.val * p.val + 64 = t ∧ t ≤ 71 := by
    rcases h with h | h | h | h | h <;> simp [hk, hj, hi, hp, h.1, h.2.1, h.2.2]
  have := Usize.cMax_bound
  step as ⟨l, hl⟩
  step as ⟨u, hu⟩
  omega
theorem class_rows_spec (n : Usize) (h : n.val ≤ 14) : (if n = 14#usize then ok 9#usize else do
    let i ← n / 2#usize
    i + 1#usize : Result Usize) ⦃ r => r.val = if n.val = 14 then 9 else n.val / 2 + 1 ⦄ := by
  split
  · subst n; simp
  · rw [if_neg (by scalar_tac)]
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    omega
theorem rounding_val (rounded : Bool) : (IScalar.hcast .U8 (read_discriminant
    (if rounded then pins.Rounding.Rounded else .Unrounded) : Isize)).val = if rounded then 0 else 1 := by
  cases rounded <;> (rw [IScalar.hcast_val_eq]; simp [read_discriminant, pins.Rounding.read_discriminant])

end Refine.FlatRegistered.Code
