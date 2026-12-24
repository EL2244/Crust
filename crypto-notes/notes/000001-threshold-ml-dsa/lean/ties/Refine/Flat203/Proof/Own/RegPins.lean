import Refine.Flat203.Proof.Same.RegClassIs
/-! # The ten classes of the registered form in this build -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Rust Finset Refine.Aggregate Refine.Flat aggregate_flat_verify_203
open Refine.Flat203.Listed (suite)

theorem suite_words : suite.d = nw ∧ suite.hw = hwords := ⟨rfl, by simp [hwords, transcript.whole.DIGEST]; rfl⟩
theorem classes_eq : suite.classes = (List.range 5).map classAt := rfl
theorem classAt_mem (i : ℕ) (hi : i < 5) : classAt i ∈ suite.classes ∧ (classAt i).n = 6 + 2 * i :=
  ⟨by rw [classes_eq]; exact List.mem_map_of_mem (List.mem_range.2 hi), by interval_cases i <;> rfl⟩
theorem suite_byte : suite.byte + 46 < 256 := by decide

theorem class_at (i : ℕ) (hi : i < 5) (n : Usize) (hn : n.val = 6 + 2 * i) (rounded : Bool) :
    pins.registered.level3.registered_class (if rounded then .Rounded else .Unrounded) n ⦃ p => ClassIs p (classAt i) rounded ⦄ := by
  have h1 : (UScalar.cast .U8 n).val = n.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 256; omega)
  have h3 := rounding_val rounded
  have h4 : (if rounded then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
  have h6 : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
  have m := (classAt_mem i hi).1
  unfold pins.registered.level3.registered_class
  interval_cases i
  all_goals
    simp (disch := decide) only [hn, Nat.reduceMul, Nat.reduceAdd, pins.one, pins.two, pins.three, no_level_eq, pins.level,
      bind_tc_ok, index_eq, Array.make_val, Array.repeat_val, uncurry_apply_pair, lift]
    step with class_rows_spec n (by omega) as ⟨r, hr⟩
    simp only [hn, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, Nat.reduceDiv] at hr
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with class_top_spec b r (t := (classAt ((n.val - 6) / 2)).top) (by rw [hb, ha, hr, hn, h6]; decide) as ⟨t, ht⟩
    rw [hn] at ht
    replace ht : t.val = _ := ht.trans rfl
    have h5 : (UScalar.cast .U32 t).val = t.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by rw [ht]; decide)
    have h7 : 68 ≤ t.val := by rw [ht]; decide
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨f, hf⟩
    step as ⟨g, hg⟩
    refine ⟨m, ?_, rfl, rfl, ⟨hn, hr, ht, rfl⟩, ⟨rfl, by rw [hg, h5, ht]; rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      schedule_of ⟨rfl, by decide, rfl⟩ (by simp only [Array.make_val]; rfl)
        ⟨by simp only [Array.make_val, Array.repeat_val]; rfl, by decide⟩⟩
    show f.val = 208 + _ + _
    rw [hf, hc, hd, h1, h3, hn]
    cases rounded <;> rfl

theorem REGISTERED_spec : pins.registered.REGISTERED ⦃ a =>
    ∀ i (h : i < a.val.length), ClassIs a.val[i] (classAt (i / 2)) (decide (i % 2 = 0)) ⦄ := by
  unfold pins.registered.REGISTERED
  refine WP.spec_bind (class_at 0 (by decide) 6#usize rfl true) fun _ h0 => ?_
  refine WP.spec_bind (class_at 0 (by decide) 6#usize rfl false) fun _ h1 => ?_
  refine WP.spec_bind (class_at 1 (by decide) 8#usize rfl true) fun _ h2 => ?_
  refine WP.spec_bind (class_at 1 (by decide) 8#usize rfl false) fun _ h3 => ?_
  refine WP.spec_bind (class_at 2 (by decide) 10#usize rfl true) fun _ h4 => ?_
  refine WP.spec_bind (class_at 2 (by decide) 10#usize rfl false) fun _ h5 => ?_
  refine WP.spec_bind (class_at 3 (by decide) 12#usize rfl true) fun _ h6 => ?_
  refine WP.spec_bind (class_at 3 (by decide) 12#usize rfl false) fun _ h7 => ?_
  refine WP.spec_bind (class_at 4 (by decide) 14#usize rfl true) fun _ h8 => ?_
  refine WP.spec_bind (class_at 4 (by decide) 14#usize rfl false) fun _ h9 => ?_
  simp only [WP.spec_ok, Array.make_val, List.length_cons, List.length_nil]
  intro i h
  interval_cases i <;> assumption

/-- The numbers of a class that the steps need. -/
def Numbers (y : Aggregate.Registered.Sys) : Prop :=
  ((y.n, y.r, y.top) ∈ [(6, 4, 68), (8, 5, 70), (10, 6, 70), (12, 7, 71), (14, 9, 71)] ∧ 1 ≤ y.tq ∧ y.tq ≤ 60 ∧ 1 ≤ y.gr ∧
    y.gr ≤ 56 ∧ 1 ≤ y.top - suite.less ∧ y.top - suite.less ≤ 56 ∧ Flat203.Reg.most suite.d suite.hw y ≤ 2 ^ 17) ∧
  (y.first.n = y.lo + 13 ∧ y.lo < y.n ∧ y.n - y.lo ≤ 7 ∧ y.second.n ≤ y.n + 6 ∧ y.n + 6 - y.second.n ≤ 3) ∧
  y.tq ≤ 2 + ∑ h ∈ Ico 1 23, min (2 ^ (23 - h)) y.tq ∧
  Counted y.second.n y.second.rate y.second.queries 0 ∧
  AllCounted 1 y.levels y.first.n y.first.rate y.first.queries (1 * 2 ^ (y.n - y.lo))
theorem numbers_at : ∀ i < 5, Numbers (classAt i) := by
  intro i hi
  interval_cases i <;> simp only [Numbers, Counted, CodeOk, AllCounted, classAt, suite, Aggregate.Registered.three, Aggregate.Registered.classes3,
    List.getD_cons_zero, List.getD_cons_succ] <;> decide +kernel
theorem class_first {y : Aggregate.Registered.Sys} (h : y ∈ suite.classes) : ∃ v vs, y.levels = v :: vs ∧ 1 ≤ v.fold ∧
    y.first.n + 1 ≤ y.second.n + v.fold ∧ y.second.n ≤ y.first.n := by
  rw [classes_eq] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  have := List.mem_range.1 hi
  interval_cases i <;> exact ⟨_, _, rfl, by decide, by decide, by decide⟩
theorem lookup_at : ∀ i < 5, ∀ rounded : Bool,
    suite.systems.lookup (suite.byte + (6 + 2 * i) + if rounded then 0 else 32) = some (classAt i, rounded) := by
  intro i hi rounded
  interval_cases i <;> cases rounded <;> rfl

end Refine.Flat203.Code
