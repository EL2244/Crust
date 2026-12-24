-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.RegPins
import Refine.FlatRegistered.Proof.Same.Object
import Refine.FlatRegistered.Proof.Same.RegIndices
/-! # The classes of the registered form, and the parts of its objects -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Refine.Aggregate Refine.Flat Refine.Registration aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite)
open Rust (span_scan stepsSize)
open Aggregate.Registered (Sys cutOf digestWords pubOf)

theorem class_index {y : Sys} (h : y ∈ suite.classes) : ∃ i < 5, y = classAt i := by
  rw [classes_eq] at h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨i, List.mem_range.1 hi, rfl⟩
theorem class_all {y : Sys} (h : y ∈ suite.classes) : Numbers y := by
  obtain ⟨i, hi, rfl⟩ := class_index h
  exact numbers_at i hi
/-- The numbers of the classes that the steps need. -/
theorem class_numbers {y : Sys} (h : y ∈ suite.classes) :
    (y.n, y.r, y.top) ∈ [(6, 4, 68), (8, 5, 70), (10, 6, 70), (12, 7, 71), (14, 9, 71)] ∧ 1 ≤ y.tq ∧ y.tq ≤ 60 ∧ 1 ≤ y.gr ∧
      y.gr ≤ 56 ∧ 1 ≤ y.top - suite.less ∧ y.top - suite.less ≤ 56 ∧ Flat203.Reg.most suite.d suite.hw y ≤ 2 ^ 17 :=
  (class_all h).1
theorem class_small {y : Sys} (h : y ∈ suite.classes) : 6 ≤ y.n ∧ y.n ≤ 14 ∧ y.r ≤ 9 := by
  have := (class_numbers h).1
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  omega
/-- The byte of a claim finds its class. -/
theorem class_lookup {y : Sys} (h : y ∈ suite.classes) (v : Aggregate.Registered.Claim) (hn : v.n = y.n) :
    suite.systems.lookup (Aggregate.Registered.byte suite v).val = some (y, v.rounded) ∧
      (Aggregate.Registered.byte suite v).val = suite.byte + y.n + if v.rounded then 0 else 32 := by
  have e : (Aggregate.Registered.byte suite v).val = suite.byte + y.n + if v.rounded then 0 else 32 := by
    have := suite_byte
    have := (class_small h).2.1
    rw [Aggregate.Registered.byte, Fin.val_ofNat, hn]
    exact Nat.mod_eq_of_lt (by split <;> omega)
  obtain ⟨i, hi, rfl⟩ := class_index h
  refine ⟨?_, e⟩
  rw [e, (classAt_mem i hi).2]
  exact lookup_at i hi _

/-- The class at place j of the code's list serves nk keys and s signers. -/
def Serves (nk s j : ℕ) : Prop := nk ≤ 2 ^ (6 + 2 * (j / 2)) ∧
  s + (if j % 2 = 0 then (cutOf (6 + 2 * (j / 2))).es else 0) ≤ 2 ^ (6 + 2 * (j / 2))
theorem first_serves (v : Aggregate.Registered.Claim) (hle : #v.signers ≤ v.keys.length) (i : ℕ) (hi : i < 10)
    (hp : Serves v.keys.length #v.signers i) (hj : ∀ j < i, ¬ Serves v.keys.length #v.signers j) :
    6 + 2 * (i / 2) = v.n ∧ decide (i % 2 = 0) = v.rounded := by
  have hn : 6 + 2 * (i / 2) = v.n := by
    have a1 := hj 1; have a3 := hj 3; have a5 := hj 5; have a7 := hj 7
    have h1 := hp.1
    rw [claim_n]
    clear hj hp
    interval_cases i <;> simp [Serves] at a1 a3 a5 a7 h1 ⊢ <;> split_ifs <;> omega
  refine ⟨hn, ?_⟩
  rw [Aggregate.Registered.Claim.rounded, ← hn]
  by_cases c : i % 2 = 0
  · have := hp.2
    rw [if_pos c] at this
    simp [c, this]
  · have a := hj (i - 1) (by omega)
    have e : (i - 1) / 2 = i / 2 := by omega
    rw [Serves, e, if_pos (by omega)] at a
    simp only [c, decide_false]
    exact (decide_eq_false fun x => a ⟨hp.1, x⟩).symm

/-- The class for a claim v with nk keys and s signers. -/
theorem registered_spec (nk s : Usize) (v : Aggregate.Registered.Claim) (hk : v.keys.length = nk.val) (hs : #v.signers = s.val) (h : nk.val ≤ 2 ^ 14)
    (hle : s.val ≤ nk.val) : pins.registered.registered nk s ⦃ r => match r with
      | none => s.val = 0
      | some pin => s.val ≠ 0 ∧ ∃ y, y.n = v.n ∧ ClassIs pin y v.rounded ⦄ := by
  have first := first_serves v (by omega)
  rw [hk, hs] at first
  unfold pins.registered.registered
  split
  · simp only [WP.spec_ok]; scalar_tac
  have h0 : s.val ≠ 0 := by scalar_tac
  rw [if_neg (by scalar_tac)]
  obtain ⟨a, ea, ha⟩ := WP.spec_imp_exists REGISTERED_spec
  simp only [ea, lift, bind_tc_ok]
  have h10 : (Slice.len (Array.to_slice a)).val = 10 := by simp
  unfold pins.registered.registered_loop
  refine span_scan stepsSize _ (fun i => ∀ j < i, ¬ Serves nk.val s.val j) _ _ _ (by simp) ?_ ?_
  · intro i it it' _ hi e hI
    rw [h10] at hi
    have hl : i.val < a.val.length := by simpa using hi
    have hp := ha i.val hl
    have hn : _ = 6 + 2 * (i.val / 2) := hp.sizes.1.trans (classAt_mem _ (by omega)).2
    have next (h : ¬ Serves nk.val s.val i.val) : ∀ j < i.val + 1, ¬ Serves nk.val s.val j := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      exacts [hI j h', h]
    unfold pins.registered.registered_loop.body
    simp only [e, ea, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, ep⟩
    rw [← ep] at hp hn
    step with one_shl p.base.n (by omega) as ⟨w, hw⟩
    rw [hn] at hw
    split
    · step with slots_spec hp.digest s (by omega) as ⟨u, hu⟩
      step with one_shl p.base.n (by omega) as ⟨w', hw'⟩
      rw [hn] at hw' hu
      simp only [Bool.true_and, decide_eq_true_eq] at hu
      split
      · obtain ⟨f1, f2⟩ := first _ hi ⟨by scalar_tac, by scalar_tac⟩ hI
        exact (WP.spec_ok _).2 (.inr ⟨_, rfl, h0, _, (classAt_mem _ (by omega)).2.trans f1, f2 ▸ hp⟩)
      · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun pk => by have := pk.2; scalar_tac⟩)
    · exact (WP.spec_ok _).2 (.inl ⟨rfl, next fun pk => by have := pk.1; scalar_tac⟩)
  · intro it it' e hI
    exact absurd ⟨by simpa using h, by simp; omega⟩ (hI 9 (by omega))

theorem class_layout {pin y rounded} (h : ClassIs pin y rounded) : pin.base.layout ⦃ x => LayoutIs x ⟨y.n, 13, y.lo, 0, 1⟩ ⦄ := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5⟩, -⟩ := class_all h.mem
  have := class_small h.mem
  simp only [pins.Pin.layout, h.form, pins.Form.log_words, bind_tc_ok, WP.spec_ok]
  exact ⟨h.sizes.1, rfl, h.first.1, h.first.2.1, h.first.2.2.1, by
    simp only [Flat203.Layout.columns, Flat203.Layout.rows]; omega⟩
theorem class_entries_spec {pin y rounded} (h : ClassIs pin y rounded) : pin.log_entries ⦃ r => r.val = y.n + 6 ⦄ := by
  have := class_small h.mem
  have := h.sizes.1
  have h6 : registered.LOG_PLACES.val = 6 := by simp [registered.LOG_PLACES]
  unfold pins.registered.RegisteredPin.log_entries
  step as ⟨r, hr⟩
  omega
theorem entry_words_spec : registered.LISTED_ENTRY_WORDS ⦃ r => r.val = 8 ⦄ := by
  have h3 : registered.LOG_ENTRY_WORDS.val = 3 := by simp [registered.LOG_ENTRY_WORDS]
  unfold registered.LISTED_ENTRY_WORDS
  exact WP.spec_mono (one_shl _ (by omega)) fun r hr => by rw [hr, h3]; rfl

theorem reg_most_opening_spec {pin y rounded} (h : ClassIs pin y rounded) :
    pin.most_opening_words ⦃ r => r.val = Flat203.Reg.mostOpening suite.d suite.hw y ⦄ := by
  obtain ⟨⟨-, t1, t2, -⟩, ⟨b1, b2, b3, b4, b5⟩, c1, ⟨⟨d1, d2, d3, d4⟩, -, d5⟩, c3⟩ := class_all h.mem
  obtain ⟨s1, s2, s3⟩ := h.second
  obtain ⟨f1, f2, f3, f4, f5⟩ := h.first
  have hq := h.sizes.2.2.2
  have := class_small h.mem
  have h3 : registered.LOG_ENTRY_WORDS.val = 3 := by simp [registered.LOG_ENTRY_WORDS]
  have h136 : registered.LEAF_WORDS.val = 136 := by simp [registered.LEAF_WORDS]
  have h23 : registered.DEPTH.val = 23 := by simp [registered.DEPTH]
  have hw := hwords_le
  have hn := nw_le
  have hE := E_WORDS_val
  have rows : (⟨y.n, 13, y.lo, 0, 1⟩ : Flat203.Layout).rows = y.first.n := by simp only [Flat203.Layout.rows]; omega
  have cols : (⟨y.n, 13, y.lo, 0, 1⟩ : Flat203.Layout).columns = y.n - y.lo := by
    simp only [Flat203.Layout.columns, Flat203.Layout.rows]; omega
  have row : pin.fold_row_words ⦃ r => r.val = 8 * 2 ^ (y.n + 6 - y.second.n) ∧ r.val ≤ 64 ⦄ := by
    have : 2 ^ (y.n + 6 - y.second.n) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) b5
    unfold pins.registered.RegisteredPin.fold_row_words
    step with class_entries_spec h as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have e : b.val = y.n + 6 - y.second.n := by omega
    step with entry_words_spec as ⟨c, hc⟩
    refine WP.spec_mono (shl_small c b (by omega) (by rw [hc, e]; omega)) fun r hr => ?_
    rw [hr, hc, e]
    omega
  unfold pins.registered.RegisteredPin.most_opening_words
  step with class_entries_spec h as ⟨en, hen⟩
  have m0 : pin.queries.val * registered.LEAF_WORDS.val ≤ 60 * 136 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i, hi⟩
  step with most_siblings_spec registered.DEPTH pin.queries (by omega) (by omega) (by omega) (by rw [h23, hq]; exact c1) as ⟨i1, hi1, hi1'⟩
  have m1 : transcript.whole.DIGEST.val * i1.val ≤ 8 * 4096 := Nat.mul_le_mul hw hi1'
  step as ⟨i2, hi2⟩
  step as ⟨r1, hr1⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have m2 : e.E.WORDS.val * i7.val ≤ 4 * 200 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨r2, hr2⟩
  step with row as ⟨i8, hi8, hi8'⟩
  have m3 : pin.folds.queries.val * i8.val ≤ 128 * 64 := Nat.mul_le_mul (by omega) hi8'
  step as ⟨r3, hr3⟩
  step as ⟨i9, hi9⟩
  rw [s1, s2] at hi9
  step with most_siblings_spec i9 pin.folds.queries (by omega) (by omega) (by omega) (by rw [hi9, s3]; exact d5) as ⟨i10, hi10, hi10'⟩
  step as ⟨i11, hi11⟩
  have m4 : transcript.whole.DIGEST.val * i11.val ≤ 8 * 4097 := Nat.mul_le_mul hw (by omega)
  step as ⟨r4, hr4⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  step with most_opening_spec pin.base 1#usize (class_layout h) h.schedule le_rfl (.inl ⟨h.form, rfl⟩)
    (by rw [rows, f4, f5]; exact c3) as ⟨i15, hi15', hi15⟩
  step as ⟨r, hr⟩
  rw [rows, cols, f4, f5] at hi15
  rw [hr, hi14, hi13, hi12, hr1, hr2, hr3, hr4, hi, hi2, hi1, hi7, hi6, hi5, hi4, hi3, hen, hi8, hi11, hi10, hi9, hi15, hq, h136, h23, h3, s3, hE,
    suite_words.1, suite_words.2, Flat203.Reg.mostOpening]
  simp only [Nat.zero_add, Nat.one_mul]

theorem levelsOk_of : ∀ (vs : List Aggregate.Iop.Inner.Open.Level) (j size rate q w : ℕ), (vs = [] → j = 0) →
    AllCounted j vs size rate q w → LevelsOk (size + j) vs
  | [], _, _, _, _, _, e, h => by rw [e rfl]; exact h.2
  | v :: vs, j, size, _, _, _, _, h => ⟨h.2.1, h.2.2.1, by cases vs <;> exact h.2.2.2.1.1,
      levelsOk_of vs 0 (size + j - v.fold) _ _ _ (fun _ => rfl) h.2.2.2⟩
/-- What the opening of both tables asks of a class. -/
theorem class_joined {pin y rounded} (h : ClassIs pin y rounded) : ∃ v vs, y.levels = v :: vs ∧
    (pin.base.layout ⦃ x => LayoutIs x ⟨y.n, 13, y.lo, 0, 1⟩ ⦄) ∧ (pin.fold_layout ⦃ x => LayoutIs x ⟨y.n + 6, 3, y.second.n, 3, 8⟩ ⦄) ∧
    CodeOk (y.lo + 13) y.first.rate y.first.queries ∧ CodeOk y.second.n y.second.rate y.second.queries ∧
    LevelsOk (y.lo + 13 + 1) (v :: vs) ∧ (y.second.n ≤ y.lo + 13 ∧ y.lo + 13 ≤ 30) ∧
    (pin.first_level_elements ⦃ r => r.val = 2 ^ (v.fold - 1) + 2 ^ (y.second.n + v.fold - (y.first.n + 1)) ⦄) := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5⟩, -, c2, c3⟩ := class_all h.mem
  obtain ⟨v, vs, e, v1, v2, v3⟩ := class_first h.mem
  have := class_small h.mem
  have h3 : registered.LOG_ENTRY_WORDS.val = 3 := by simp [registered.LOG_ENTRY_WORDS]
  rw [e] at c3
  refine ⟨v, vs, e, class_layout h, ?_, b1 ▸ c3.1.1, c2.1, b1 ▸ levelsOk_of _ 1 _ _ _ _ (by simp) c3, ⟨by omega, by omega⟩, ?_⟩
  · unfold pins.registered.RegisteredPin.fold_layout
    step with class_entries_spec h as ⟨a, ha⟩
    step with entry_words_spec as ⟨b, hb⟩
    exact ⟨ha, h3, h.second.1, h3, hb, by simp only [Flat203.Layout.columns, Flat203.Layout.rows]; omega⟩
  · obtain ⟨l, el, l1, -⟩ := h.schedule.levels 0 (by simp [e])
    simp only [e, List.getElem_cons_zero] at l1
    have f8 := c3.2.2.1
    have s1 := h.second.1
    have joined : pin.log_joined ⦃ r => r.val = y.first.n + 1 ⦄ := by
      have := h.first.1
      have := h.first.2.1
      simp only [pins.registered.RegisteredPin.log_joined, pins.Pin.log_rows, pins.Pin.layout, h.form, pins.Form.log_words,
        bind_tc_ok, pins.Layout.log_rows]
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨c, hc⟩
      omega
    unfold pins.registered.RegisteredPin.first_level_elements
    step as ⟨l', hl'⟩
    have : l' = l := by rw [hl']; exact (List.getElem?_eq_some_iff.1 el).2
    subst this
    step as ⟨i, hi⟩
    step with one_shl i (by omega) as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with joined as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step with one_shl i4 (by omega) as ⟨i5, hi5⟩
    have : 2 ^ i.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ i4.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
    step as ⟨r, hr⟩
    rw [hr, hi1, hi5, hi, hi4, hi2, hi3, l1, s1]

theorem parse_registered_spec (o : Slice U8) (nk : Usize) (h : nk.val ≤ 2 ^ 14) (v : Aggregate.Registered.Claim) (hk : v.keys.length = nk.val)
    (hs : v.signers = signersOf nk.val (bytes o.val)) : object.Object.parse_registered o nk ⦃ r => match r with
      | .Err e => (e = .Length ∧ ¬ Laid nk.val (bytes o.val)) ∨ (e = .Unsupported ∧ Laid nk.val (bytes o.val) ∧ v.signers = ∅)
      | .Ok x => Laid nk.val (bytes o.val) ∧ v.signers ≠ ∅ ∧ x.2.indices.val.map (·.val) = v.signers.sort (· ≤ ·) ∧
        x.2.bitmap.val = o.val.take (8 * mapWords nk.val) ∧ ∃ y, y.n = v.n ∧ ClassIs x.1 y v.rounded ∧
          Parted x.2 (o.val.drop (8 * mapWords nk.val)) 0 (8 * digestWords y.n v.rounded)
            (Flat203.Reg.most suite.d suite.hw y) ⦄ := by
  unfold object.Object.parse_registered
  refine WP.spec_bind (bitmap_spec o nk h) fun r hr => ?_
  rcases r with b | e
  swap
  · simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact .inl hr
  obtain ⟨hl, hb⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  step with indices_spec o b nk h hl hb as ⟨ix, hix⟩
  rw [← hs] at hix
  have li : ix.val.length = #v.signers := by simpa using congrArg List.length hix
  have le : #v.signers ≤ nk.val := by
    classical
    rw [hs]; exact (card_filter_le _ _).trans (card_range _).le
  refine WP.spec_bind (registered_spec nk (alloc.vec.Vec.len ix) v hk (by simp [li]) h (by simp [li, le])) fun p hp => ?_
  rcases p with _ | pin
  · simp only [WP.spec_ok]
    exact .inr ⟨trivial, hl, card_eq_zero.1 (by simpa [li] using hp)⟩
  obtain ⟨h0, y, hy, hc⟩ := hp
  have small := class_small hc.mem
  have hm := (class_numbers hc.mem).2.2.2.2.2.2.2
  have hr := hc.sizes.2.1
  dsimp only
  step with most_front_spec pin.base (by omega) as ⟨i1, hi1⟩
  rw [hr] at hi1
  unfold Flat203.Reg.most at hm
  step as ⟨i2, hi2⟩
  step with reg_most_opening_spec hc as ⟨i3, hi3⟩
  step as ⟨most, hmost⟩
  have lo : o.val.length = (bytes o.val).length := (bytes_length _).symm
  have lb : b.val.length = 8 * mapWords nk.val := by rw [hb, List.length_take, lo]; exact min_eq_left hl.2.1
  step with object_split_spec pin.base o b ix most (cb := 8 * digestWords y.n v.rounded)
    (WP.spec_mono (ct_bytes_spec hc.digest) fun r e => by rw [e, hc.sizes.1]; rfl)
    ⟨by rw [Slice.length, lo]; exact hl.1, by rw [Slice.length, lb]; exact Dvd.intro _ rfl, Dvd.intro _ rfl⟩
    (by rw [Slice.length, Slice.length, lb, lo]; exact hl.2.1) (by rw [alloc.vec.Vec.length, li]; omega) as ⟨x, x1, x2, x3, x4⟩
  refine ⟨hl, fun e => h0 (by simp [li, e]), x2 ▸ hix, x3 ▸ hb, y, hy, hc, ?_⟩
  rw [hc.form, Slice.length, lb, hmost, hi2, hi1, hi3] at x4
  exact x4

end Refine.FlatRegistered.Code
