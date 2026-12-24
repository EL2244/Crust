import Refine.SeedEngineFirm.Proof.Dispute.AnswerPads
/-! # A preparer's answers -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {a : answer.Own T} {o : Own R} {known : asks.Public T} {H : Type} {J : Held H} {held : H}

/-- A set of two with one member given. -/
theorem two_members {n j : ℕ} (hn : n < 2 ^ 32) : (members n).card = 2 ∧ n.testBit j ↔ ∃ l, l ≠ j ∧ n = 2 ^ j + 2 ^ l := by
  have lt : ∀ i, n.testBit i → i < 32 := fun i h => by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    cases h
  have bits : ∀ {l}, l ≠ j → ∀ i, (2 ^ j + 2 ^ l).testBit i ↔ j = i ∨ l = i := fun {l} ne i => by
    rcases Nat.lt_or_gt_of_ne ne with c | c
    · rw [← Nat.mul_one (2 ^ j), Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) c)]; simp [Nat.testBit_two_pow]
    · rw [Nat.add_comm, ← Nat.mul_one (2 ^ l), Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) c)]; simp [or_comm, Nat.testBit_two_pow]
  constructor
  · rintro ⟨h, hj⟩
    obtain ⟨x, y, ne, e⟩ := Finset.card_eq_two.1 h
    have mem : ∀ i, n.testBit i ↔ i = x ∨ i = y := fun i => by
      rw [← Finset.mem_singleton (a := y), ← Finset.mem_insert, ← e, mem_members]; exact ⟨fun k => ⟨lt i k, k⟩, (·.2)⟩
    rcases (mem j).1 hj with rfl | rfl
    · exact ⟨y, ne.symm, Nat.eq_of_testBit_eq fun i => by rw [Bool.eq_iff_iff, mem, bits ne.symm, eq_comm, eq_comm (a := y)]⟩
    · exact ⟨x, ne, Nat.eq_of_testBit_eq fun i => by rw [Bool.eq_iff_iff, mem, bits ne, or_comm, eq_comm, eq_comm (a := x)]⟩
  · rintro ⟨l, ne, e⟩
    have mem := fun i => e ▸ bits ne i
    refine ⟨Finset.card_eq_two.2 ⟨j, l, ne.symm, Finset.ext fun i => ?_⟩, (mem j).2 (.inl rfl)⟩
    rw [mem_members, Finset.mem_insert, Finset.mem_singleton, eq_comm (a := i), eq_comm (a := i), ← mem]
    exact ⟨(·.2), fun k => ⟨lt i k, k⟩⟩
theorem in_pair_spec (h : Mine C I u v a o) (n : Usize) (hn : n.val < 2 ^ 32) :
    answer.Own.in_pair I a n ⦃ r => (r = true ↔ C.whole = .F ∧ ∃ l, l ≠ o.me ∧ n.val = 2 ^ o.me + 2 ^ l) ⦄ := by
  obtain ⟨m1, -, m3⟩ := h.number
  have nb : System.Platform.numBits = 64 := h.words
  unfold answer.Own.in_pair
  simp only [h.laws.rings.1, bind_tc_ok, ringEq_eq, decide_eq_true_eq, ← two_members hn, lift]
  split
  swap
  · next c => simp [c]
  rename_i c
  step as ⟨k, ek⟩
  have ek : k.val = (members n.val).card := by
    rw [ek, show (UScalar.cast .U64 n).val = n.val by simp only [UScalar.cast_val_eq, UScalarTy.numBits]; omega, ← listed_length, listed,
      show 64 = 32 + 32 from rfl, List.range_add, List.filter_append, List.length_append, (List.filter_eq_nil_iff (l := List.map _ _)).2 fun i m => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
        rw [Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp]
    rfl
  split
  · next d =>
    step as ⟨y, ey⟩
    have : (y &&& 1#usize).val = (n.val.testBit o.me).toNat := by
      rw [UScalar.val_and, ey, m1]
      show _ &&& 1 = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
    rw [decide_eq_true_eq, UScalar.eq_equiv, this, ← ek, d]
    cases n.val.testBit o.me <;> simp [c]
  · next d => exact (spec_ok _).2 ⟨by simp, fun k => (d (UScalar.eq_of_val_eq (ek.trans k.2.1))).elim⟩
theorem answer_spec [X : Ext] {aes} (A : Aes X aes) (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hk : IsPublic C known v)
    (ho : IsOuter J.OuterInst held v.toSeen) (hh : IsHeld C v.toSeen J held o.carried) (q : asks.Ask) (hq : ∀ n ∈ q.n.val, n.val < 2 ^ 32)
    (hq' : q.test.val = v.test) :
    answer.Own.answer I J a u cache held known q ⦃ r c k =>
      r.map (bytes ·.val) = answer C v o (askOf q) ∧ IsCache c v.toSeen ∧ IsPublic C k v ⦄ := by
  unfold answer.Own.answer
  rw [h.sees.1]
  refine h.toOnTest.at _ hq' ?_
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  step as ⟨z, ez⟩
  have x32 := hq x (ex ▸ List.getElem_mem _)
  replace ex : (nats q.n.val)[0]! = x.val := by rw [ex, nats_get]
  replace ey : (nats q.n.val)[1]! = y.val := by rw [ey, nats_get]
  replace ez : (nats q.n.val)[2]! = z.val := by rw [ez, nats_get]
  have none {w} (e : w = none) : (ok (none, cache, known) : Result (Option (alloc.vec.Vec U8) × sums.Cache × asks.Public T)) ⦃ r c k =>
      r.map (bytes ·.val) = w ∧ IsCache c v.toSeen ∧ IsPublic C k v ⦄ := (spec_ok _).2 ⟨e.symm, hc, hk⟩
  have some {w s} {f : Result (alloc.vec.Vec U8)} (e : w = some s) (hf : f ⦃ r => bytes r.val = s ⦄) :
      (do let r ← f; ok (some r, cache, known)) ⦃ (r : Option (alloc.vec.Vec U8)) (c : sums.Cache) (k : asks.Public T) =>
      r.map (bytes ·.val) = w ∧ IsCache c v.toSeen ∧ IsPublic C k v ⦄ :=
    spec_bind hf fun r k => (spec_ok _).2 ⟨by rw [e, ← k]; rfl, hc, hk⟩
  unfold answer askOf
  dsimp only
  split
  any_goals rename_i e; simp only [e, ex, ey, ez]
  · exact some rfl (start_spec h)
  · step as ⟨t, et⟩
    replace et : t = true ↔ v.t.levels.val = [] := by rw [et, List.isEmpty_iff]
    split
    · next c => exact none (if_pos (et.1 c))
    · next c => exact some (if_neg (mt et.2 c)) (levels_spec h hc hk (mt et.2 c))
  · rw [← ex, ← ey, ← ez]
    exact cut_spec A h hc hk ho hh q.n
  · split
    · next c =>
      refine spec_bind (rows_len h.toOnTest hk) fun n en => ?_
      split
      · next d => exact some (if_pos ⟨c, en ▸ d⟩) (terms_spec h hk x y c (en ▸ d))
      · next d => exact none (if_neg fun k => d (en ▸ k.2 : y.val ≤ n.val))
    · next c => exact none (if_neg fun k => c k.1)
  · have mem : x ∈ known.rows.lines.deref.val ↔ x.val ∈ Slots.order v.t := by
      rw [deref_val, ← hk.2.1]
      exact ⟨List.mem_map_of_mem, fun k => let ⟨_, m, e⟩ := List.mem_map.1 k; UScalar.eq_of_val_eq e ▸ m⟩
    rw [contains_eq core.cmp.PartialEqUsize (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq])]
    simp only [bind_tc_ok, decide_eq_true_eq, mem]
    split
    · next c =>
      have lt := h.toOnTest.order_lt c
      refine spec_bind (line_at _ lt) fun L e => ?_
      subst e
      split
      · next d =>
        refine spec_bind (line_at _ lt) fun L e => ?_
        subst e
        exact some (if_pos ⟨c, d⟩) (row_spec h hc c y d)
      · next d => exact none (if_neg fun k => d k.2)
    · next c => exact none (if_neg fun k => c k.1)
  · refine spec_bind (padded_spec _ x y) fun t et => ?_
    split
    · next c =>
      replace c := et.1 c
      refine spec_bind (step_at _ c.1) fun s e => ?_
      subst e
      simp only [class_of_eq, h.laws.rings.1, bind_tc_ok, Proof.Vectors.class_eq, decide_eq_true_eq, classAt_inj]
      split
      · next d => exact spec_bind (pads_spec h hc x y c d) fun r k => (spec_ok _).2 ⟨k.trans (if_pos ⟨c, d⟩).symm, hc, hk⟩
      · next d => exact none (if_neg fun k => d k.2)
    · next c => exact none (if_neg fun k => c (et.2 k.1))
  · step as ⟨t, et⟩
    replace et : t = true ↔ v.t.gap.val = [] := by rw [et, List.isEmpty_iff]
    split
    · next c => exact none (if_pos (et.1 c))
    · next c => rw [if_neg (mt et.2 c)]; exact ties_spec A h hc hk ho hh
  · refine spec_bind (in_pair_spec h x x32) fun t et => ?_
    split
    · next c =>
      replace c := et.1 c
      obtain ⟨l1, l2⟩ := c.2.choose_spec
      rw [dif_pos c]
      refine spec_bind (pair_spec A h hc c.1 x y z l1 ((Nat.pow_lt_pow_iff_right (show 1 < 2 by omega)).1 ((Nat.le_add_left ..).trans_lt (l2 ▸ x32))) l2) ?_
      rintro ⟨r, c'⟩ ⟨k1, k2⟩
      exact (spec_ok _).2 ⟨k1, k2, hk⟩
    · next c => exact none (dif_neg (mt et.2 c))
  · exact none rfl

end Refine.SeedEngineFirm.Dispute
