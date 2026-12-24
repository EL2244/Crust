import Refine.FrazilLarge.Proof.Profile.Seats
import Refine.FrazilLarge.Proof.Profile.Consts
/-! Sets of holders as bits. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Seat)
open large_engine.points (Terms)
open seed_engine (Abort)
open Common (Bytes)
open Calls
namespace Proof

theorem number_testBit (w : Bytes) (j : ℕ) : (number w).testBit j = (w.getD (j / 8) 0).val.testBit (j % 8) := by
  induction w generalizing j with
  | nil => simp [number]
  | cons a w ih =>
    rw [number_cons, Nat.add_comm, show 256 * number w = 2 ^ 8 * number w from rfl,
      Nat.testBit_two_pow_mul_add _ (show a.val < 2 ^ 8 from a.isLt)]
    split_ifs with h
    · rw [show j / 8 = 0 by omega, Nat.mod_eq_of_lt h]; rfl
    · rw [ih, show j / 8 = (j - 8) / 8 + 1 by omega, show (j - 8) % 8 = j % 8 by omega]; rfl
theorem number_bit (l : List U8) (j : ℕ) : (number (bytes l)).testBit j = (l[j / 8]!).val.testBit (j % 8) := by
  rw [number_testBit, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, bytes, List.getElem?_map]
  cases l[j / 8]? <;> rfl
theorem testBit_sum (s : Finset ℕ) (j : ℕ) : (∑ i ∈ s, 2 ^ i).testBit j = decide (j ∈ s) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
theorem rising_ext {a b : List ℕ} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (e : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ a b => absurd a (by omega)) ha hb
    ((List.perm_ext_iff_of_nodup (ha.imp Nat.ne_of_lt) (hb.imp Nat.ne_of_lt)).2 e)
theorem setBytes_bit (p : Profile) (m : List ℕ) (j : ℕ) :
    (number (setBytes p m)).testBit j = decide (j < 8 * setLength p ∧ j ∈ m.map (· % (8 * setLength p))) := by
  rw [setBytes, number_le, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, Nat.testBit_mod_two_pow, testBit_sum]
  simp only [List.mem_toFinset, Bool.decide_and]
theorem map_mod {n : ℕ} {m : List ℕ} (h : ∀ x ∈ m, x < n) : m.map (· % n) = m :=
  (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)).trans (List.map_id' m)
theorem setOf_setBytes {p : Profile} {m : List ℕ} (h : Rising (8 * setLength p) m) : setOf (setBytes p m) = m := by
  refine rising_ext (setOf_rising _).1 h.1 fun j => ?_
  rw [mem_setOf, setBytes_bit, length_setBytes, map_mod h.2]
  simpa using fun c => h.2 j c
theorem setBytes_setOf {p : Profile} {b : Bytes} (h : b.length = setLength p) : setBytes p (setOf b) = b := by
  rw [← le_number (setBytes ..), length_setBytes, ← h]
  conv_rhs => rw [← le_number b]
  congr 1
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [setBytes_bit, ← h, map_mod (setOf_rising b).2, Bool.eq_iff_iff, decide_eq_true_iff, mem_setOf]
  refine ⟨fun c => c.2.2, fun c => ?_⟩
  have : j < 8 * b.length := by
    by_contra d
    have l : number b < 2 ^ (8 * b.length) := by rw [pow_mul]; exact number_lt b
    rw [Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right two_pos (by omega)))] at c
    cases c
  exact ⟨this, this, c⟩

theorem take_set_spec (W : Words64) (b : Slice U8) (h : b.val.length < 2 ^ 60) :
    Profile.take_set b ⦃ r => nats r.val = setOf (bytes b.val) ⦄ := by
  have := max64 W
  unfold Profile.take_set
  step as ⟨n, hn⟩
  have hn : n.val = 8 * b.val.length := by simpa using hn
  unfold Profile.take_set_loop setOf
  rw [bytes_length, ← hn]
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = (List.range k).filter (number (bytes b.val)).testBit) _ _ _ _
    (by simp) rfl ?_ ?_
  · intro j it it' v hj e hv
    have hl : v.val.length ≤ j.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [Profile.take_set_loop.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨x, hx⟩
    step as ⟨k, hk⟩
    step as ⟨a, ha⟩
    step as ⟨c, hc⟩
    have c1 : c.val = ((number (bytes b.val)).testBit j.val).toNat := by
      rw [hc, UScalar.val_and, ha, number_bit, ← hi, getElem!_pos b.val i.val (by omega), ← hx, ← hk]
      show x.val >>> k.val &&& 1 = _
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
    split <;> rename_i d
    · have : (number (bytes b.val)).testBit j.val = true := by
        have : c.val = 1 := by rw [d]; rfl
        cases g : (number (bytes b.val)).testBit j.val <;> simp_all
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv]; simp [List.range_succ, List.filter_append, this, nats]⟩
    · have : (number (bytes b.val)).testBit j.val = false := by
        cases g : (number (bytes b.val)).testBit j.val
        · rfl
        · exact absurd (UScalar.eq_of_val_eq (by rw [c1, g]; rfl)) d
      exact (spec_ok _).2 ⟨_, rfl, by simp [hv, List.range_succ, List.filter_append, this]⟩
  · intro it it' v e hv
    simp only [Profile.take_set_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩
theorem set_bytes_spec (p : Profile) : Profile.set_bytes p ⦃ r => r.val = setLength p ⦄ := by
  unfold Profile.set_bytes setLength upTo; step*
theorem put_set_spec {p : Profile} (h : 0 < setLength p) (m : Slice Usize) :
    Profile.put_set p m ⦃ r => bytes r.val = setBytes p (nats m.val) ⦄ := by
  unfold Profile.put_set
  step with set_bytes_spec as ⟨n, hn⟩
  step as ⟨z, hz⟩
  unfold Profile.put_set_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U8) => v.val.length = setLength p ∧ ∀ j, (number (bytes v.val)).testBit j =
    decide (j ∈ ((nats m.val).take k).map (· % (8 * setLength p)))) _ _ _ _ (by simp) ⟨by simp [hz, hn], fun j => ?_⟩ ?_ ?_
  · rw [number_bit, hz]
    by_cases c : j / 8 < n.val <;> simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, c]
  · rintro i it it' v hi e ⟨hl, hv⟩
    have hi : i.val < m.val.length := by simpa using hi
    simp only [Profile.put_set_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨k, hk⟩
    step as ⟨a, ha⟩
    step as ⟨y, hy⟩
    step as ⟨c, hc⟩
    step with set_bytes_spec as ⟨s, hs⟩
    step as ⟨d, hd⟩
    have ld : d.val < v.val.length := by rw [hd, hs, hl]; exact Nat.mod_lt _ h
    step as ⟨o, back, ho, hb⟩
    step as ⟨u, hu⟩
    have ha : a.val = 2 ^ k.val := by
      rw [ha, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      exact (Nat.pow_lt_pow_right one_lt_two (show k.val < 8 by omega)).trans_le (by simp [U8.size, U8.numBits])
    have e8 : x.val % (8 * setLength p) = k.val + 8 * d.val := by rw [Nat.mod_mul, hk, hd, hc, hs, hy, hx]
    refine ⟨_, rfl, by simp [hb, hl], fun j => ?_⟩
    have ex : (nats m.val)[i.val]'(by simpa using hi) = x.val := by simp [nats, hx]
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, ex, List.map_singleton, e8]
    simp only [List.mem_append, List.mem_singleton, Bool.decide_or, ← hv, number_bit, hb, alloc.vec.Vec.set_val_eq]
    by_cases g : j / 8 = d.val
    · rw [g, getElem!_pos _ d.val (by simpa using ld), List.getElem_set_self, hu, UScalar.val_or, Nat.testBit_or, ha, Nat.testBit_two_pow, ho,
        getElem!_pos v.val d.val ld]
      congr 1
      rw [decide_eq_decide]; omega
    · rw [decide_eq_false (by omega), Bool.or_false]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm g)]
  · rintro it it' v e ⟨hl, hv⟩
    simp only [Profile.put_set_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← le_number (bytes _), bytes_length, hl, setBytes]
    congr 1
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [hv, testBit_sum, List.take_of_length_le (by simp)]
    simp only [List.mem_toFinset]
theorem signers_spec (W : Words64) {p : Profile} (h : 0 < p.t.val) (b : Slice U8) (hb : b.val.length < 2 ^ 60) :
    Profile.signers p b ⦃ r => r.map (nats ·.val) = signersOf p (bytes b.val) ⦄ := by
  unfold Profile.signers signersOf
  step with take_set_spec W as ⟨v, hv⟩
  step with set_bytes_spec as ⟨n, hn⟩
  have l : v.val.length = (setOf (bytes b.val)).length := by rw [← hv, nats_length]
  apply spec_bind (Pₘ := fun g : Bool => g = true ↔ (bytes b.val).length = setLength p ∧ (setOf (bytes b.val)).length = p.t.val ∧
    ∀ j ∈ setOf (bytes b.val), j < p.terms.n.val)
  · rw [bytes_length]
    split
    · split
      · step as ⟨i, hi⟩
        step as ⟨x, hx⟩
        have li : i.val + 1 = (setOf (bytes b.val)).length := by scalar_tac
        have ex : (setOf (bytes b.val)).getD i.val 0 = x.val := by rw [← hv, hx, List.getD_eq_getElem _ _ (by simp; omega)]; simp [nats]
        rw [decide_eq_true_iff, UScalar.lt_equiv, ← ex]
        refine ⟨fun c => ⟨by scalar_tac, by scalar_tac, fun j hj => ?_⟩, fun c => ?_⟩
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
          rw [← List.getD_eq_getElem _ 0 hk]
          rcases Nat.lt_or_eq_of_le (show k ≤ i.val by omega) with d | d
          · exact (rising_getD (setOf_rising _) d (by omega)).trans c
          · rwa [d]
        · rw [List.getD_eq_getElem _ _ (by omega)]
          exact c.2.2 _ (List.getElem_mem _)
      · exact (spec_ok _).2 ⟨nofun, fun c => by have := c.2.1; scalar_tac⟩
    · exact (spec_ok _).2 ⟨nofun, fun c => by have := c.1; scalar_tac⟩
  intro g hg
  split
  · rw [spec_ok, if_pos (hg.1 ‹_›), ← hv]; rfl
  · rw [spec_ok, if_neg (mt hg.2 ‹_›)]; rfl

end Proof
end Refine.FrazilLarge
