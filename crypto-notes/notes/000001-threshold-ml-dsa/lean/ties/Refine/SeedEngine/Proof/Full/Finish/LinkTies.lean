import Refine.SeedEngine.Proof.Full.Finish.Keep
/-! # Ties and dealers under two moduli -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val)
open Build.Code (mem_at empty_eq exists_take moduli0 moduli1 check0 check1 mod32 mod32_val shr_eq bit_one_iff zero_word one_word)

theorem tie_in [Mode] (h : Firm c n) {t} (ht : t ∈ c.plan.ties.val) {w} (hw : w ∈ t.val) : w.val < c.plan.nodes.val.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  refine (h.ties i hi).2 _ ?_
  rw [sides, getElem!_pos c.plan.ties.val i hi]
  exact List.mem_map_of_mem hw
theorem tieModulus_eq [Mode] (h : Firm c n) (t : Usize) (ht : t.val < c.plan.ties.val.length) :
    Plan.modulus c.plan t = ok (word (if ShortTie c.plan t.val then 1 else 0)) := by
  unfold Plan.modulus
  simp only [idx _ _ ht, bind_tc_ok, empty_eq]
  cases e : (c.plan.ties.val[t.val]!).val with
  | nil =>
    rw [if_neg (show ¬ ShortTie c.plan t.val by simp only [ShortTie, sides, e]; simp [nats]), zero_word]
    simp only [decide_true, if_true, bind_tc_ok]; rfl
  | cons w l =>
    have hw := tie_in h (mem_at ht) (show w ∈ _ by rw [e]; simp)
    have s : ShortTie c.plan t.val ↔ (node c.plan w.val).ring = .Short := by simp only [ShortTie, sides, e]; simp [nats]
    rw [if_neg (by simp), idx _ _ (by rw [e]; simp), bind_tc_ok, e]
    simp only [show (0#usize : Usize).val = 0 from rfl, List.getElem!_cons_zero, nodeAt c w hw, bind_tc_ok, ringEq_eq, s, wire]
    by_cases r : (node c.plan w.val).ring = .Short
    · simp only [r, decide_true, if_true, one_word]; exact congrArg ok (UScalar.eq_of_val_eq (by simp))
    · simp only [r, decide_false, if_false, zero_word]; rfl
theorem exists_succ (p : ℕ → Prop) (k : ℕ) : (∃ i < k + 1, p i) ↔ (∃ i < k, p i) ∨ p k := by
  constructor
  · rintro ⟨i, hi, a⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact .inl ⟨i, hi, a⟩
    · exact .inr a
  · rintro (⟨i, hi, a⟩ | a)
    · exact ⟨i, by omega, a⟩
    · exact ⟨k, by omega, a⟩
section
variable [M : Mode]
theorem far_eq (h : Firm c n) (i : Usize) (hi : i.val < c.plan.ties.val.length) (b : Bool) :
    Plan.linked_loop0_loop0 ⟨0#usize, (c.plan.ties.val[i.val]!).len⟩ c.plan.nodes c.plan.ties b i =
      ok (b || decide (∃ w ∈ sides c.plan i.val, 0 < (node c.plan w).slot.val)) := by
  unfold Plan.linked_loop0_loop0
  refine range_eq _ (fun k => b || decide (∃ w ∈ (c.plan.ties.val[i.val]!).val.take k, 0 < (node c.plan w.val).slot.val)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro j it it' _ hj e
    have hj : j.val < (c.plan.ties.val[i.val]!).val.length := by simpa using hj
    simp only [Plan.linked_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, idx _ _ hj,
      nodeAt c _ (tie_in h (mem_at hi) (mem_at hj)), exists_take hj]
    simp [wire, Bool.or_assoc, -List.getElem!_eq_getElem?_getD]
  · intro it it' e
    simp [Plan.linked_loop0_loop0.body, e, sides, nats, -List.getElem!_eq_getElem?_getD]
theorem linked_eq (h : Firm c n) (ring : Ring) : Plan.linked c.plan ring = ok (decide (∃ i, Tests c.plan ring i),
    decide (∃ i, Tests c.plan ring i ∧ ∃ w ∈ sides c.plan i, 0 < (node c.plan w).slot.val)) := by
  unfold Plan.linked Plan.linked_loop0
  refine range_eq _ (fun k => (decide (∃ i < k, Tests c.plan ring i),
    decide (∃ i < k, Tests c.plan ring i ∧ ∃ w ∈ sides c.plan i, 0 < (node c.plan w).slot.val))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.ties.val.length := by simpa using hi
    obtain ⟨M, e1, e2⟩ : ∃ M, Array.index_usize MODULI (word (if ShortTie c.plan i.val then 1 else 0)) = ok M ∧
        (M.check = ring ↔ Tests c.plan ring i.val) := by
      unfold Tests
      split
      · exact ⟨_, one_word ▸ moduli1, by simp [check1, hi, eq_comm]⟩
      · exact ⟨_, zero_word ▸ moduli0, by simp [check0, hi, eq_comm]⟩
    simp only [Plan.linked_loop0.body, e, bind_tc_ok, uncurry_apply_pair, tieModulus_eq h i hi, e1, ringEq_eq, e2, exists_succ]
    by_cases r : Tests c.plan ring i.val
    · simp only [r, decide_true, if_true, idx _ _ hi, bind_tc_ok, far_eq h i hi]
      simp
    · simp [r]
  · intro it it' e
    have a (p : ℕ → Prop) : (∃ i < c.plan.ties.val.length, Tests c.plan ring i ∧ p i) ↔ ∃ i, Tests c.plan ring i ∧ p i :=
      ⟨fun ⟨i, _, x⟩ => ⟨i, x⟩, fun ⟨i, x⟩ => ⟨i, x.1.1, x⟩⟩
    have b : (∃ i < c.plan.ties.val.length, Tests c.plan ring i) ↔ ∃ i, Tests c.plan ring i :=
      ⟨fun ⟨i, _, x⟩ => ⟨i, x⟩, fun ⟨i, x⟩ => ⟨i, x.1, x⟩⟩
    simp only [Plan.linked_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.len_val, alloc.vec.Vec.length, a, b]
theorem deals_eq (h : Firm c n) (U : U32) (m : Usize) : Plan.deals c.plan U m =
    ok (decide (∃ x ∈ c.plan.numbers.val, U.val.testBit (x.owner.val % 32) ∧ x.modulus.val = m.val)) := by
  have _ := h
  unfold Plan.deals Plan.deals_loop
  refine range_eq _ (fun k => decide (∃ x ∈ c.plan.numbers.val.take k, U.val.testBit (x.owner.val % 32) ∧ x.modulus.val = m.val)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.numbers.val.length := by simpa using hi
    have hb : (word ((c.plan.numbers.val[i.val]!).owner.val % 32)).val < 32 := by rw [mod32_val]; omega
    simp only [Plan.deals_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi, mod32, shr_eq _ _ hb, lift, bit_one_iff, mod32_val,
      exists_take hi, UScalar.eq_equiv (x := (c.plan.numbers.val[i.val]!).modulus)]
    by_cases a : U.val.testBit ((c.plan.numbers.val[i.val]!).owner.val % 32) <;> simp [a, -List.getElem!_eq_getElem?_getD]
  · intro it it' e
    simp [Plan.deals_loop.body, e]
theorem later_eq (h : Firm c n) : Program.later c = ok (decide (c.plan.run ∨ Later c)) := by
  rw [Build.Code.later_any (linked_eq h .F)]
  exact congrArg ok (decide_eq_decide.2 (by rw [Later, decide_eq_true_eq]))
theorem unmixed_any (h : Firm c n) : ∃ later : Bool, (c.follows = true → later = true) ∧ Program.unmixed c =
    if ∃ x ∈ c.plan.nodes.val, ¬ Served x.ring then (do let r ← firm.Program.widens c; ok (need r.2 (r.1 = true ∨ later = false))) else ok c := by
  refine ⟨decide (c.plan.run ∨ Later c), fun x => decide_eq_true (.inr (.inl x)), ?_⟩
  unfold Program.unmixed
  rw [later_eq h]
  generalize decide (c.plan.run = true ∨ Later c) = z
  have e : Program.unmixed_loop ⟨0#usize, c.plan.nodes.len⟩ c.plan.nodes false = ok (decide (∃ x ∈ c.plan.nodes.val, ¬ Served x.ring)) :=
    (Build.Code.rings_eq _).trans (congrArg ok (decide_eq_decide.2 .rfl))
  simp only [e, bind_tc_ok, need_eq, decide_eq_true_eq]
  split
  · simp only [bind_assoc, bind_tc_ok, unc]
    refine congrArg _ (funext fun r => ?_)
    split <;> refine congrArg ok (need_congr _ ?_) <;> simp_all
  · simp only [bind_tc_ok, unc, Bool.false_eq_true, if_false]
    rw [need_true _ (by simp)]
theorem fitLoose_eq (h : Firm c n) : Program.fit_loose c = ok (need c
    (c.plan.terms.slots.val = 1 ∨ (∀ s ∈ c.plan.steps.val, ∀ v, s.kind ≠ .Loose v) ∨ ¬ (c.plan.run ∨ Later c) ∧ ¬ Build.Unpacked c.plan)) :=
  Build.Code.fitLoose_any h.terms (later_eq h)
end
theorem unmixed_eq (h : Firm c n) : Program.unmixed c = ok c := by
  obtain ⟨_, -, e⟩ := unmixed_any h
  rw [e, if_neg fun ⟨x, hx, y⟩ => y (h.nodes x hx).1.served]

end Refine.SeedEngine.Batch.Full.Code
