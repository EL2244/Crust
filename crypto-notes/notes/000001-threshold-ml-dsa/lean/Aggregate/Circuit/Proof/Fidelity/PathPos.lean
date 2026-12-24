import Aggregate.Circuit.Proof.Fidelity.PathIndex
import Aggregate.Circuit.Statement.Fidelity.PathConstants
import Aggregate.Circuit.Statement.Fidelity.Run
import Aggregate.Inner.Statement.Opening
open Aggregate.Iop.Fields

open Finset

namespace Aggregate.Iop.Fidelity.Paths

open Aggregate.Iop.Inner

def sentAt (b i : ℕ) : ℕ := if b ≤ 1 then i else rev (i / 2) (b - 1) * 2 + i % 2

def PosStmt : Prop :=
  (Shifts pinned ∧ Shifts limbs) ∧
  (∀ j f, rev j f = Open.rev f j ∧ rev j f < 2 ^ f ∧ (j < 2 ^ f → rev (rev j f) f = j)) ∧
  (∀ c : Open.Code, let fam := c.queries.bitIndices.reverse; let depth := c.n + c.rate
    (strata fam).length = c.queries ∧ ∀ i < c.queries, ∀ fld,
      c.pos i fld = fld % 2 ^ (freeBits depth fam).getD i 0 + (fixedBits depth fam).getD i 0 ∧
      c.pos i fld / 2 ^ (freeBits depth fam).getD i 0 = ((strata fam).getD i (0, 0)).2) ∧
  (∀ (R : Type) [Field R] [Algebra K R] (X : Model K R), X.wd = word →
    ∀ x, omega X cantor x = cm x) ∧
  (cantor.length = 64 ∧ ∀ i < 64, cantor.getD i 0 < 2 ^ 64 ∧ word (cantor.getD i 0) = cb i) ∧
  ∀ (α : Type) (cap : List (List α)) (b : ℕ), cap.length = 2 ^ b →
    (capOrder cap).length = 2 ^ b ∧ capOrder (capOrder cap) = cap ∧
      ∀ i < 2 ^ b, sentAt b i < 2 ^ b ∧ (capOrder cap).getD i [] = cap.getD (sentAt b i) []

theorem word_two_pow {i : ℕ} (h : i < 64) : word (2 ^ i) = Circuit.xK ^ i := by
  rw [word, sum_eq_single i (fun k _ hk => by simp [Ne.symm hk])
    (fun hi => absurd (mem_range.2 h) hi)]
  simp

theorem word_shifts (i j : ℕ) (h : i + j < 64) :
    word (2 ^ i) * word (2 ^ j) = word (2 ^ (i + j)) := by
  rw [word_two_pow (by omega), word_two_pow (by omega), word_two_pow h, pow_add]

theorem shifts_pinned : Shifts pinned := word_shifts
theorem shifts_limbs : Shifts limbs := word_shifts

theorem rev_eq (j f : ℕ) : rev j f = Open.rev f j := by
  induction f generalizing j with
  | zero => rfl
  | succ f ih =>
    rw [rev, ih, Open.rev, Open.rev, sum_range_succ', add_comm]
    congr 1
    · exact sum_congr rfl fun b _ => by
        rw [Nat.testBit_succ, show f + 1 - 1 - (b + 1) = f - 1 - b by omega]
    · rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [Nat.testBit_zero, h]

theorem rev_lt (j f : ℕ) : rev j f < 2 ^ f := by
  induction f generalizing j with
  | zero => simp [rev]
  | succ f ih =>
    have := ih (j / 2)
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [rev, h, pow_succ] <;> omega

theorem testBit_rev (j f i : ℕ) :
    (rev j f).testBit i = (decide (i < f) && j.testBit (f - 1 - i)) := by
  induction f generalizing j with
  | zero => simp [rev]
  | succ f ih =>
    rw [rev, mul_comm, Nat.testBit_two_pow_mul_add _ (rev_lt _ _)]
    split_ifs with h
    · rw [ih, ← Nat.testBit_succ, show (f - 1 - i).succ = f + 1 - 1 - i by omega]
      simp [h, h.le]
    · have := Nat.testBit_mod_two_pow j 1 (i - f)
      rw [pow_one] at this
      rw [this]
      by_cases e : i = f
      · simp [e]
      · simp [show ¬ i - f < 1 by omega, show ¬ i < f + 1 by omega]

theorem rev_rev {j f : ℕ} (h : j < 2 ^ f) : rev (rev j f) f = j :=
  Nat.eq_of_testBit_eq fun i => by
    rw [testBit_rev, testBit_rev]
    by_cases hi : i < f
    · simp [hi, show f - 1 - i < f by omega, show f - 1 - (f - 1 - i) = i by omega]
    · simp [hi, bit_high h (Nat.le_of_not_lt hi)]

theorem strata_eq (n : ℕ) : strata n.bitIndices.reverse =
    (Open.strata n).map fun s => (s.1, Open.rev s.1 s.2) := by
  simp only [strata, Open.strata, List.map_flatMap, List.map_map, rev_eq]; rfl

theorem strata_length (fam : List ℕ) : (strata fam).length = (fam.map (2 ^ ·)).sum := by
  simp [strata, List.length_flatMap]

theorem strata_count (n : ℕ) : (strata n.bitIndices.reverse).length = n := by
  rw [strata_length, List.map_reverse, List.sum_reverse, Nat.sum_map_two_pow_bitIndices]

theorem getD_map_lt {α β : Type} (f : α → β) {l : List α} {i : ℕ} (h : i < l.length) (x : α) (y : β) :
    (l.map f).getD i y = f (l.getD i x) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

theorem pos_eq (c : Open.Code) {i : ℕ} (hi : i < c.queries) (fld : ℕ) :
    let fam := c.queries.bitIndices.reverse; let depth := c.n + c.rate
    c.pos i fld = fld % 2 ^ (freeBits depth fam).getD i 0 + (fixedBits depth fam).getD i 0 ∧
      c.pos i fld / 2 ^ (freeBits depth fam).getD i 0 = ((strata fam).getD i (0, 0)).2 := by
  intro fam depth
  have h : i < (strata fam).length := by rwa [strata_count]
  have h' : i < (Open.strata c.queries).length := by rwa [strata_eq, List.length_map] at h
  rw [freeBits, fixedBits, getD_map_lt _ h (0, 0), getD_map_lt _ h (0, 0), strata_eq,
    getD_map_lt _ h' (0, 0), Open.Code.pos]
  refine ⟨by rw [mul_comm], ?_⟩
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), zero_add]

theorem wd_repeat (c : UInt64) (n : ℕ) :
    wd (Nat.repeat (fun z => kmul z z ^^^ z) n c) = (fun z => z ^ 2 + z)^[n] (wd c) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, wd_xor, wd_kmul, ih, Function.iterate_succ_apply', pow_two]

theorem cantor_cb {i : ℕ} (h : i < 64) :
    cantor.getD i 0 < 2 ^ 64 ∧ word (cantor.getD i 0) = cb i := by
  rw [cantor, getD_map_lt _ (by simpa using h) 0, List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_range]
  exact ⟨UInt64.toNat_lt _, wd_repeat _ _⟩

theorem cantor_length : cantor.length = 64 := by simp [cantor]

theorem omega_cm {R : Type} [Field R] [Algebra K R] (X : Model K R)
    (h : X.wd = word) (x : ℕ) : omega X cantor x = cm x := by
  rw [omega, cm, cantor_length, h]
  exact sum_congr rfl fun i hi => by rw [(cantor_cb (mem_range.1 hi)).2]

theorem sentAt_lt {b i : ℕ} (h : i < 2 ^ b) : sentAt b i < 2 ^ b := by
  unfold sentAt; split_ifs with c
  · exact h
  · obtain ⟨b, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    have := rev_lt (i / 2) b
    rw [Nat.add_sub_cancel, pow_succ]; omega

theorem sentAt_sentAt {b i : ℕ} (h : i < 2 ^ b) : sentAt b (sentAt b i) = i := by
  unfold sentAt; split_ifs with c
  · rfl
  · obtain ⟨b, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ] at h
    rw [Nat.add_sub_cancel, show (rev (i / 2) b * 2 + i % 2) / 2 = rev (i / 2) b by omega,
      rev_rev (by omega)]
    omega

theorem capOrder_eq {α : Type} {cap : List (List α)} {b : ℕ} (h : cap.length = 2 ^ b) :
    (capOrder cap).length = 2 ^ b ∧
      ∀ i < 2 ^ b, (capOrder cap).getD i [] = cap.getD (sentAt b i) [] := by
  unfold capOrder sentAt
  rw [h, Nat.log2_two_pow]
  split_ifs
  · exact ⟨h, fun _ _ => rfl⟩
  · refine ⟨by simp, fun i hi => ?_⟩
    rw [getD_map_lt _ (by simpa using hi) 0, List.getD_eq_getElem (List.range _) _ (by simpa using hi),
      List.getElem_range]

theorem capOrder_capOrder {α : Type} {cap : List (List α)} {b : ℕ} (h : cap.length = 2 ^ b) :
    capOrder (capOrder cap) = cap := by
  have h₁ := capOrder_eq h
  have h₂ := capOrder_eq h₁.1
  refine List.ext_getElem (h₂.1.trans h.symm) fun i a c => ?_
  have hi : i < 2 ^ b := h ▸ c
  rw [← List.getD_eq_getElem _ [] a, ← List.getD_eq_getElem _ [] c, h₂.2 i hi, h₁.2 _ (sentAt_lt hi),
    sentAt_sentAt hi]

theorem pos_all : PosStmt :=
  ⟨⟨shifts_pinned, shifts_limbs⟩, fun j f => ⟨rev_eq j f, rev_lt j f, rev_rev⟩,
    fun c => ⟨strata_count _, fun _ hi fld => pos_eq c hi fld⟩, fun _ _ _ X h => omega_cm X h,
    ⟨cantor_length, fun _ => cantor_cb⟩, fun _ _ _ h => ⟨(capOrder_eq h).1, capOrder_capOrder h,
      fun i hi => ⟨sentAt_lt hi, (capOrder_eq h).2 i hi⟩⟩⟩

end Aggregate.Iop.Fidelity.Paths
