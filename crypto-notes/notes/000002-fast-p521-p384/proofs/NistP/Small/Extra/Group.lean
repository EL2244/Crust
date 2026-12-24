import NistP.Small.Extra.Weights
import NistP.Small.Extra.Tabled
import NistP.Small.Extra.Columns
import NistP.Small.Extra.Halves
import NistP.Small.Extra.Claim
/-! # A group of claims: the outcome -/
namespace NistP.Small.Batch
open Classical NistP.SmallBase Expect Expect.Batch Finset
open NistP.SmallBase.Trace (real RTree)
variable [Routines] {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ} {c : Case} {x : ℕ → ℕ} {z : ℕ → Bytes}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
set_option exponentiation.threshold 600

/-- What the sum of a group needs of Given -/
structure Basis (C : Curve) (c : Case) (x : ℕ → ℕ) (z : ℕ → Bytes) : Prop where
  curve : C.bits = 384 ∧ C.bytes = 48 ∨ C.bits = 521 ∧ C.bytes = 66
  keys : (∀ i < c.count, 0 < c.keyOf i) ∧ ∀ j < c.keys, j ≠ 0 → j ∈ c.key
  random : ∀ i < c.count, (z i).length = 16
  base : At x 4002 C.G
  spare : ∀ v < 8, v ≠ 0 → x (4004 + 6 * v) < C.n ∧ x (4005 + 6 * v) = 0 ∧ At x (4002 + 6 * v) ((x (4004 + 6 * v) : C.S) • C.G)
omit [Routines] in
theorem Given.basis (g : Given C ι c x z) : Basis C c x z := ⟨g.curve, g.keys, fun i h => (g.random i h).2, g.base, g.spare⟩

/-- Claim i names the points A and B, and its numbers are in range. -/
def Formed (c : Case) (x : ℕ → ℕ) (i : ℕ) (A B : C.Point) : Prop := At x (c.source i 0) A ∧ At x (c.source i 2) B ∧ x (c.source i 4) < C.n ∧ x (c.source i 5) < C.n
noncomputable def defect (c : Case) (x : ℕ → ℕ) (i : ℕ) (A B : C.Point) : C.Point := (x (c.source i 4) : C.S) • C.G - (x (c.source i 5) : C.S) • A - B

omit [Routines] in
/-- For the strings of a claim, this is Claim. -/
theorem claim_iff {i} {b : ℕ → Bytes} (s : c.source i 1 = c.source i 0 + 1 ∧ c.source i 3 = c.source i 2 + 1) (h : ∀ q < 6, beNat (b q) = x (c.source i q)) :
    Claim C (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) ↔ ∃ A B : C.Point, Formed c x i A B ∧ defect c x i A B = 0 := by
  simp only [Claim, Names, Formed, At, defect, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), s.1, s.2, sub_sub, sub_eq_zero, and_assoc, add_comm]

/-- All claims are well formed, and the equation holds with the weights of the numbers ρ. -/
def Equation (C : Curve) (K : Consts) (c : Case) (x ρ : ℕ → ℕ) : Prop :=
  ∃ A B : ℕ → C.Point, (∀ i < c.count, Formed c x i (A i) (B i)) ∧ ∑ i ∈ range c.count, weightAt 0 (2 * strip K) (ρ i) • defect c x i (A i) (B i) = 0

/-- SAME (0): the equation holds.  DIFFERENT (1): a claim is not true.  UNKNOWN (2) says nothing; the caller then checks each claim. -/
def Outcome (C : Curve) (K : Consts) (c : Case) (x : ℕ → ℕ) (z : ℕ → Bytes) (o : ℕ) : Prop := o ≤ 2 ∧
  (o = 0 → Equation C K c x fun i => beNat (z i)) ∧
  (o = 1 → ∃ i < c.count, ¬ ∃ A B : C.Point, Formed c x i A B ∧ defect c x i A B = 0)

omit [Routines] in
theorem At.unique {h} {P Q : C.Point} (a : At x h P) (b : At x h Q) : P = Q := a.2.2.point_eq b.2.2

omit [Routines] in
theorem tooth_key (g : Basis C c x z) {i} (hi : i < c.count) : c.keyOf i < 7 * c.rows ∧ c.tooth (c.keyOf i) = c.source i 0 := by
  have := keyOf_lt c i
  have r : c.keys ≤ 7 * c.rows := by unfold Case.rows; omega
  rw [Case.tooth, if_neg (by omega), if_neg (g.keys.1 i hi).ne', if_pos this, Case.source, if_pos hi, if_pos (by decide)]
  exact ⟨by omega, rfl⟩

omit [Routines] in
/-- If the claims are well formed, all teeth are points. -/
theorem teeth_named (g : Basis C c x z) (h : ∀ i < c.count, ∃ A B : C.Point, Formed c x i A B) (q) : ∃ P : C.Point, At x (c.tooth q) P := by
  have sp (i : ℕ) := (g.spare (i % 7 + 1) (by omega) (by omega)).2.2
  unfold Case.tooth
  split_ifs with a b d
  · by_cases e : q - 7 * c.rows < c.count
    · exact let ⟨_, B, f⟩ := h _ e; ⟨B, f.2.1⟩
    · rw [Case.source, if_neg e, add_right_comm]; exact ⟨_, sp _⟩
  · exact ⟨_, g.base⟩
  · have lt : c.key.idxOf q < c.key.length := List.idxOf_lt_length_of_mem (g.keys.2 q d b)
    obtain ⟨A, _, f⟩ := h _ lt
    have := f.1
    rw [Case.source, if_pos (show _ < c.count from lt), if_pos (by decide), Case.keyOf, List.getD_eq_getElem _ _ lt, List.getElem_idxOf] at this
    exact ⟨A, this⟩
  · exact ⟨_, sp _⟩

/-- STATUS: the columns add up to G and the weighted defects. -/
theorem columns_sum (k : K.Of C R) (g : Basis C c x z) {half : ℕ → ℕ} (lt : ∀ j, half j < C.n)
    (e : ∀ q, 2 * (half q : C.S) = (if q = 0 then 1 - 2 * 2 ^ (8 * C.bytes) + ∑ i ∈ range (7 * (c.all - c.rows)), (weightOf K c z i : C.S) * x (c.source i 4) else 0) -
      ∑ i ∈ range (7 * (c.all - c.rows)) with c.keyOf i = q, (weightOf K c z i : C.S) * x (c.source i 5))
    {T : ℕ → C.Point} (hT : ∀ q < 7 * c.all, At x (c.tooth q) (T q)) :
    climb (column K c (bitsOf K c z half) T) (8 * C.bytes) (2 • C.G) = C.G + ∑ i ∈ range c.count, weightAt 0 (2 * strip K) (beNat (z i)) • defect c x i (T (c.keyOf i)) (T (7 * c.rows + i)) := by
  have rows : 0 < c.rows ∧ c.rows ≤ c.all ∧ c.keys ≤ 7 * c.rows ∧ c.count ≤ 7 * (c.all - c.rows) := by unfold Case.all Case.rows Case.keys; omega
  have st : 128 ≤ 2 * strip K ∧ 2 * strip K ≤ 8 * C.bytes ∧ C.n ≤ 2 ^ (8 * C.bytes) := by
    have := C.n_lt_p; have := C.p_upper
    unfold strip stripOf; rw [k.bits]; rcases g.curve with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at this ⊢ <;> rw [b] <;> exact ⟨by decide, by decide, by omega⟩
  let B : Signs C := ⟨7 * c.all, 8 * C.bytes, T, fun _ => 0, fun q => if q < 7 * c.rows then 8 * C.bytes else 2 * strip K, bitsOf K c z half⟩
  have long (q) (hq : q < 7 * c.rows) := B.factor_long (q := q) (k := half q) rfl (by simpa only [B, if_pos hq] using st.2.2) (by simp only [B, if_pos hq]; omega) (lt q) (by simp only [B, bitsOf, if_pos hq, shift, k.size, k.n])
  have dr (i) : drawn c z i < 2 ^ (2 * strip K) := by
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) st.1)
    unfold drawn; split
    · simpa [g.random i ‹_›] using beNat_lt (z i)
    · decide
  have col : column K c (bitsOf K c z half) T = fun j => if j < 8 * C.bytes then B.column j else column K c (bitsOf K c z half) T j := funext fun j => by
    split <;> rename_i hj
    swap; · rfl
    have sp (n) : ∑ r ∈ range n, cell (bitsOf K c z half) T r j = ∑ q ∈ range (7 * n), sg ((bitsOf K c z half q).testBit j) • T q := by
      induction n with
      | zero => rfl
      | succ n ih => rw [sum_range_succ, ih, mul_add, mul_one, sum_range_add]; rfl
    rw [column, sp, Signs.column]
    simp only [B, Signs.cell, zero_le, true_and, zero_add, tsub_zero]
    split <;> rename_i h2
    · exact sum_congr rfl fun q _ => by rw [if_pos (by split <;> omega)]
    · rw [show 7 * c.all = 7 * c.rows + 7 * (c.all - c.rows) by omega, sum_range_add, sum_eq_zero (s := range (7 * (c.all - c.rows))) fun q _ => by rw [if_neg (by rw [if_neg (by omega)]; omega)], add_zero]
      exact sum_congr rfl fun q hq => by rw [if_pos (mem_range.1 hq), if_pos hj]
  have := B.equation (fun q hq => ?_) (g := 0) (n := 7 * (c.all - c.rows)) (show 0 < 7 * c.all by omega) ((hT 0 (by omega)).unique (by rw [Case.tooth, if_neg (by omega), if_pos rfl]; exact g.base))
    (κ := c.keyOf) (ρ := (7 * c.rows + ·)) (fun i hi => ⟨by have := keyOf_lt c i; show _ < 7 * c.all; omega, by show _ < 7 * c.all; omega⟩) (weightOf K c z) (fun i => x (c.source i 4)) (fun i => x (c.source i 5)) fun q hq => ?_
  · rw [col, climb_eq, sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)], ← climb_eq, this, ← Nat.add_sub_cancel' rows.2.2.2, sum_range_add, sum_eq_zero (s := range (_ - _)) fun i hi => ?_, add_zero]
    · exact congrArg _ (sum_congr rfl fun i hi => by rw [weightOf, drawn, if_pos (mem_range.1 hi)]; rfl)
    have := mem_range.1 hi
    obtain ⟨-, h0, sp⟩ := g.spare ((c.count + i) % 7 + 1) (by omega) (by omega)
    have t := hT (7 * c.rows + (c.count + i)) (by omega)
    rw [Case.tooth, if_pos (by omega), Nat.add_sub_cancel_left] at t
    simp only [Case.source, if_neg (show ¬ c.count + i < c.count by omega), add_right_comm 4000, Nat.reduceAdd] at t ⊢
    rw [h0, show B.point _ = _ from t.unique sp]; simp
  · by_cases h : q < 7 * c.rows
    · exact ⟨by simp [B, h], (long q h).1⟩
    · simp only [B, if_neg h, bitsOf]; exact ⟨by omega, dr _⟩
  · by_cases h : q < 7 * c.rows
    · rw [(long q h).2, e, (filter_eq_empty_iff (p := fun i => 7 * c.rows + i = q)).2 fun i _ => by omega, sum_empty, sub_zero]
    · rw [B.factor_short, if_neg (by omega), (filter_eq_empty_iff (p := fun i => c.keyOf i = q)).2 fun i _ => by have := keyOf_lt c i; omega,
        show (range (7 * (c.all - c.rows))).filter (7 * c.rows + · = q) = {q - 7 * c.rows} by have : q < 7 * c.all := hq; ext; simp; omega]
      simp [B, h, bitsOf, weightOf]

/-- STATUS: what a group of claims returns, if keys with different numbers differ. -/
theorem group_real (k : K.Of C R) (g : Given C ι c x z) : ∃ r, (group (S) K c (x 4002) (x 4003)).Holds (D) r ∧ ∃ o, r = [[o]] ∧ Outcome C K c x z o := by
  have src (i q) (h : q = 0 ∨ q = 2) : c.source i (q + 1) = c.source i q + 1 := by unfold Case.source; rcases h with rfl | rfl <;> split <;> rfl
  have no (o) (h : o = 2 ∨ o = 1 ∧ ∃ i < c.count, ¬ ∃ A B : C.Point, Formed c x i A B ∧ defect c x i A B = 0) : ∃ u, [[o]] = [[u]] ∧ Outcome C K c x z u := by
    rcases h with rfl | ⟨rfl, h⟩
    exacts [⟨_, rfl, le_rfl, nofun, nofun⟩, ⟨_, rfl, by decide, nofun, fun _ => h⟩]
  refine sorted_real k g (fun ⟨i, hi, bad⟩ => no 1 (.inr ⟨rfl, i, hi, fun ⟨A, B, f, _⟩ => bad ⟨fun q hq => ?_, f.2.2⟩⟩)) fun ok => ?_
  · interval_cases q
    exacts [f.1.1, src i 0 (.inl rfl) ▸ f.1.2.1, f.2.1.1, src i 2 (.inr rfl) ▸ f.2.1.2.1]
  obtain ⟨n1, half, hh, eh⟩ := halves_real k g ok
  obtain ⟨n2, sb⟩ := signs_real k g hh
  obtain ⟨n3, off, met, tab, e1, e2, on, ht, tt⟩ := tabled_real k g ok
  obtain ⟨q, hq, oq⟩ := g.start
  obtain ⟨n4, met', E, v, es, sum⟩ := total_real k g.curve sb ht met oq
  have op := (ran (ι := laid [] fun h => if h < 1000 then (S).num 0 else if h < 2000 then (S).num 0 else (S).num 0) k 2 (Q := (· = _)) (fun _ s => s) nofun).1
  dsimp only
  rw [call_real 2, op, e1, e2, show [(S).inp 30, (S).inp 31, kept (S) ([0] :: listed (C := C) [(0, 1), (0, 1), (1, 1)]) 5, kept (S) ([0] :: listed (C := C) [(0, 1), (0, 1), (1, 1)]) 6] = listed [q, (1, 1)] by
    rw [inp_real, inp_real, hq.1, hq.2]; rfl]
  generalize List.foldl _ _ _ = s at n4 es ⊢
  obtain ⟨N, _⟩ := s
  cases es
  obtain ⟨cl, n5⟩ := ran (ι := laid [(30, [off.val]), (31, [met'.val])] fun h => if h < 1000 then (S).num 0 else if h < 2000 then (S).num 0 else (S).num 0) k 10 (Q := (· = _)) (fun _ s => s (off, met') ⟨rfl, rfl⟩) nofun
  obtain ⟨eq, n6⟩ := vals_of (equal_real (R := R) (ι := laid ((10, [x 4002]) :: (11, [x 4003]) :: (List.range 4).map fun j => (20 + j, nth (S) (listed [v, (E ^ 2, E ^ 3)]) j)) (S).inp) (r := v) (z := (E ^ 2, E ^ 3))
    rfl rfl g.base.1 g.base.2.1 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) ⟨_, _, rfl⟩
  have N := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨n1, n2⟩, n3⟩, n4⟩, n5⟩
  simp only [call_real, num_real, with_real] at cl eq N n6 ⊢
  rw [cl, eq]
  simp only [nth_real, listed, List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, zero_real, ZMod.val_eq_zero]
  by_cases o0 : off = 0
  swap
  · refine ⟨_, fork_if N (absurd · o0) fun _ => status_holds 1, no 1 (.inr ⟨rfl, by_contra fun h => o0 (on.2 fun q _ => teeth_named g.basis (fun i hi => ?_) q)⟩)⟩
    obtain ⟨A, B, f, -⟩ := by_contra fun c => h ⟨i, hi, c⟩
    exact ⟨A, B, f⟩
  by_cases m0 : met' = 0
  · exact ⟨_, fork_if N (fun _ => fork_if nofun (fun _ => status_holds 2) (absurd m0)) (absurd o0), no 2 (.inl rfl)⟩
  by_cases E0 : E ^ 2 = 0
  · exact ⟨_, fork_if N (fun _ => fork_if nofun (absurd · m0) fun _ => fork_if n6 (fun _ => status_holds 2) (absurd E0)) (absurd o0), no 2 (.inl rfl)⟩
  choose! T hT using on.1 o0
  have le : 7 * c.all ≤ teeth K c := by
    unfold teeth Batch.side; rw [k.bits]; rcases g.curve with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> omega
  have rows : c.rows ≤ c.all ∧ c.count ≤ 7 * (c.all - c.rows) := by unfold Case.all; omega
  have E1 : E ≠ 0 := fun c => E0 (by simp [c])
  have o := (sum m0).2 T (tt T hT (sum m0).1) E1
  rw [columns_sum k g.basis (fun j => (hh j).2) eh fun q h => hT q (by omega)] at o
  have iff := (Half.equal_iff E1 o g.base.2.2).trans add_eq_left
  rw [← two_mul] at iff
  have fm (i) (hi : i < c.count) : Formed c x i (T (c.keyOf i)) (T (7 * c.rows + i)) := by
    have a := hT (7 * c.rows + i) (by omega)
    rw [Case.tooth, if_pos (by omega), Nat.add_sub_cancel_left] at a
    exact ⟨(tooth_key g.basis hi).2 ▸ hT _ (by have := (tooth_key g.basis hi).1; omega), a, (ok i hi).2⟩
  by_cases s0 : ∑ i ∈ range c.count, weightAt 0 (2 * strip K) (beNat (z i)) • defect c x i (T (c.keyOf i)) (T (7 * c.rows + i)) = 0
  · exact ⟨_, fork_if N (fun _ => fork_if nofun (absurd · m0) fun _ => fork_if n6 (absurd · E0) fun _ => fork_if nofun (fun _ => status_holds 0) (absurd (iff.2 s0))) (absurd o0),
      0, rfl, by decide, fun _ => ⟨_, _, fm, s0⟩, nofun⟩
  · refine ⟨_, fork_if N (fun _ => fork_if nofun (absurd · m0) fun _ => fork_if n6 (absurd · E0) fun _ => fork_if nofun (fun c => absurd (iff.1 c) s0) fun _ => status_holds 1) (absurd o0),
      no 1 (.inr ⟨rfl, by_contra fun h => s0 (sum_eq_zero fun i hi => ?_)⟩)⟩
    have hi := mem_range.1 hi
    obtain ⟨A, B, f, d⟩ := by_contra fun c => h ⟨i, hi, c⟩
    rw [(fm i hi).1.unique f.1, (fm i hi).2.1.unique f.2.1, d, zsmul_zero]

omit [Routines] in
/-- STATUS: if a claim is not true, the equation holds for at most one in 2^128 of all choices of the random numbers. -/
theorem equation_rare (bad : ∃ i < c.count, ¬ ∃ A B : C.Point, Formed c x i A B ∧ defect c x i A B = 0) :
    Vartime.share (fun r : Fin c.count → Fin (2 ^ 128) => Equation C K c x fun i => if h : i < c.count then r ⟨i, h⟩ else 0) ≤ 1 / 2 ^ 128 := by
  by_cases f : ∀ i < c.count, ∃ A B : C.Point, Formed c x i A B
  · choose! A B f using f
    obtain ⟨j, hj, bad⟩ := bad
    refine le_of_eq_of_le (congrArg _ (funext fun r => propext ?_)) (weightAt_sound («D» := fun i : Fin c.count => defect c x i (A i) (B i)) (j := ⟨j, hj⟩) (fun e => bad ⟨_, _, f j hj, e⟩) (fun _ => 0) fun _ => 2 * strip K)
    have e (A' B' : ℕ → C.Point) (f' : ∀ i < c.count, Formed c x i (A' i) (B' i)) : ∑ i ∈ range c.count, weightAt 0 (2 * strip K) (if h : i < c.count then r ⟨i, h⟩ else 0) • defect c x i (A' i) (B' i) =
        ∑ i : Fin c.count, weightAt 0 (2 * strip K) (r i) • defect c x i (A i) (B i) := by
      rw [sum_range]; exact sum_congr rfl fun i _ => by rw [dif_pos i.2, (f' i i.2).1.unique (f i i.2).1, (f' i i.2).2.1.unique (f i i.2).2.1]
    exact ⟨fun ⟨A', B', f', s⟩ => e A' B' f' ▸ s, fun s => ⟨A, B, f, (e A B f).trans s⟩⟩
  · rw [Vartime.share, filter_eq_empty_iff.2 fun r _ ⟨A, B, f', _⟩ => f fun i hi => ⟨_, _, f' i hi⟩]; simp

omit [Routines] in
/-- STATUS: for claims of which one is not true, SAME comes for at most one in 2^128 of all choices of the random bytes. -/
theorem same_rare (bad : ∃ i < c.count, ¬ ∃ A B : C.Point, Formed c x i A B ∧ defect c x i A B = 0) :
    Vartime.share (fun r : Fin c.count → Fin (2 ^ 128) => Outcome C K c x (fun i => beBytes 16 (if h : i < c.count then r ⟨i, h⟩ else 0)) 0) ≤ 1 / 2 ^ 128 := by
  refine le_of_eq_of_le (congrArg _ (funext fun r => ?_)) (equation_rare (K := K) bad)
  have e (i) : beNat (beBytes 16 (if h : i < c.count then r ⟨i, h⟩ else 0)) = if h : i < c.count then (r ⟨i, h⟩ : ℕ) else 0 := by
    rw [beNat_beBytes]; split
    · exact (r _).2
    · decide
  simp only [Outcome, e, zero_le, true_and, true_imp_iff, zero_ne_one, false_imp_iff, and_true]

end NistP.Small.Batch
