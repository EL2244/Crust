import NistP.Protocol.BatchApi

/-!
# A point `R` that is given twice can leave a batch inconclusive

The points `R_0` and `R_q` of a call are the first two of one table. If they are equal, the first job of the tables divides by
zero; and in a table of two points the entry `R_0 - R_q` is the point at infinity, which no routine can hold. An honest
signature that stands twice in a list, at these places, is such an input. At most other pairs of places nothing fails.
-/
namespace NistP.Vartime
open Finset Api Curve
variable {C : Curve}

open private keyRounds_adds withPoints_ok lt_size from NistP.Protocol.BatchApi
open private runTurn_ok store_ok from NistP.Protocol.SignTables

/-- STATUS: (Negative) In a call with more than `q` and at most `2 q` signatures whose points decode and in which `R_0 = R_q`, the
model of `batchAdd` is inconclusive, for all routines that meet their contracts. -/
theorem batchAdd_repeated (o : Routines C) (st room : ℕ → Aff C) {count : ℕ} (h1 : groupSize C.toParams < count)
    (h2 : count ≤ 2 * groupSize C.toParams) (e z : Bytes) {A R : Bytes} (dec : ∀ j < count, Decodes C A R j)
    (h : lane (C.bytes + 1) 0 R = lane (C.bytes + 1) (groupSize C.toParams) R) :
    (batchAdd o st room count e A z R).1 = .infinity := by
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  have hc : count ≤ 8 * groupSize C.toParams := by omega
  simp only [batchAdd]
  rw [ite_eq_left ⟨⟨by omega, hc⟩, (decodes_iff count e A R).2 dec⟩]
  refine ite_eq_left (by_contra fun hok => ?_)
  rw [Bool.not_eq_true] at hok
  obtain ⟨-, -, -, h8, hp⟩ := plan_ok hc e A R
  have hs : tableCount (groupSize C.toParams) count (dealtKeys C.toParams count e A) 0 = 2 := by
    rw [tableCount, ite_eq_left (show 0 < _ from hq)]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have := o.tables_exact (fun t _ => h8 t) (fun t ht => withPoints_ok
    (sizes := tableCount (groupSize C.toParams) count (dealtKeys C.toParams count e A))
    (point := fun t m => lift C (tablePoint C.toParams R (dealtKeys C.toParams count e A) t m)) (h8 t) ht (hp dec t))
    (Bool.or_eq_false_iff.1 (keyRounds_adds o _ hok).1).1 0 (by omega) (by omega) 1 (by rw [hs]; decide)
  refine this.ne_zero ?_
  simp only [hs, tablePoint, show 0 < groupSize C.toParams from hq, ite_true, sum_range_one, Nat.add_one_sub_one,
    zero_add, mul_zero, mul_one, h]
  simp [sgn]

private theorem first_job {q : ℕ} (hq : 1 ≤ q) {sizes : ℕ → ℕ} (h2 : 2 ≤ sizes 0) (h8 : sizes 0 ≤ 8) :
    ∃ j L, allJobs q sizes 0 = j :: L ∧ j.s = 256 * q ∧ j.t = 256 * q + 1 := by
  obtain ⟨j, L, e, a, b⟩ : ∃ j L, tableJobs (sizes 0) 0 = j :: L ∧ j.s = 128 ∧ j.t = 129 := by
    generalize sizes 0 = s at h2 h8
    interval_cases s <;> exact ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, 2 * q = k + 1 := ⟨2 * q - 1, by omega⟩
  refine ⟨j.placed q 0, _, by
    simp only [allJobs, hk, List.range_succ_eq_map, List.flatMap_cons, e, List.map_cons, List.cons_append]; rfl, ?_⟩
  simp [Job.placed, rowOf, a, b]

/-- Routines whose tables give up if the first two points of table 0 have one x-coordinate. -/
private def Stalls (o : Routines C) : Prop := ∀ (sizes : ℕ → ℕ) (mem : ℕ → Aff C), 2 ≤ sizes 0 → sizes 0 ≤ 8 →
  (mem (256 * groupSize C.toParams)).1 = (mem (256 * groupSize C.toParams + 1)).1 → (o.tables sizes mem).2 = true

private theorem makeTables_stalls {q : ℕ} (hq : 1 ≤ q) {run : Rows C → List Job → Rows C}
    (keep : ∀ s L, (run s L).2 = false → s.2 = false)
    (first : ∀ s j L, (run s (j :: L)).2 = false → (s.1 j.t).1 - (s.1 j.s).1 ≠ 0) {sizes : ℕ → ℕ} {mem : ℕ → Aff C}
    (h2 : 2 ≤ sizes 0) (h8 : sizes 0 ≤ 8) (h : (mem (256 * q)).1 = (mem (256 * q + 1)).1) :
    (makeTables run q sizes mem).2 = true := by
  by_contra hz
  rw [Bool.not_eq_true] at hz
  obtain ⟨j, L, e, a, b⟩ := first_job hq h2 h8
  have h0 := keep _ _ (keep _ _ (keep _ _ hz))
  have same {r : ℕ} (hr : 256 * q ≤ r) :
      store mem ((List.range (2 * q)).map fun t => (128 * t, mem (256 * q + 8 * t))) r = mem r :=
    store_ok (Q := (· = mem r)) (fun x hx e => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      have := List.mem_range.1 ht
      simp only at e; omega) (.inr rfl)
  rw [e] at h0
  refine first _ _ _ h0 ?_
  simp only [a, b, same le_rfl, same (Nat.le_succ _), h, sub_self]

private theorem stalls (inv : C.F → C.F) (h : ∀ x ≠ 0, inv x = x⁻¹) {k : ℕ} (hk : k ≤ 3) (o : Routines C) :
    Stalls (plainRoutines inv h) ∧ Stalls (laneRoutines hk inv h o) := by
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  refine ⟨fun _ _ => makeTables_stalls hq (fun s L hz => (runTurn_ok _ (runTurn_ok _ hz).1).1) fun s j L hz => ?_,
    fun _ _ => makeTables_stalls hq (fun s L hz => ?_) fun s j L hz => ?_⟩
  · have := (runTurn_ok _ hz).1
    obtain ⟨c, hc⟩ : ∃ c, 64 * groupSize C.toParams = c + 1 := ⟨64 * groupSize C.toParams - 1, by omega⟩
    rw [hc, List.take_succ_cons, runTurn, ite_eq_right (by simp), Bool.or_eq_false_iff] at this
    exact (sharedInv_exact h this.2 (i := 0) (by simp)).1
  · unfold runLanes at hz
    split at hz
    exacts [hz, (Bool.or_eq_false_iff.1 hz).1]
  · rw [runLanes, ite_eq_right (by simp), Bool.or_eq_false_iff] at hz
    exact (laneInv_exact k h hz.2 (i := 0) (by simp)).1

private theorem lt_callSize {q m : ℕ} (hq : 1 ≤ q) (hm : q < m) : q < callSize q m ∧ callSize q m ≤ 8 * q := by
  have a := Nat.div_add_mod (m + 8 * q - 1) (8 * q)
  have a' := Nat.mod_lt (m + 8 * q - 1) (show 0 < 8 * q by omega)
  have h2 : 1 ≤ (m + 8 * q - 1) / (8 * q) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h3 : (m + q - 1) / q < 8 * ((m + 8 * q - 1) / (8 * q)) + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq, add_mul, mul_right_comm]; omega
  unfold callSize
  generalize (m + 8 * q - 1) / (8 * q) = c at *
  have h4 : c + 1 ≤ (m + q - 1) / q := by
    rw [Nat.le_div_iff_mul_le hq, add_mul]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' h2
    rw [mul_add, mul_assoc, mul_comm q d] at a
    rw [add_mul]
    rcases d with _ | d
    · omega
    · rw [add_mul] at a ⊢; omega
  generalize (m + q - 1) / q = g at *
  have h5 : 2 ≤ (g + c - 1) / c := (Nat.le_div_iff_mul_le h2).2 (by omega)
  have h6 : (g + c - 1) / c ≤ 8 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2).2 (by omega))
  exact ⟨lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right q h5), Nat.mul_le_mul_right q h6⟩

private theorem Stalls.run {o : Routines C} (ho : Stalls o) (room : ℕ → ℕ → Aff C) (s : Bytes) {m : ℕ}
    (hm : groupSize C.toParams < m) (e z : Bytes) {A R : Bytes} (dec : ∀ j < m, Decodes C A R j)
    (h : lane (C.bytes + 1) 0 R = lane (C.bytes + 1) (groupSize C.toParams) R) :
    batchRun o room s m e A z R = .infinity := by
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  obtain ⟨c1, c2⟩ := lt_callSize hq hm
  have add (st room) {count : ℕ} (h1 : groupSize C.toParams < count) (h2 : count ≤ 8 * groupSize C.toParams)
      (h3 : count ≤ m) : (batchAdd o st room count e A z R).1 = .infinity := by
    simp only [batchAdd]
    rw [ite_eq_left ⟨⟨by omega, h2⟩, (decodes_iff count e A R).2 fun j hj => dec j (by omega)⟩]
    refine ite_eq_left (by_contra fun hok => ?_)
    rw [Bool.not_eq_true] at hok
    have h8 := (plan_ok h2 e A R).2.2.2.1 0
    have hs : 1 < tableCount (groupSize C.toParams) count (dealtKeys C.toParams count e A) 0 := by
      rw [tableCount, ite_eq_left (show 0 < _ from hq), lt_size hq]; omega
    refine absurd (ho _ _ hs h8 ?_) (by rw [(Bool.or_eq_false_iff.1 (keyRounds_adds o _ hok).1).1]; decide)
    simp only [withPoints]
    rw [ite_eq_left (by omega), ite_eq_left (by omega : 256 * _ ≤ _ + 1 ∧ _)]
    simp [tablePoint, show 0 < groupSize C.toParams from hq, hs, lt_trans zero_lt_one hs, h]
  have loop (k : ℕ) : (batchLoop o (batchStart C s) room (callSize (groupSize C.toParams) m) m e A z R (k + 1)).1 =
      .infinity := by
    induction k with
    | zero =>
      simp only [batchLoop, mul_zero, List.drop_zero, Nat.sub_zero, show 0 < m by omega, and_self, ite_true]
      exact add _ _ (by omega) (by omega) (by omega)
    | succ k ih => rw [batchLoop]; simp only [ih, reduceCtorEq, false_and, ite_false]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [batchRun, loop, reduceCtorEq, ite_false]

/-- STATUS: (Negative) Given an inversion that is right on non-zero elements, the run of the three models with the plain
routines, or with sums and tables in 1, 2, 4 or 8 vector lanes, over more than `q` signatures whose points decode is
inconclusive if `R_0 = R_q`. -/
theorem batchRun_repeated (inv : C.F → C.F) (hi : ∀ x ≠ 0, inv x = x⁻¹) {k : ℕ} (hk : k ≤ 3) (o : Routines C)
    (room : ℕ → ℕ → Aff C) (s : Bytes) {m : ℕ} (hm : groupSize C.toParams < m) (e z : Bytes) {A R : Bytes}
    (dec : ∀ j < m, Decodes C A R j) (h : lane (C.bytes + 1) 0 R = lane (C.bytes + 1) (groupSize C.toParams) R) :
    batchRun (plainRoutines inv hi) room s m e A z R = .infinity ∧
      batchRun (laneRoutines hk inv hi o) room s m e A z R = .infinity :=
  ⟨(stalls inv hi hk o).1.run room s hm e z dec h, (stalls inv hi hk o).2.run room s hm e z dec h⟩

end NistP.Vartime
