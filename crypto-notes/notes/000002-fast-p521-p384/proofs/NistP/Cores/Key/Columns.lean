import NistP.Cores.Key.Apart
/-! # Rows of four points added up in columns: no sum is exceptional on the comb entries of one point -/
namespace NistP.Cores
open NistP.Sched

/-- The sum after the rows up to `r`: `e` times the first row, then twice the sum and a row. -/
def columnSum {A : Type} [AddCommGroup A] (e : Int) (E : Nat → A) : Nat → A
  | 0 => e • (E 0 + E 1 + E 2 + E 3)
  | r + 1 => (2 : Int) • columnSum e E r + (E (4 * (r + 1)) + E (4 * (r + 1) + 1) + E (4 * (r + 1) + 2) + E (4 * (r + 1) + 3))

def two (c : Int) (i : Nat) : Lin := [(c, i), (c, i + 1)]

def columnLin (e : Int) : Nat → Lin
  | 0 => two e 0 ++ two e 2
  | r + 1 => (columnLin e r).map (fun t => (2 * t.1, t.2)) ++ (two 1 (4 * (r + 1)) ++ two 1 (4 * (r + 1) + 2))

def rowLins (e : Int) (r : Nat) : List Lin :=
  [[(1, 4 * r), (-1, 4 * r + 1)], two 1 (4 * r), [(1, 4 * r + 2), (-1, 4 * r + 2 + 1)], two 1 (4 * r + 2),
    two 1 (4 * r) ++ two (-1) (4 * r + 2), two 1 (4 * r) ++ two 1 (4 * r + 2), columnLin e r]

def nextLins (e : Int) (r : Nat) : List Lin :=
  [columnLin e r ++ two (-1) (4 * (r + 1)), columnLin e r ++ two 1 (4 * (r + 1)),
    columnLin e r ++ two (-1) (4 * (r + 1) + 2), columnLin e r ++ two 1 (4 * (r + 1) + 2)]

def columnLins (cols : Nat) (e : Int) : List Lin := (List.range cols).flatMap (rowLins e) ++ (List.range (cols - 1)).flatMap (nextLins e)

variable {A : Type} [AddCommGroup A]

def Apart (P Q : A) : Prop := P ≠ Q ∧ P ≠ -Q

structure Columns (cols : Nat) (e : Int) (E : Nat → A) : Prop where
  low : ∀ r < cols, Apart (E (4 * r)) (E (4 * r + 1))
  high : ∀ r < cols, Apart (E (4 * r + 2)) (E (4 * r + 3))
  halves : ∀ r < cols, Apart (E (4 * r) + E (4 * r + 1)) (E (4 * r + 2) + E (4 * r + 3))
  sum : ∀ r < cols, columnSum e E r ≠ 0
  nextLow : ∀ r, r + 1 < cols → Apart (columnSum e E r) (E (4 * (r + 1)) + E (4 * (r + 1) + 1))
  nextHigh : ∀ r, r + 1 < cols → Apart (columnSum e E r) (E (4 * (r + 1) + 2) + E (4 * (r + 1) + 3))

theorem lin_append (env : List A) : ∀ a b : Lin, Lin.eval env (a ++ b) = Lin.eval env a + Lin.eval env b
  | [], _ => (zero_add _).symm
  | _ :: a, b => by simp only [List.cons_append, Lin.eval, lin_append env a b, add_assoc]

theorem lin_twice (env : List A) : ∀ a : Lin, Lin.eval env (a.map fun t => (2 * t.1, t.2)) = (2 : Int) • Lin.eval env a
  | [] => (smul_zero _).symm
  | _ :: a => by simp only [List.map_cons, Lin.eval, lin_twice env a, smul_add, mul_smul]

theorem columns_of {cols e} {E : Nat → A} (h : ∀ l ∈ columnLins cols e, Lin.eval ((List.range (4 * cols)).map E) l ≠ 0) : Columns cols e E := by
  generalize hv : (List.range (4 * cols)).map E = env at h
  have g : ∀ i < 4 * cols, env.getD i 0 = E i := fun i hi => by simp [← hv, List.getD_eq_getElem?_getD, hi]
  have t : ∀ c i, i + 1 < 4 * cols → Lin.eval env (two c i) = c • (E i + E (i + 1)) := fun c i hi => by
    simp only [two, Lin.eval, g i (by omega), g _ hi, add_zero, smul_add]
  have s : ∀ r < cols, Lin.eval env (columnLin e r) = columnSum e E r := fun r => by
    induction r with
    | zero => intro hr; rw [columnLin, lin_append, t _ _ (by omega), t _ _ (by omega), columnSum, ← smul_add, ← add_assoc]
    | succ r ih => intro hr; rw [columnLin, lin_append, lin_append, lin_twice, ih (by omega), t _ _ (by omega), t _ _ (by omega), columnSum, one_smul, one_smul, ← add_assoc (_ + _)]
  have row : ∀ r < cols, ∀ l ∈ rowLins e r, Lin.eval env l ≠ 0 := fun r hr l m =>
    h l (List.mem_append_left _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, m⟩))
  have next : ∀ r, r + 1 < cols → ∀ l ∈ nextLins e r, Lin.eval env l ≠ 0 := fun r hr l m =>
    h l (List.mem_append_right _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 (by omega), m⟩))
  simp only [rowLins, nextLins, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, lin_append] at row next
  have ap : ∀ {P Q : A}, P + -Q ≠ 0 → P + Q ≠ 0 → Apart P Q := fun a b => ⟨fun c => a (by rw [c, add_neg_cancel]), fun c => b (by rw [c, neg_add_cancel])⟩
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => s r hr ▸ (row r hr).2.2.2.2.2.2, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨a, b, -⟩ := row r hr
    rw [t _ _ (by omega), one_smul] at b
    exact ap (by simpa only [Lin.eval, g _ (show 4 * r < _ by omega), g _ (show 4 * r + 1 < _ by omega), one_smul, neg_smul, add_zero] using a) b
  · obtain ⟨-, -, a, b, -⟩ := row r hr
    rw [t _ _ (by omega), one_smul] at b
    exact ap (by simpa only [Lin.eval, g _ (show 4 * r + 2 < _ by omega), g _ (show 4 * r + 2 + 1 < _ by omega), one_smul, neg_smul, add_zero] using a) b
  · obtain ⟨-, -, -, -, a, b, -⟩ := row r hr
    rw [t _ _ (by omega), t _ _ (by omega), one_smul] at a b
    exact ap (by rwa [neg_one_smul] at a) (by rwa [one_smul] at b)
  · obtain ⟨a, b, -⟩ := next r hr
    rw [s r (by omega), t _ _ (by omega)] at a b
    exact ap (by rwa [neg_one_smul] at a) (by rwa [one_smul] at b)
  · obtain ⟨-, -, a, b⟩ := next r hr
    rw [s r (by omega), t _ _ (by omega)] at a b
    exact ap (by rwa [neg_one_smul] at a) (by rwa [one_smul] at b)

theorem Apart.neg {P Q : A} (h : Apart P Q) : Apart (-P) (-Q) := ⟨fun c => h.1 (neg_injective c), fun c => h.2 (neg_injective c)⟩

theorem Apart.neg_left {P Q : A} (h : Apart P Q) : Apart (-P) Q := ⟨fun c => h.2 (by rw [← c, neg_neg]), fun c => h.1 (neg_injective c)⟩

variable {cols : Nat} {e : Int} {E : Nat → A}

/-- The pair after row `r + 1`. -/
theorem Columns.pair (h : Columns cols e E) {r : Nat} (hr : r + 1 < cols) :
    Apart (columnSum e E r + (E (4 * (r + 1)) + E (4 * (r + 1) + 1))) (columnSum e E r + (E (4 * (r + 1) + 2) + E (4 * (r + 1) + 3))) :=
  ⟨fun c => (h.halves _ hr).1 (add_left_cancel c), fun c => h.sum _ hr (by
    rw [columnSum, ← add_eq_zero_iff_eq_neg.2 c, two_zsmul]; abel)⟩

/-- What a column asks of the sum so far and of row `r + 1`. -/
theorem Columns.row (h : Columns cols e E) {r : Nat} (hr : r + 1 < cols) {S : A} (hS : S = columnSum e E r ∨ S = -columnSum e E r) :
    E (4 * (r + 1)) ≠ E (4 * (r + 1) + 1) ∧ E (4 * (r + 1)) ≠ -E (4 * (r + 1) + 1) ∧ E (4 * (r + 1) + 2) ≠ E (4 * (r + 1) + 3) ∧
    E (4 * (r + 1) + 2) ≠ -E (4 * (r + 1) + 3) ∧ S ≠ E (4 * (r + 1)) + E (4 * (r + 1) + 1) ∧ S ≠ -E (4 * (r + 1)) - E (4 * (r + 1) + 1) ∧
    S ≠ E (4 * (r + 1) + 2) + E (4 * (r + 1) + 3) ∧ S ≠ -E (4 * (r + 1) + 2) - E (4 * (r + 1) + 3) := by
  have a := h.nextLow r hr
  have b := h.nextHigh r hr
  rw [← neg_add', ← neg_add']
  rcases hS with rfl | rfl
  · exact ⟨(h.low _ hr).1, (h.low _ hr).2, (h.high _ hr).1, (h.high _ hr).2, a.1, a.2, b.1, b.2⟩
  · exact ⟨(h.low _ hr).1, (h.low _ hr).2, (h.high _ hr).1, (h.high _ hr).2, a.neg_left.1, a.neg_left.2, b.neg_left.1, b.neg_left.2⟩

/-- STATUS: if the check passes, no sum of the columns is exceptional on the points that a number of `High` picks. -/
theorem columns_comb (C : Curve) {k : KeyForm} {flips e} (ok : apartOk C.n k.cols k.teeth flips (columnLins k.cols e) = true) {P : C.Point} (hP : P ≠ 0) {h : Nat}
    (hh : High C.n (k.cols * k.teeth.sum) h) : Columns k.cols e fun i => combPick k flips h i • P :=
  columns_of (apartOk_sound ok (C.addOrderOf_eq hP) hh)

end NistP.Cores
