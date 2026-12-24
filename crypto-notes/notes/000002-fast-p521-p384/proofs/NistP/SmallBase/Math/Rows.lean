import NistP.SmallBase.Math.Tree
import NistP.SmallBase.Math.Ecdsa
/-! # Sums over the rows of combs, from a start at 2P -/
namespace NistP.SmallBase
open Finset
variable {C : Curve} {s : Shape}

/-- The tables of P at scale F. -/
def Scaled (F : C.F) (s : Shape) (P : C.Point) (t : List (List (C.F × C.F))) : Prop :=
  ∀ m < s.count, let k := s.first (m + 1) - s.first m - 1
    Holds F (tableF (fun v => 2 ^ s.tooth (s.first m + v) • P) (2 ^ s.tooth (s.first m + k) • P) k) (2 ^ k) (t.getD m [])

def startOf (s : Shape) (t : List (List (C.F × C.F))) : C.F × C.F := (t.getD s.count []).headD (0, 0)
/-- And behind them a table with the start, 2P, alone. -/
def Begun (F : C.F) (s : Shape) (P : C.Point) (t : List (List (C.F × C.F))) : Prop := Scaled F s P t ∧ Holds F (fun _ => 2 • P) 1 (t.getD s.count [])

/-- There is room for the start in the offset, and beside the largest column. -/
def Ahead (C : Curve) (s : Shape) : Prop := 2 ≤ s.columns ∧ 2 ^ s.columns ≤ (2 ^ (s.columns * s.teeth) - C.n) / 2 ∧ s.bound + 2 < C.n
instance (C : Curve) (s : Shape) : Decidable (Ahead C s) := by unfold Ahead; infer_instance

/-- The entry that a digit names, with its sign, has the signs of the scalar. -/
theorem Shape.mark_spec (s : Shape) (u m j : ℕ) (h : s.first m < s.first (m + 1)) {t : ℕ} (ht : t = s.first (m + 1) - s.first m - 1) :
    s.mark u m j / 2 < 2 ^ t ∧ (if s.mark u m j % 2 = 1 then -1 else 1 : ℤ) •
      tableF (fun w => (Pi.single (s.first m + w) 1 : ℕ → ℤ)) (Pi.single (s.first m + t) 1) t (s.mark u m j / 2) = s.seg u (s.first m) (s.first (m + 1)) j := by
  obtain ⟨a, b⟩ := s.digit_spec u m j h ht
  have e : s.mark u m j / 2 = s.digit u m j / 2 ∧ (if s.mark u m j % 2 = 1 then -1 else 1 : ℤ) = s.flip j * if s.digit u m j % 2 = 1 then -1 else 1 := by
    have e (x : ℕ) : (2 * x + 1) / 2 = x ∧ (2 * x + 1) % 2 = 1 := by omega
    simp only [Shape.mark, Shape.digit, Shape.flip]
    by_cases hb : u.testBit (s.columns * (s.first m + (s.first (m + 1) - s.first m - 1)) + j) <;> by_cases hj : j + 1 = s.columns <;> simp [hb, hj, e, beq_false_of_ne]
  rw [e.1, e.2, mul_smul, b, smul_smul, show s.flip j * s.flip j = 1 by unfold Shape.flip; split <;> rfl, one_smul]
  exact ⟨a, rfl⟩

theorem Room.mark_lt (h : Room C s) (u m j : ℕ) : s.mark u m j / 2 < 2 ^ (s.first (m + 1) - s.first m - 1) := (s.mark_spec u m j (h.first_lt m) rfl).1
theorem Shape.mark_lt (h : Fits C s) (u m j : ℕ) : s.mark u m j / 2 < 2 ^ (s.first (m + 1) - s.first m - 1) := h.mark_lt u m j

/-- The part of column j that table m gives. -/
def Shape.part (s : Shape) (P : C.Point) (u m j : ℕ) : C.Point := s.point P (s.seg u (s.first m) (s.first (m + 1)) j)

theorem Scaled.entry (h : Room C s) {F} {P : C.Point} {t} (ht : Scaled F s P t) {m : ℕ} (hm : m < s.count) (u j : ℕ) :
    Over F (s.part P u m j) ((ops C).entry (t.getD m []) (s.mark u m j)) := by
  have l1 := h.first_lt m
  have l2 := h.first_le (m := m + 1) hm
  obtain ⟨d, e⟩ := s.mark_spec u m j l1 rfl
  obtain ⟨l, H⟩ := ht m hm
  have o := H _ (l ▸ d)
  rw [Shape.part, ← e, map_zsmul, map_tableF, s.point_single P (by omega), tableF, sum_congr rfl fun w hw => by rw [s.point_single P (by simp at hw; omega)]]
  simp only [Ops.entry, List.getD_eq_getElem?_getD (l := t.getD m []), List.getElem?_eq_getElem (l ▸ d), Option.getD_some]
  split
  · rw [neg_smul, one_smul]; exact o.neg
  · rw [one_smul]; exact o

/-- The points of the rows. -/
def Shape.cell (s : Shape) (P Q : C.Point) (u u' k : ℕ) : C.Point :=
  if k / s.columns < s.count then s.part P u (k / s.columns % s.count) (k % s.columns) else s.part Q u' (k / s.columns % s.count) (k % s.columns)

theorem rows_holds (h : Room C s) {F} {P Q : C.Point} {t t'} (ht : Scaled F s P t) (ht' : Scaled F s Q t') (sides u u' : ℕ) :
    Holds F (s.cell P Q u u') (s.columns * (sides * s.count)) ((ops C).rows s sides t t' u u') := by
  refine ⟨by simp [Ops.rows, mul_comm], fun k _ => ?_⟩
  simp only [Ops.rows, List.getElem_map, List.getElem_range, Shape.cell]
  split
  exacts [ht.entry h (Nat.mod_lt _ h.count.1) .., ht'.entry h (Nat.mod_lt _ h.count.1) ..]

theorem Shape.cell_at {P Q : C.Point} {u u' m j} (hj : j < s.columns) (hm : m < s.count) :
    s.cell P Q u u' (s.columns * m + j) = s.part P u m j ∧ s.cell P Q u u' (s.columns * (s.count + m) + j) = s.part Q u' m j := by
  simp [Shape.cell, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hm, hm]

theorem Shape.sum_part (P : C.Point) (u j : ℕ) : ∑ m ∈ range s.count, s.part P u m j = s.col u 0 s.count j • P := by
  have := Shape.sum_seg (s := s) u j 0 s.count
  simp only [zero_add] at this
  simp only [Shape.part, ← map_sum, this]; rfl

theorem Shape.column {P Q : C.Point} {u u' j} (hj : j < s.columns) :
    ∑ m ∈ range (1 * s.count), s.cell P Q u u' (s.columns * m + j) = s.col u 0 s.count j • P ∧
    ∑ m ∈ range (2 * s.count), s.cell P Q u u' (s.columns * m + j) = s.col u 0 s.count j • P + s.col u' 0 s.count j • Q := by
  rw [one_mul, two_mul, sum_range_add, sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 hm)).1, sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 hm)).2, s.sum_part, s.sum_part]
  exact ⟨rfl, rfl⟩

/-- Sums over different tables of one comb never meet. -/
theorem Room.apart' (h : Room C s) {R : C.Point} (hR : R ≠ 0) (w i : ℕ) {S T : Finset ℕ} {m} (hm : m ∈ S) (hd : Disjoint S T) (sS : S ⊆ range s.count) :
    Fine (∑ m ∈ S, s.part R w m i) (∑ m ∈ T, s.part R w m i) := by
  have far {k l v : ℕ} (a : s.first k ≤ v ∧ v < s.first (k + 1)) (b : s.first l ≤ v ∧ v < s.first (l + 1)) : k = l := by
    by_contra c
    rcases Nat.lt_or_gt_of_ne c with x | x <;> have := Shape.first_mono (s := s) (Nat.add_one_le_iff.2 x) <;> omega
  have one (S : Finset ℕ) (v : ℕ) : (∀ m ∈ S, ¬ (s.first m ≤ v ∧ v < s.first (m + 1))) ∧ (∑ m ∈ S, s.seg w (s.first m) (s.first (m + 1)) i) v = 0 ∨
      ∃ m ∈ S, (s.first m ≤ v ∧ v < s.first (m + 1)) ∧ |(∑ m ∈ S, s.seg w (s.first m) (s.first (m + 1)) i) v| = 1 := by
    by_cases e : ∃ m ∈ S, s.first m ≤ v ∧ v < s.first (m + 1)
    · obtain ⟨m, hm, e⟩ := e
      refine .inr ⟨m, hm, e, ?_⟩
      rw [Finset.sum_apply, sum_eq_single_of_mem m hm, Shape.seg, if_pos e, abs_sg]
      exact fun k _ hk => if_neg fun e' => hk (far e' e)
    · exact .inl ⟨fun m hm x => e ⟨m, hm, x⟩, by rw [Finset.sum_apply]; exact sum_eq_zero fun m hm => if_neg fun x => e ⟨m, hm, x⟩⟩
  simp only [Shape.part, ← map_sum]
  refine h.fine hR (fun v => ?_) (v := s.first m) ((h.first_lt _).trans_le (h.first_le (mem_range.1 (sS hm)))) ?_
  · rcases one S v with ⟨-, a⟩ | ⟨k, hk, a, a'⟩ <;> rcases one T v with ⟨-, b⟩ | ⟨l, hl, b, b'⟩ <;> try simp [-Finset.sum_apply, *]
    exact absurd (far a b ▸ hk) (disjoint_right.1 hd hl)
  · rcases one S (s.first m) with ⟨a, -⟩ | ⟨_, _, _, a⟩
    · exact absurd ⟨le_rfl, h.first_lt _⟩ (a m hm)
    · intro e; simp [e] at a

theorem Room.apart (h : Room C s) {R : C.Point} (hR : R ≠ 0) (w i : ℕ) : Apart (s.part R w · i) s.count := fun _ _ ⟨_, hm⟩ _ hd sS _ => h.apart' hR w i hm hd sS

theorem Ahead.add (a : Ahead C s) (k : ℕ) : k + 2 ^ s.columns + s.ahead C.n = k + s.offset C.n := by have := a.2.1; unfold Shape.ahead Shape.offset; omega

/-- All columns of a comb without a start, and with one. -/
theorem Fits.all (h : Fits C s) (a : Ahead C s) {k : ℕ} (hk : k < C.n) :
    ∑ j ∈ range s.columns, 2 ^ j • s.col (k + 2 ^ s.columns + s.ahead C.n) 0 s.count j = 2 * k - C.n ∧
    2 ^ s.columns * 2 + ∑ j ∈ range s.columns, 2 ^ j • s.col (k + s.ahead C.n) 0 s.count j = 2 * k - C.n := by
  obtain ⟨c, hc⟩ : ∃ c, s.columns = c + 1 := ⟨_, (Nat.sub_add_cancel h.columns).symm⟩
  have e (u) : ∑ j ∈ range s.columns, 2 ^ j • s.col u 0 s.count j = acc (s.col u 0 s.count) c 0 := by simp [acc, hc]
  have p := h.places
  have q := a.add k
  have v (u : ℕ) (hu : u < 2 ^ (s.columns * s.teeth)) : acc (s.col u 0 s.count) c 0 = 2 * u - (2 ^ (s.columns * s.teeth) - 1) := by
    unfold Shape.col; rw [Shape.first_zero, Shape.first_count h.count.1]; exact Shape.acc_all h.plain hc hu
  have lt : k + s.offset C.n < 2 ^ (s.columns * s.teeth) := by unfold Shape.offset; omega
  rw [e, e, q, h.acc_all hc hk, v _ (lt_of_le_of_lt (q ▸ Nat.add_le_add_right (Nat.le_add_right ..) _) lt), ← h.acc_all hc hk, v _ lt, ← q]
  exact ⟨rfl, by push_cast; ring⟩

theorem sum_smul_col {G : Type} [AddCommGroup G] (P : G) (α : ℕ → ℤ) (c : ℕ) : ∑ j ∈ range c, 2 ^ j • α j • P = (∑ j ∈ range c, 2 ^ j • α j) • P := by
  simp only [sum_smul, smul_assoc]

/-- The accumulator from the start on, as a multiple of P: no step meets R = T or 2R = −T, but the last for k = 0. -/
theorem Fits.steps (h : Fits C s) (a : Ahead C s) {P : C.Point} (hP : P ≠ 0) {k : ℕ} (hk : k < C.n) : ∃ ρ : ℕ → ℤ, ρ s.columns = 2 ∧ ∀ i < s.columns,
    ρ i = 2 * ρ (i + 1) + s.col (k + s.ahead C.n) 0 s.count i ∧ ρ (i + 1) • P ≠ s.col (k + s.ahead C.n) 0 s.count i • P ∧ (k ≠ 0 → ρ i • P ≠ 0) := by
  obtain ⟨c, hc⟩ : ∃ c, s.columns = c + 1 := ⟨_, (Nat.sub_add_cancel h.columns).symm⟩
  obtain ⟨u, hu⟩ : ∃ u, k + s.ahead C.n = u := ⟨_, rfl⟩
  have all := (h.all a hk).2
  rw [hu] at all ⊢
  let ρ (i : ℕ) : ℤ := 2 ^ (c + 1 - i) * 2 + acc (s.col u 0 s.count) c i
  have step (i) (hi : i ≤ c) : ρ i = 2 * ρ (i + 1) + s.col u 0 s.count i := by
    simp only [ρ, acc_succ _ hi, show c + 1 - i = c + 1 - (i + 1) + 1 by omega, pow_succ, two_smul]; ring
  have top : ρ (c + 1) = 2 := by simp [ρ, acc]
  have odd (j) := h.col_odd u j h.count.1
  have le (j) := abs_le.1 (Fits.col_le (s := s) u 0 s.count j)
  have sm := a.2.2
  have lt (i) (hi : i ≤ c + 1) : -C.n ≤ ρ i ∧ (i ≠ 0 ∨ k ≠ 0 → -C.n < ρ i) ∧ ρ i < C.n := by
    induction i with
    | zero => have : ρ 0 = 2 * k - C.n := by simpa [ρ, acc, hc] using all
              omega
    | succ i ih => have := ih (by omega); have := step i (by omega); have := le i; omega
  refine ⟨ρ, hc ▸ top, fun i hi => ⟨step i (by omega), ?_, fun h0 => ?_⟩⟩ <;> rw [hc] at hi
  · rw [← sub_ne_zero, ← sub_smul, Ne, C.zsmul_eq_zero_iff hP]
    have := lt (i + 1) hi; have := le i; have := odd i; have := n_odd (C := C)
    rcases (show i = c ∨ i + 1 ≤ c by omega) with rfl | l
    · exact not_dvd_odd (by omega) (by rw [abs_lt]; omega)
    have := step _ l; have := odd (i + 1)
    refine not_dvd_two (by rw [abs_lt]; omega) (fun z => ?_) (by omega) (by omega)
    -- by the start the lowest tooth weighs more than 0 and less than 2^(columns + 1), and the others are even
    let r (v : ℕ) := acc (fun j => s.seg u (s.first 0) (s.first s.count) j v) c (i + 1) - s.seg u (s.first 0) (s.first s.count) i v
    have e : ρ (i + 1) - s.col u 0 s.count i = 2 ^ (c - i) * 2 + s.val r := by
      simp only [ρ, r, acc, Shape.col, Shape.val_apply, smul_sum, sub_mul, sum_sub_distrib, sum_mul, smul_mul_assoc, Nat.add_sub_add_right, add_sub_assoc]
      rw [sum_comm]
    obtain ⟨t, ht⟩ : ∃ t, s.teeth = t + 1 := ⟨s.teeth - 1, by have := h.teeth; omega⟩
    have d : (2 : ℤ) ^ (c + 1) * 2 ∣ ∑ v ∈ range t, r (v + 1) * 2 ^ (s.columns * (v + 1)) := dvd_sum fun v hv => by
      have o (j) : s.seg u (s.first 0) (s.first s.count) j (v + 1) % 2 = 1 := by
        rw [Shape.seg, if_pos (by simpa [Shape.first_zero, Shape.first_count h.count.1, ht] using hv), sg_odd]
      have := acc_odd o l; have := o i
      rw [mul_comm]; exact mul_dvd_mul (by simp only [r]; omega) (pow_dvd_pow 2 (by rw [hc]; nlinarith))
    rw [e, Shape.val_plain h.plain, ht, sum_range_succ', mul_zero, pow_zero, mul_one] at z
    have b := abs_lt.1 (abs_acc_lt (fun j => s.abs_seg_le u (s.first 0) (s.first s.count) j 0) c (i + 1))
    have := abs_le.1 (s.abs_seg_le u (s.first 0) (s.first s.count) i 0)
    rw [Nat.add_sub_add_right] at b
    have : (2 : ℤ) ^ (c - i) * 2 ≤ 2 ^ (c + 1) := by rw [← pow_succ]; exact pow_le_pow_right₀ (by decide) (by omega)
    have : (0 : ℤ) < 2 ^ (c - i) := by positivity
    have := Int.le_of_dvd (b := 2 ^ (c - i) * 2 + r 0) (by simp only [r]; omega) ((dvd_neg.2 d).trans (dvd_of_eq (by omega)))
    simp only [r] at this; omega
  · rw [Ne, C.zsmul_eq_zero_iff hP]
    have := step i (by omega); have := odd i
    exact not_dvd_odd (by omega) (abs_lt.2 (by have := lt i hi.le; omega))

theorem Fits.climbOk (h : Fits C s) (a : Ahead C s) {P : C.Point} (hP : P ≠ 0) {k : ℕ} (hk : k < C.n) (h0 : k ≠ 0) :
    ClimbOk (fun j => s.col (k + s.ahead C.n) 0 s.count j • P) s.columns (2 • P) := by
  obtain ⟨ρ, top, H⟩ := h.steps a hP hk
  have := climbOk_of (T := fun j => s.col (k + s.ahead C.n) 0 s.count j • P) (ρ := fun i => ρ i • P) s.columns fun i hi => ⟨by rw [(H i hi).1]; module, (H i hi).2.1, (H i hi).2.2 h0⟩
  rwa [top, two_zsmul, ← two_nsmul] at this

theorem Begun.start {F} {P : C.Point} {t} (h : Begun F s P t) : Over F (2 • P) (startOf s t) := by
  obtain ⟨q, e⟩ := List.length_eq_one_iff.1 h.2.1
  have := h.2
  rw [e] at this
  rw [startOf, e]; exact holds_one.1 this

theorem climb_congr {G : Type} [AddCommGroup G] {T U : ℕ → G} : ∀ {j : ℕ} {R : G}, (∀ i < j, T i = U i) → ClimbOk U j R → ClimbOk T j R
  | 0, _, _, _ => trivial
  | j + 1, _, e, h => by rw [ClimbOk, e j (by omega)]; exact ⟨h.1, climb_congr (fun i hi => e i (by omega)) h.2⟩

theorem started (h : Fits C s) (a : Ahead C s) (P : C.Point) {k : ℕ} (hk : k < C.n) :
    2 ^ s.columns • 2 • P + ∑ j ∈ range s.columns, 2 ^ j • s.col (k + s.ahead C.n) 0 s.count j • P = (2 * k : C.S) • P := by
  rw [sum_smul_col, ← smul_two_sub, ← (h.all a hk).2]; module

/-- STATUS: for a shape with `Fits` and `Ahead` and k in [1, n − 1], no addition of a sum for one point fails, and the result is [2k]P. -/
theorem rows_secret (h : Fits C s) (a : Ahead C s) {P : C.Point} (hP : P ≠ 0) {F : C.F} (hF : F ≠ 0) {t} (ht : Begun F s P t) {k : ℕ} (hk : k < C.n) (h0 : k ≠ 0) :
    ∃ E r, E ≠ 0 ∧ (ops C).rowsSum s.columns (startOf s t) ((ops C).rows s 1 t t (k + s.ahead C.n) (k + s.ahead C.n)) = (r, E ^ 2, E ^ 3) ∧
      Over (F * E) ((2 * k : C.S) • P) r := by
  have H := rows_holds h ht.1 ht.1 1 (k + s.ahead C.n) (k + s.ahead C.n)
  obtain ⟨E, r, e, g⟩ := rowsSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne a.1 (n := 1 * s.count) (by have := h.count.1; omega) (startOf s t) H.1
  obtain ⟨g1, g2⟩ := g F _ _ hF H ht.start
  have z := g1.2 ⟨fun l => (colsOk_iff l).2 (fun j hj => Apart.thin _ (fun S T x y d u v => by
    rw [one_mul] at u v
    rw [sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 (u hm))).1, sum_congr rfl fun m hm => (s.cell_at hj (mem_range.1 (v hm))).1]
    exact h.toRoom.apart hP _ j S T x y d u v) l) l, climb_congr (fun j hj => (s.column hj).1) (h.climbOk a hP hk h0)⟩
  refine ⟨E, r, z, e, ?_⟩
  simpa only [climb_eq, sum_congr rfl fun j hj => congrArg _ (s.column (mem_range.1 hj)).1, started h a P hk] using g2 z

/-- STATUS: the sum over two combs, of which the first has the start, is right unless its denominator is zero. -/
theorem rows_public (h : Fits C s) (a : Ahead C s) {P Q : C.Point} {t t'} (ht : Begun 1 s P t) (ht' : Scaled 1 s Q t') {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) :
    ∃ E r, (ops C).rowsSum s.columns (startOf s t) ((ops C).rows s 2 t t' (k₁ + s.ahead C.n) (k₂ + 2 ^ s.columns + s.ahead C.n)) = (r, E ^ 2, E ^ 3) ∧
      (E ≠ 0 → Over E ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) r) := by
  have H := rows_holds h ht.1 ht' 2 (k₁ + s.ahead C.n) (k₂ + 2 ^ s.columns + s.ahead C.n)
  obtain ⟨E, r, e, g⟩ := rowsSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne a.1 (n := 2 * s.count) (by have := h.count.1; omega) (startOf s t) H.1
  refine ⟨E, r, e, fun z => ?_⟩
  have := (g 1 _ _ one_ne_zero H ht.start).2 z
  rw [climb_eq, sum_congr rfl fun j hj => congrArg _ (s.column (mem_range.1 hj)).2] at this
  simpa only [one_mul, smul_add, sum_add_distrib, ← add_assoc, started h a P h₁, sum_smul_col Q, (h.all a h₂).1, smul_two_sub] using this

/-- STATUS: the same where Q has one table at scale F with the start, and more columns. -/
theorem rows_both {s' : Shape} (h : Fits C s) (a : Ahead C s) (h' : Fits C s') (a' : Ahead C s') (two : 2 ≤ s.count) (one : s'.count = 1) (lt : s.columns < s'.columns)
    {P Q : C.Point} {F : C.F} (hF : F ≠ 0) {t t'} (ht : Scaled 1 s P t) (ht' : Begun F s' Q t') {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) :
    ∃ E r, (ops C).bothSum s.columns ((ops C).rows s 1 t t (k₁ + 2 ^ s.columns + s.ahead C.n) (k₁ + 2 ^ s.columns + s.ahead C.n)) (startOf s' t') (F ^ 2, F ^ 3)
        ((ops C).rows s' 1 t' t' (k₂ + s'.ahead C.n) (k₂ + s'.ahead C.n)) = (r, E ^ 2, E ^ 3) ∧
      (E ≠ 0 → Over E ((2 * k₁ : C.S) • P + (2 * k₂ : C.S) • Q) r) := by
  have H := rows_holds h ht ht 1 (k₁ + 2 ^ s.columns + s.ahead C.n) (k₁ + 2 ^ s.columns + s.ahead C.n)
  have H' := rows_holds h' ht'.1 ht'.1 1 (k₂ + s'.ahead C.n) (k₂ + s'.ahead C.n)
  have l : _ = s'.columns := H'.1.trans (by simp [one])
  obtain ⟨D, r, e, g⟩ := bothSum_spec (K := C.F) (a := -3) (b := C.b) two_ne three_ne a.1 (n := 1 * s.count) (by omega) H.1 (l ▸ lt) (startOf s' t') F
  refine ⟨F * D, r, e, fun z => ?_⟩
  have := (g _ _ _ hF H (H'.1 ▸ H') ht'.start).2 (right_ne_zero_of_mul z)
  rw [l, climb_eq, sum_congr rfl fun j hj => congrArg _ (s.column (mem_range.1 hj)).1,
    sum_congr rfl fun j hj => congrArg _ (by simpa [one] using (s'.column (mem_range.1 hj)).1), sum_smul_col P, (h.all a h₁).1, smul_two_sub, add_comm] at this
  rwa [← started h' a' Q h₂, one]

theorem Over.point_eq {K : Type} [Field K] [DecidableEq K] {a b F : K} (hF : F ≠ 0) (h2 : (2 : K) ≠ 0) {P Q : Pt a b} {p} (h : Over F P p) (h' : Over F Q p) : P = Q := by
  obtain ⟨x, y, i, rfl⟩ := h
  obtain ⟨x', y', i', e⟩ := h'
  simp only [Prod.mk.injEq, mul_eq_mul_right_iff, pow_eq_zero_iff, hF, mul_eq_mul_left_iff, h2, or_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at e
  exact i.point_eq (e.1 ▸ e.2 ▸ i')

end NistP.SmallBase
