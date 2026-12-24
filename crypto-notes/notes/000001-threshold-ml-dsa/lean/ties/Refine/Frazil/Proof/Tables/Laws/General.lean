import Refine.Frazil.Statement.Tables
import MoulinTables.Proof.Engine.Circuits.Rows
import MoulinTables.Proof.Engine.Circuits.Kit
/-! # From masses to laws -/
noncomputable section
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Rust frazil Finset
open Common hiding weight
open frazil.tables (Table)
open _root_.MoulinCores (byMass)
open _root_.MoulinCores.Circuits (Bit Pick bitAt)
open _root_.MoulinTables (Row)
open _root_.MoulinTables.Run.Rows (Fill weight mean_rows)

/-! ## Bits as lists -/
theorem number_ofFn : ∀ {n : ℕ} (b : Fin n → Bit), number (List.ofFn b) = MoulinCores.Circuits.number b
  | 0, _ => rfl
  | n + 1, b => by
    have := number_ofFn fun i : Fin n => b i.succ
    unfold number MoulinCores.Circuits.number at *
    rw [List.ofFn_succ, List.map_cons, Nat.ofDigits_cons, this, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring
theorem first_ofFn : ∀ {t : ℕ} (d : Fin t → Bit), first (List.ofFn d) = MoulinTables.Run.Rows.first t d
  | 0, _ => rfl
  | t + 1, d => by
    have := first_ofFn (Fin.tail d)
    unfold first at *
    rw [List.ofFn_succ, List.findIdx_cons, MoulinTables.Run.Rows.first, ← this]
    by_cases h : d 0 = 1 <;> simp [h] <;> rfl

/-! ## Laws -/
/-- The law of the values with these masses. -/
def law {n : ℕ} (μ : Fin (n + 1) → ℕ) : PMF ℕ := (byMass μ).map Fin.val
theorem law_of_fill {n a t : ℕ} {R : ℕ → ℕ → ℕ} {ms : List ℕ} {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, μ j = ms.getD j 0)
    (total : ∑ j, μ j = 2 ^ (a + t)) (h : Fill R n a t ms) :
    (unif (Pick a t)).map (fun ω => R (first (List.ofFn ω.2)) (number (List.ofFn ω.1))) = law μ :=
  ext_mean fun g => by
    simp only [law, mean_map, first_ofFn, number_ofFn]
    exact mean_rows hμ total h g
theorem place_law {n w : ℕ} (hw : n + 1 = 2 ^ w) (μ : Fin (n + 1) → ℕ) : placeLaw w (law μ) = Row.signed μ :=
  ext_mean fun g => by
    rw [MoulinTables.Run.Place.mean_signed]
    simp only [placeLaw, law, mean_bind', mean_pure', mean_map]
    refine mean_congr _ fun m _ => mean_congr _ fun s _ => congrArg g ?_
    have e : (List.range w).map (fun i => bitAt m.val i + s) = List.ofFn fun i : Fin w => bitAt m.val i + s :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [e, number_ofFn, MoulinTables.Run.Place.number_flip (fun i : Fin w => bitAt m.val i),
      MoulinCores.Circuits.number_bitAt (hw ▸ m.2)]

/-! ## Rows -/
theorem sum_blocks (f : ℕ → ℕ) (s : ℕ) : ∀ c, ∑ i ∈ range (s * c), f i = ∑ g ∈ range c, ∑ y ∈ range s, f (s * g + y)
  | 0 => by simp
  | c + 1 => by rw [Nat.mul_succ, sum_range_add, sum_blocks f s c, sum_range_succ]
theorem sum_zipIdx {α : Type} [Inhabited α] (l : List α) (f : α × ℕ → ℕ) : (l.zipIdx.map f).sum = ∑ i ∈ range l.length, f (l[i]!, i) := by
  rw [show l.zipIdx.map f = (List.range l.length).map fun i => f (l[i]!, i) from List.ext_getElem (by simp) fun i h _ => by
    have : i < l.length := by simpa using h
    simp [this], ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
/-- The test on rows. -/
def RowsOk (l : List ℕ) (n a t : ℕ) (ms : List ℕ) : Prop := l.length = 2 ^ a * (t + 1) ∧ (∀ x ∈ l, x < n + 1) ∧
  ∀ m < n + 1, (l.zipIdx.map fun x => if x.1 = m then weight t (x.2 / 2 ^ a) else 0).sum = ms.getD m 0
instance (l n a t ms) : Decidable (RowsOk l n a t ms) := by unfold RowsOk; infer_instance
theorem RowsOk.fill {l n a t ms} (h : RowsOk l n a t ms) : Fill (fun g y => l[2 ^ a * g + y]!) n a t ms := by
  refine ⟨fun g hg y hy => ?_, fun m hm => ?_⟩
  · have : 2 ^ a * g + y < l.length := by rw [h.1]; nlinarith
    show l[2 ^ a * g + y]! < n + 1
    rw [getElem!_pos l _ this]; exact h.2.1 _ (List.getElem_mem _)
  · rw [← h.2.2 m hm, sum_zipIdx, h.1, sum_blocks]
    refine sum_congr rfl fun g _ => sum_congr rfl fun y hy => ?_
    rw [show (2 ^ a * g + y) / 2 ^ a = g by rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (mem_range.1 hy), add_zero]]
theorem row_law {table : List U8} {n a t ms} {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, μ j = ms.getD j 0) (total : ∑ j, μ j = 2 ^ (a + t))
    (h : RowsOk (nats table) n a t ms) : rowLaw table a t = law μ := by
  rw [← law_of_fill hμ total h.fill, rowLaw]
  simp only [atRow, List.length_ofFn]

/-! ## Alias tables -/
/-- The strings whose first 1 meets a set digit of τ weigh τ, and all strings weigh 2^t. -/
theorem sum_digits (τ : ℕ) : ∀ t, ∑ g ∈ range t, (if τ.testBit (t - 1 - g) then 2 ^ (t - 1 - g) else 0) = τ % 2 ^ t := by
  intro t
  rw [sum_range_reflect (fun i => if τ.testBit i then 2 ^ i else 0)]
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (τ / 2 ^ t) with e | e <;> simp [e]
theorem sum_weights (t : ℕ) : ∑ g ∈ range t, 2 ^ (t - 1 - g) + 1 = 2 ^ t := by
  rw [sum_range_reflect (fun i => 2 ^ i)]
  induction t with
  | zero => rfl
  | succ t ih => rw [sum_range_succ, pow_succ]; omega
theorem sum_cell {t τ : ℕ} (h : τ < 2 ^ t) (y o m : ℕ) :
    ∑ g ∈ range (t + 1), (if (if g < t ∧ τ.testBit (t - 1 - g) then y else o) = m then weight t g else 0) =
      (if y = m then τ else 0) + if o = m then 2 ^ t - τ else 0 := by
  have d := (sum_digits τ t).trans (Nat.mod_eq_of_lt h)
  have w := sum_weights t
  have c : ∑ g ∈ range t, ((if τ.testBit (t - 1 - g) then 0 else 2 ^ (t - 1 - g)) + if τ.testBit (t - 1 - g) then 2 ^ (t - 1 - g) else 0) =
      ∑ g ∈ range t, 2 ^ (t - 1 - g) := sum_congr rfl fun g _ => by split_ifs <;> simp
  have e : ∑ g ∈ range t, (if (if g < t ∧ τ.testBit (t - 1 - g) then y else o) = m then weight t g else 0) =
      ∑ g ∈ range t, ((if y = m then 1 else 0) * (if τ.testBit (t - 1 - g) then 2 ^ (t - 1 - g) else 0) +
        (if o = m then 1 else 0) * if τ.testBit (t - 1 - g) then 0 else 2 ^ (t - 1 - g)) := sum_congr rfl fun g hg => by
    have hg := mem_range.1 hg
    by_cases z : τ.testBit (t - 1 - g) <;> simp [weight, hg, z]
  rw [sum_add_distrib, d] at c
  rw [sum_range_succ, e, sum_add_distrib, ← mul_sum, ← mul_sum, d]
  simp only [weight, lt_irrefl, false_and, if_false]
  split_ifs <;> omega
/-- The test on cells: thresholds and aliases in range, no value past n, and the masses. -/
def CellsOk (l : List (ℕ × ℕ)) (n a t : ℕ) (ms : List ℕ) : Prop := l.length = 2 ^ a ∧ n + 1 ≤ 2 ^ a ∧
  (∀ x ∈ l.zipIdx, x.1.1 < 2 ^ t ∧ x.1.2 < n + 1 ∧ (x.2 < n + 1 ∨ x.1.1 = 0)) ∧
  ∀ m < n + 1, (l.zipIdx.map fun x => (if x.2 = m then x.1.1 else 0) + if x.1.2 = m then 2 ^ t - x.1.1 else 0).sum = ms.getD m 0
instance (l n a t ms) : Decidable (CellsOk l n a t ms) := by unfold CellsOk; infer_instance
/-- The cells as numbers. -/
def pairs (l : List (U64 × U8)) : List (ℕ × ℕ) := l.map fun x => (x.1.val, x.2.val)
theorem pairs_at (T : Table) {j : ℕ} (h : j < T.cells.val.length) : (pairs T.cells.val)[j]! = (threshold T j, other T j) := by
  simp [pairs, threshold, other, h]
theorem CellsOk.at {T : Table} {n a t ms} (h : CellsOk (pairs T.cells.val) n a t ms) {y : ℕ} (hy : y < 2 ^ a) :
    threshold T y < 2 ^ t ∧ other T y < n + 1 ∧ (y < n + 1 ∨ threshold T y = 0) := by
  have l : T.cells.val.length = 2 ^ a := by simpa [pairs] using h.1
  have := h.2.2.1 ((pairs T.cells.val)[y]!, y) (List.mk_mem_zipIdx_iff_getElem?.2 (by
    have : y < (pairs T.cells.val).length := h.1 ▸ hy
    simp [this]))
  rwa [pairs_at T (l ▸ hy)] at this
theorem CellsOk.fit {T : Table} {n a t ms} (h : CellsOk (pairs T.cells.val) n a t ms) (ha : 1 ≤ a ∧ a ≤ 7) (hb : T.bits.val ≤ 64) : Fit T a :=
  ⟨⟨by simpa [pairs] using h.1, ha⟩, hb, fun _ hj => (h.at hj).2.1.trans_le h.2.1⟩
theorem cell_law {T : Table} {n a ms} {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, μ j = ms.getD j 0) (total : ∑ j, μ j = 2 ^ (a + T.bits.val))
    (h : CellsOk (pairs T.cells.val) n a T.bits.val ms) : cellLaw T a = law μ := by
  have l : T.cells.val.length = 2 ^ a := by simpa [pairs] using h.1
  refine law_of_fill (R := fun g y => if g < T.bits.val ∧ (threshold T y).testBit (T.bits.val - 1 - g) then y else other T y)
    hμ total ⟨fun g _ y hy => ?_, fun m hm => ?_⟩
  · obtain ⟨-, h2, h3 | h3⟩ := h.at hy
    · dsimp only; split_ifs <;> assumption
    · simpa [h3] using h2
  · rw [← h.2.2.2 m hm, sum_zipIdx, h.1, sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [pairs_at T (l ▸ mem_range.1 hy)]
    exact sum_cell (h.at (mem_range.1 hy)).1 y _ m

/-! ## The coin -/
open _root_.MoulinTables _root_.MoulinTables.Coin
open _root_.MoulinCores.CoinCheck (lo hi encl)
/-- The masses of a digit are those of the list that the model has tested. -/
theorem digit_masses {r : Row} {s d l x xs e e'} (c : Chain (circleQ r) s (d :: l) (x :: xs) e e') :
    r.digitMasses s d.1 d.2 = fun j => x.1.getD j.val 0 := by
  obtain ⟨listed, step, -⟩ := c
  have hr : ratio r ^ 2 ^ s = Real.exp (-((2 ^ s * circleQ r / 2 ^ 22 : ℚ) : ℝ)) := by rw [ratio_pow]; push_cast; rw [circle_cast]
  obtain ⟨hl, hh⟩ := encl step.1 step.2.1
  rw [← hr] at hl hh
  have l0 : (0 : ℝ) < lo (2 ^ s * circleQ r / 2 ^ 22) := by exact_mod_cast step.2.2.1
  have e (j : Fin (2 ^ d.1 - 1 + 1)) : Real.exp (-(2 ^ s * j.val * r.circle / 2 ^ 22)) = (ratio r ^ 2 ^ s) ^ j.val := by
    rw [← pow_mul, ratio_pow]; push_cast; rfl
  simp only [Row.digitMasses, e]
  refine listed.eq fun j => ?_
  rw [Fin.sum_univ_eq_sum_range fun i => (ratio r ^ 2 ^ s) ^ i]
  push_cast
  generalize ratio r ^ 2 ^ s = R at hl hh
  generalize ((lo (2 ^ s * circleQ r / 2 ^ 22) : ℚ) : ℝ) = a at hl l0
  generalize ((hi (2 ^ s * circleQ r / 2 ^ 22) : ℚ) : ℝ) = b at hh
  have R0 := l0.trans_le hl
  have pos (y : ℝ) (hy : 0 < y) : 0 < ∑ i ∈ range (2 ^ d.1 - 1 + 1), y ^ i := sum_pos (fun _ _ => pow_pos hy _) (by simp)
  have := pos R R0; have := pos a l0; have := (R0.trans_le hh).le
  constructor <;> gcongr
/-- A table as its bits and cells. -/
def read (T : Table) : ℕ × List (U64 × U8) := (T.bits.val, T.cells.val)
/-- The test on one digit. -/
def DigitOk (T : ℕ × List (U64 × U8)) (y : (ℕ × ℕ) × List ℕ × ℕ × ℕ) : Prop := T.1 = y.1.2 ∧ T.1 ≤ 64 ∧ (1 ≤ y.1.1 ∧ y.1.1 ≤ 7) ∧
  (T.2[0]!).2.val = 0 ∧ CellsOk (pairs T.2) (2 ^ y.1.1 - 1) y.1.1 T.1 y.2.1
instance (T y) : Decidable (DigitOk T y) := by unfold DigitOk; infer_instance
theorem low_law (r : Row) : ∀ (ds : List (ℕ × ℕ)) (Ts : List Table) s xs e e', Chain (circleQ r) s ds xs e e' →
    List.Forall₂ DigitOk (Ts.map read) (ds.zip xs) → lowLaw s (Ts.zip (ds.map (·.1))) = r.above s ds ∧
      List.Forall₂ (fun T d => Fit T d.1 ∧ T.bits.val = d.2 ∧ other T 0 = 0) Ts ds
  | [], [], _, _, _, _, _, _ => ⟨rfl, .nil⟩
  | [], _ :: _, _, _, _, _, _, h => by simp at h
  | _ :: _, _, _, [], _, _, c, _ => c.elim
  | _ :: _, [], _, _ :: _, _, _, _, h => by simp at h
  | d :: ds, T :: Ts, s, x :: xs, e, e', c, h => by
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h⟩ := List.forall₂_cons.1 h
    obtain ⟨ih, fits⟩ := low_law r ds Ts _ xs _ _ c.2.2 h
    refine ⟨?_, .cons ⟨h5.fit h3 h2, h1, h4⟩ fits⟩
    have := cell_law (T := T) (congrFun (digit_masses c)) ((Run.Kit.digit_total c).trans (by rw [← h1]; rfl)) h5
    rw [List.map_cons, List.zip_cons_cons, lowLaw, Row.above, this, ih]
    exact PMF.bind_map ..
theorem CellsOk.below {T : Table} {n a ms} (h : CellsOk (pairs T.cells.val) n a T.bits.val ms) :
    ∀ j < T.cells.val.length, threshold T j < 2 ^ T.bits.val := fun j hj =>
  (h.at (by have : T.cells.val.length = 2 ^ a := by simpa [pairs] using h.1
            omega)).1
theorem exists_of_forall₂ {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ x ∈ l, ∃ y, R x y
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons r h, x, m => by
    rcases List.mem_cons.1 m with rfl | m
    exacts [⟨_, r⟩, exists_of_forall₂ h x m]
/-- All tests on the tables of a row. -/
def AllOk (r : Row) (r₁ r₂ : List U8) (c₁ c₂ : ℕ × List (U64 × U8)) (ds : List (ℕ × List (U64 × U8))) (top : ℕ × List (U64 × U8)) : Prop :=
  RowsOk (nats r₁) 15 3 r.t₁ (Moment.wideList r) ∧ RowsOk (nats r₂) 31 4 59 (Moment.narrowList r) ∧
  (c₁.1 = r.t₁ - 1 ∧ CellsOk (pairs c₁.2) 15 4 c₁.1 (Moment.wideList r)) ∧ (c₂.1 = 58 ∧ CellsOk (pairs c₂.2) 31 5 c₂.1 (Moment.narrowList r)) ∧
  List.Forall₂ DigitOk ds (r.digits.zip (lowData r)) ∧ top.1 = 44 ∧ CellsOk (pairs top.2) r.top (Nat.log 2 r.cells) top.1 (highData r)
theorem laws_of {k : tables.Constants} {r : Row} {r₁ r₂ c₁ c₂ ds top} (h : AllOk r r₁ r₂ c₁ c₂ ds top)
    (e : k.rows.val.map (·.val) = [r₁, r₂] ∧ k.cells.val.map read = [c₁, c₂] ∧ k.digits.val.map read = ds ∧ read k.top = top) :
    Shaped k r ∧ placeLaw 4 (rowLaw (k.rows.val[0]!).val 3 r.t₁) = Row.signed r.wideMasses ∧
    placeLaw 5 (rowLaw (k.rows.val[1]!).val 4 59) = Row.signed r.narrowMasses ∧
    (∀ a b, k.cells.val = [a, b] → placeLaw 4 (cellLaw a 4) = Row.signed r.wideMasses ∧ placeLaw 5 (cellLaw b 5) = Row.signed r.narrowMasses) ∧
    (do let b ← unif Bit; let low ← lowLaw 1 (k.digits.val.zip (r.digits.map (·.1))); let high ← cellLaw k.top (Nat.log 2 r.cells)
        pure (b.val + low, high)) = r.coin := by
  obtain ⟨h1, h2, ⟨b1, h3⟩, ⟨b2, h4⟩, h5, b3, h6⟩ := h
  obtain ⟨e1, e2, rfl, rfl⟩ := e
  obtain ⟨t1, t2, t3⟩ := totals r
  obtain ⟨x, y, ex, rfl, rfl⟩ : ∃ x y, k.rows.val = [x, y] ∧ x.val = r₁ ∧ y.val = r₂ := by
    obtain ⟨x, l, ex, rfl, e3⟩ := List.map_eq_cons_iff.1 e1
    obtain ⟨y, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e3
    exact ⟨x, y, ex, rfl, rfl⟩
  obtain ⟨a, b, ea, rfl, rfl⟩ : ∃ a b, k.cells.val = [a, b] ∧ read a = c₁ ∧ read b = c₂ := by
    obtain ⟨x, l, ex, rfl, e3⟩ := List.map_eq_cons_iff.1 e2
    obtain ⟨y, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e3
    exact ⟨x, y, ex, rfl, rfl⟩
  have s : 47 ≤ r.t₁ ∧ r.t₁ ≤ 48 ∧ (1 ≤ Nat.log 2 r.cells ∧ Nat.log 2 r.cells ≤ 7) ∧ 2 ^ 44 * r.cells = 2 ^ (Nat.log 2 r.cells + 44) := by
    cases r <;> decide +kernel
  obtain ⟨low, fits⟩ := low_law r _ _ _ _ _ _ (rowOk r).2.1 h5
  dsimp only [read] at b1 b2 b3 h3 h4 h6
  have l1 : x.val.length = 2 ^ 3 * (r.t₁ + 1) := by simpa using h1.1
  have l2 : y.val.length = 2 ^ 4 * (59 + 1) := by simpa using h2.1
  rw [ex]
  refine ⟨⟨?_, ⟨a, b, ea, h3.fit (by omega) (by omega), b1, h4.fit (by omega) (by omega), b2⟩, fits, ⟨h6.fit s.2.2.1 (by omega), b3⟩, ?_⟩,
    ?_, ?_, fun a' b' e => ?_, ?_⟩
  · rw [ex]; exact ⟨⟨by omega, by omega, by omega, by omega, l1⟩, by omega, by omega, by omega, by omega, l2⟩
  · intro T hT j hj
    simp only [List.mem_append, List.mem_singleton] at hT
    rcases hT with (hT | hT) | rfl
    · rw [ea] at hT
      rcases List.mem_pair.1 hT with rfl | rfl
      exacts [h3.below j hj, h4.below j hj]
    · obtain ⟨y, hy⟩ := exists_of_forall₂ h5 (read T) (List.mem_map_of_mem hT)
      exact CellsOk.below (T := T) hy.2.2.2.2 j hj
    · exact h6.below j hj
  · exact row_law (Moment.wide_eq r) (t1.trans (by rw [add_comm])) h1 ▸ place_law rfl _
  · exact row_law (Moment.narrow_eq r) t2 h2 ▸ place_law rfl _
  · obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using ea.symm.trans e
    have u : r.t₁ + 3 = 4 + a.bits.val := by omega
    rw [cell_law (Moment.wide_eq r) (u ▸ t1) h3, cell_law (Moment.narrow_eq r) (by rw [b2]; exact t2) h4]
    exact ⟨place_law rfl _, place_law rfl _⟩
  · rw [low, cell_law (congrFun (highMasses_eq r)) (t3.trans (by rw [b3]; exact s.2.2.2)) h6, Row.coin]
    exact bind_congr fun b => bind_congr fun x => PMF.bind_map ..

end Refine.Frazil.Tables.Proof
