import NistP.Models.P384Adx.Schedule
import NistP.Models.Common.Regs
import NistP.Models.Common.Chars
import NistP.Formulas.Shipped.OffsetFirst
import NistP.Formulas.Shipped.OffsetTop
import NistP.Formulas.Shipped.OffsetTopTwin
import NistP.Formulas.Shipped.OffsetColumn
import NistP.Formulas.Shipped.OffsetColumnTwin
import NistP.Formulas.Shipped.PairMinusSum
import NistP.Spec.P384

/-!
# P-384 with 64-bit multiplications: `[k] G` on field elements

A signed comb of four tables. A column is four entries; the running sum `R` is kept as a pair `(U, V)` over one
frame, `R = -(U + V)`, and goes to `(R + e₀ + e₁) + (R + e₂ + e₃)`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Adx
open NistP.Formulas NistP.Sched

section Model
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- The constants of the model, and the tables: `tab e i` is entry `i` of table `e`, stored as
`(x / 2, y / 2 + H)`. `ones = 2 H` is the number whose 384 bits are all set. With `twin` the last two sums of a
column share their multiplications. -/
structure Comb (R : Type) where
  half : R
  H : R
  ones : R
  tab : Nat → Nat → R × R
  twin : Bool

variable (c : Comb R) (teeth : Nat → Teeth) (k : Nat)

/-- The entry of table `e` in column `j`; the complement of the second coordinate negates the point. -/
def Comb.entry (j : Nat) (neg : Bool) (e : Nat) : List R :=
  let t := c.tab e ((teeth e).place k j)
  [t.1, if (teeth e).flip k j neg then c.ones - t.2 else t.2]

def Comb.row (j : Nat) (neg : Bool) : List R :=
  c.entry teeth k j neg 0 ++ c.entry teeth k j neg 1 ++ c.entry teeth k j neg 2 ++ c.entry teeth k j neg 3

/-- One column on the state `[xU, yU, xV, yV, W]`. -/
def Comb.column (s r : List R) : List R :=
  (if c.twin then offset_column_twin.prog else offset_column.prog).eval (s ++ r ++ [c.H, c.half])

/-- The states from `s` on, the columns going down from `m - 1`. -/
def Comb.state (s : List R) (m : Nat) : Nat → List R
  | 0 => s
  | i + 1 => c.column (Comb.state s m i) (c.row teeth k (m - 1 - i) true)

def Comb.firstSmall : List R :=
  let l := c.entry small k 13 false 3 ++ c.row small k 12 true ++ [c.H]
  if c.twin then offset_top_twin.prog.eval l else offset_top.prog.eval (l ++ [c.half])

def Comb.firstLarge : List R := offset_first.prog.eval (c.row large k 11 false ++ [c.H])

def Comb.last (s : List R) : List R := pair_minus_sum.prog.eval (s ++ [c.half])

/-- `[k] G` as `[X, Y, Z]`, with the small tables. -/
def Comb.coreBase : List R := c.last (c.state small k (c.firstSmall k) 12 12)

/-- `[k] G` as `[X, Y, Z]`, with the large tables. -/
def Comb.coreBaseLarge : List R := c.last (c.state large k (c.firstLarge k) 11 11)

end Model

/-- The constants are what they should be, and the tables hold the multiples of `G` that the schedule names. -/
structure Comb.Ok (c : Comb P384.F) (S : Schedule) : Prop where
  half : 2 * c.half = 1
  ones : c.ones = 2 * c.H
  tab : ∀ e < 4, ∀ i < 2 ^ (S.tables.getD e default).low.length,
    IsAff ((S.tables.getD e default).entry i • P384.G) (2 * (c.tab e i).1) (2 * ((c.tab e i).2 - c.H))

/-- The state is a pair for the accumulator `A`. -/
def Pair (A : P384.Point) (s : List P384.F) : Prop :=
  ∃ (U V : P384.Point) (xU yU xV yV W : P384.F), s = [xU, yU, xV, yV, W] ∧ Rep.jac U xU yU W ∧ Rep.jac V xV yV W ∧
    AddOk U V ∧ A = -U - V

/-- The list is a stored entry for the point `E`. -/
def Entry (c : Comb P384.F) (E : P384.Point) (l : List P384.F) : Prop :=
  ∃ x y, l = [x, y] ∧ Rep.affHalf E x (y - c.H)

variable {c : Comb P384.F} {S : Schedule}

theorem column_pair (hh : 2 * c.half = 1) {A E₀ E₁ E₂ E₃ : P384.Point} {s l₀ l₁ l₂ l₃ : List P384.F}
    (hs : Pair A s) (h₀ : Entry c (-E₀) l₀) (h₁ : Entry c (-E₁) l₁) (h₂ : Entry c (-E₂) l₂) (h₃ : Entry c (-E₃) l₃)
    (a : AddOk E₀ E₁) (b : AddOk E₂ E₃) (ra : AddOk A (E₀ + E₁)) (rb : AddOk A (E₂ + E₃))
    (z : AddOk (A + (E₀ + E₁)) (A + (E₂ + E₃))) :
    Pair ((A + (E₀ + E₁)) + (A + (E₂ + E₃))) (c.column s (l₀ ++ l₁ ++ l₂ ++ l₃)) := by
  obtain ⟨U, V, xU, yU, xV, yV, W, rfl, hU, hV, uv, rfl⟩ := hs
  obtain ⟨x₀, y₀, rfl, h₀⟩ := h₀
  obtain ⟨x₁, y₁, rfl, h₁⟩ := h₁
  obtain ⟨x₂, y₂, rfl, h₂⟩ := h₂
  obtain ⟨x₃, y₃, rfl, h₃⟩ := h₃
  have a' := a.neg_left.neg_right
  have b' := b.neg_left.neg_right
  have z' := z.neg_left.neg_right
  have e1 : U + V ≠ -E₀ + -E₁ := fun e => ra.ne (by linear_combination (norm := module) (-1 : ℤ) • e)
  have e2 : U + V ≠ - -E₀ - -E₁ := fun e => ra.ne_neg (by linear_combination (norm := module) (-1 : ℤ) • e)
  have e3 : U + V ≠ -E₂ + -E₃ := fun e => rb.ne (by linear_combination (norm := module) (-1 : ℤ) • e)
  have e4 : U + V ≠ - -E₂ - -E₃ := fun e => rb.ne_neg (by linear_combination (norm := module) (-1 : ℤ) • e)
  have f1 : U + V + -E₀ + -E₁ = -(-U - V + (E₀ + E₁)) := by abel
  have f2 : U + V + -E₂ + -E₃ = -(-U - V + (E₂ + E₃)) := by abel
  unfold Comb.column
  cases c.twin
  · obtain ⟨p, q, r, s, t, e⟩ := offset_column.shape xU yU xV yV W x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ c.H c.half
    have := offset_column.correct two_ne384 three_ne384 hh h₀ h₁ h₂ h₃ hU hV e uv.ne uv.ne_neg a'.ne a'.ne_neg
      b'.ne b'.ne_neg e1 e2 e3 e4
    rw [f1, f2] at this
    exact ⟨_, _, _, _, _, _, _, e, this.1, this.2, z', by abel⟩
  · obtain ⟨p, q, r, s, t, e⟩ := offset_column_twin.shape xU yU xV yV W x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ c.H c.half
    have := offset_column_twin.correct two_ne384 three_ne384 hh h₀ h₁ h₂ h₃ hU hV e uv.ne uv.ne_neg a'.ne a'.ne_neg
      b'.ne b'.ne_neg e1 e2 e3 e4
    rw [f1, f2] at this
    exact ⟨_, _, _, _, _, _, _, e, this.1, this.2, z', by abel⟩

theorem last_pair (hh : 2 * c.half = 1) {A : P384.Point} {s : List P384.F} (hs : Pair A s) :
    ∃ X Y Z, c.last s = [X, Y, Z] ∧ Rep.jac A X Y Z := by
  obtain ⟨U, V, xU, yU, xV, yV, W, rfl, hU, hV, uv, rfl⟩ := hs
  obtain ⟨X, Y, Z, e⟩ := pair_minus_sum.shape xU yU xV yV W c.half
  exact ⟨X, Y, Z, e, pair_minus_sum.correct two_ne384 three_ne384 hh hU hV e uv.ne uv.ne_neg⟩

/-- The multiples of `G` that the tables of `S` name. -/
noncomputable def points (S : Schedule) (e i : ℕ) : P384.Point := (S.tables.getD e default).entry i • P384.G

/-- Register `i` of the schedule, with the sign of the result. -/
noncomputable def sreg (S : Schedule) (k i : ℕ) : P384.Point := sgn (minus k) • S.reg (points S) (signs k) i

theorem entry_ok (h : c.Ok S) {teeth : ℕ → Teeth} {k j e i : ℕ} (neg : Bool) (he : e < 4)
    (hl : (S.tables.getD e default).low.length = (teeth e).low)
    (hi : S.steps[i]? = some (.look e ((teeth e).top j) ((teeth e).lows j))) :
    Entry c (sgn neg • sreg S k i) (c.entry teeth k j neg e) := by
  have ht := h.tab e he ((teeth e).place k j) (by
    have := index_lt (signs k) (((teeth e).top j).eval (signs k)) ((teeth e).lows j)
    have hlen : ((teeth e).lows j).length = (teeth e).low := by simp [Teeth.lows]
    rwa [hlen, ← hl] at this)
  have hn := ht.neg
  refine ⟨_, _, rfl, ?_⟩
  rw [sreg, Schedule.reg_look hi, Schedule.looked, Teeth.flip]
  have pos : Rep.affHalf (points S e ((teeth e).place k j)) (c.tab e ((teeth e).place k j)).1
      ((c.tab e ((teeth e).place k j)).2 - c.H) := ⟨_, _, ht, rfl, rfl⟩
  have ng : Rep.affHalf (-points S e ((teeth e).place k j)) (c.tab e ((teeth e).place k j)).1
      (c.ones - (c.tab e ((teeth e).place k j)).2 - c.H) := ⟨_, _, hn, rfl, by rw [h.ones]; ring⟩
  unfold Teeth.place at pos ng ⊢
  generalize index (signs k) (((teeth e).top j).eval (signs k)) ((teeth e).lows j) = m at pos ng ⊢
  cases neg <;> cases minus k <;> cases ((teeth e).top j).eval (signs k) <;> simpa [sgn]

/-- The seven steps of a column after register `b`. -/
def IsColumn (S : Schedule) (teeth : ℕ → Teeth) (b j : ℕ) : Prop :=
  (∀ e < 4, S.steps[b + 1 + e]? = some (.look e ((teeth e).top j) ((teeth e).lows j))) ∧
    S.steps[b + 5]? = some (.add (b + 1) (b + 2)) ∧ S.steps[b + 6]? = some (.add (b + 3) (b + 4)) ∧
    S.steps[b + 7]? = some (.col b (b + 5) (b + 6))

instance (S teeth b j) : Decidable (IsColumn S teeth b j) := by unfold IsColumn; infer_instance

theorem sreg_add {k i a b : ℕ} (hs : S.Safe (points S) (signs k)) (h : S.steps[i]? = some (.add a b))
    (ha : a < i) (hb : b < i) : sreg S k i = sreg S k a + sreg S k b ∧ AddOk (sreg S k a) (sreg S k b) := by
  obtain ⟨e, o⟩ := Schedule.reg_add hs h ha hb
  exact ⟨by simp only [sreg, e, zsmul_add], o.sgn_smul _⟩

theorem sreg_col {k i a b d : ℕ} (hs : S.Safe (points S) (signs k)) (h : S.steps[i]? = some (.col a b d))
    (ha : a < i) (hb : b < i) (hd : d < i) :
    sreg S k i = (sreg S k a + sreg S k b) + (sreg S k a + sreg S k d) ∧ AddOk (sreg S k a) (sreg S k b) ∧
      AddOk (sreg S k a) (sreg S k d) ∧ AddOk (sreg S k a + sreg S k b) (sreg S k a + sreg S k d) := by
  obtain ⟨e, o₁, o₂, o₃⟩ := Schedule.reg_col hs h ha hb hd
  refine ⟨by simp only [sreg, e, zsmul_add], o₁.sgn_smul _, o₂.sgn_smul _, ?_⟩
  simpa only [sreg, zsmul_add] using o₃.sgn_smul (minus k)

theorem state_pair (h : c.Ok S) {teeth : ℕ → Teeth} {k b m : ℕ} (hs : S.Safe (points S) (signs k))
    (hl : ∀ e < 4, (S.tables.getD e default).low.length = (teeth e).low)
    (hc : ∀ i < m, IsColumn S teeth (b + 7 * i) (m - 1 - i)) {s : List P384.F} (h0 : Pair (sreg S k b) s) :
    ∀ i ≤ m, Pair (sreg S k (b + 7 * i)) (c.state teeth k s m i)
  | 0, _ => h0
  | i + 1, hi => by
    obtain ⟨lk, a₁, a₂, a₃⟩ := hc i hi
    have en := fun e he => entry_ok (k := k) h true he (hl e he) (lk e he)
    simp only [sgn, ite_true, neg_smul, one_smul] at en
    obtain ⟨e₁, o₁⟩ := sreg_add hs a₁ (by omega) (by omega)
    obtain ⟨e₂, o₂⟩ := sreg_add hs a₂ (by omega) (by omega)
    obtain ⟨e₃, o₃, o₄, o₅⟩ := sreg_col hs a₃ (by omega) (by omega) (by omega)
    rw [e₁, e₂] at e₃ o₅; rw [e₁] at o₃; rw [e₂] at o₄
    rw [show b + 7 * (i + 1) = b + 7 * i + 7 by omega, e₃]
    exact column_pair h.half (state_pair h hs hl hc h0 i (by omega)) (en 0 (by omega)) (en 1 (by omega))
      (en 2 (by omega)) (en 3 (by omega)) o₁ o₂ o₃ o₄ o₅

theorem certified_spec (hc : Certified S params384.n (.odd 384) 1 1 []) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    sreg S k S.out = k • P384.G ∧ S.Safe (points S) (signs k) := by
  have := hc.fixedBase P384 P384.G (points S) (one_smul _ _) (fun _ _ _ _ => rfl) k h0 hk
  exact ⟨this.1, this.2 List.not_mem_nil⟩

/-- STATUS: P-384 on 64-bit words, small tables: if its constants are right and its tables hold the multiples of `G`
that the schedule names, the field-level model of fixed-base multiplication gives Jacobian coordinates of `[k] G`
with `Z ≠ 0` for every `1 ≤ k < n`, in both forms of a column. -/
theorem coreBase_correct (h : c.Ok scheduleSmall) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, c.coreBase k = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z := by
  obtain ⟨out, hs⟩ := certified_spec scheduleSmall_certified h0 hk
  have hl : ∀ e < 4, (scheduleSmall.tables.getD e default).low.length = (small e).low := by decide +kernel
  have hc : ∀ i < 13, IsColumn scheduleSmall small (7 * i) (12 - i) := by decide +kernel
  rw [← out]
  refine last_pair h.half (state_pair (b := 7) h hs hl (fun i hi => ?_) ?_ 12 le_rfl)
  · have := hc (i + 1) (by omega)
    rwa [show 7 * (i + 1) = 7 + 7 * i by omega, show 12 - (i + 1) = 12 - 1 - i by omega] at this
  obtain ⟨lk, a₁, a₂, a₃⟩ := hc 0 (by omega)
  have en := fun e he => entry_ok (k := k) h true he (hl e he) (lk e he)
  have top := entry_ok (k := k) (j := 13) (i := 0) h false (by omega : 3 < 4) (hl 3 (by omega)) (by decide +kernel)
  simp only [sgn, ite_true, neg_smul, one_smul, Bool.false_eq_true, ite_false] at en top
  obtain ⟨e₁, o₁⟩ := sreg_add hs a₁ (by omega) (by omega)
  obtain ⟨e₂, o₂⟩ := sreg_add hs a₂ (by omega) (by omega)
  obtain ⟨e₃, o₃, o₄, o₅⟩ := sreg_col hs a₃ (by omega) (by omega) (by omega)
  rw [e₁, e₂] at e₃ o₅; rw [e₁] at o₃; rw [e₂] at o₄
  obtain ⟨x, y, l, g⟩ := top
  obtain ⟨x₀, y₀, l₀, g₀⟩ := en 0 (by omega)
  obtain ⟨x₁, y₁, l₁, g₁⟩ := en 1 (by omega)
  obtain ⟨x₂, y₂, l₂, g₂⟩ := en 2 (by omega)
  obtain ⟨x₃, y₃, l₃, g₃⟩ := en 3 (by omega)
  rw [Comb.firstSmall, Comb.row, l, l₀, l₁, l₂, l₃]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at *
  rw [e₃]
  generalize sreg scheduleSmall k = r at *
  have a' := o₁.neg_left.neg_right
  have b' := o₂.neg_left.neg_right
  have z' := o₅.neg_left.neg_right
  have e1 : r 0 ≠ -r 1 + -r 2 := fun e => o₃.ne_neg (by linear_combination (norm := module) (1 : ℤ) • e)
  have e2 : r 0 ≠ - -r 1 - -r 2 := fun e => o₃.ne (by linear_combination (norm := module) (1 : ℤ) • e)
  have e3 : r 0 ≠ -r 3 + -r 4 := fun e => o₄.ne_neg (by linear_combination (norm := module) (1 : ℤ) • e)
  have e4 : r 0 ≠ - -r 3 - -r 4 := fun e => o₄.ne (by linear_combination (norm := module) (1 : ℤ) • e)
  have f1 : -r 0 + -r 1 + -r 2 = -(r 0 + (r 1 + r 2)) := by abel
  have f2 : -r 0 + -r 3 + -r 4 = -(r 0 + (r 3 + r 4)) := by abel
  cases c.twin
  · obtain ⟨p, q, u, s, t, e⟩ := offset_top.shape x y x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ c.H c.half
    have := offset_top.correct two_ne384 three_ne384 h.half g g₀ g₁ g₂ g₃ e a'.ne a'.ne_neg
      b'.ne b'.ne_neg e1 e2 e3 e4
    rw [f1, f2] at this
    exact ⟨_, _, _, _, _, _, _, e, this.1, this.2, z', by abel⟩
  · obtain ⟨p, q, u, s, t, e⟩ := offset_top_twin.shape x y x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ c.H
    have := offset_top_twin.correct two_ne384 three_ne384 g g₀ g₁ g₂ g₃ e a'.ne a'.ne_neg
      b'.ne b'.ne_neg e1 e2 e3 e4
    rw [f1, f2] at this
    exact ⟨_, _, _, _, _, _, _, e, this.1, this.2, z', by abel⟩

/-- STATUS: The same with the large tables, if they hold the multiples of `G` that their schedule names. -/
theorem coreBaseLarge_correct (h : c.Ok scheduleLarge) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, c.coreBaseLarge k = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z := by
  obtain ⟨out, hs⟩ := certified_spec scheduleLarge_certified h0 hk
  have hl : ∀ e < 4, (scheduleLarge.tables.getD e default).low.length = (large e).low := by decide +kernel
  have hc : ∀ i < 11, IsColumn scheduleLarge large (6 + 7 * i) (11 - 1 - i) := by decide +kernel
  rw [← out]
  refine last_pair h.half (state_pair (b := 6) h hs hl hc ?_ 11 le_rfl)
  have lk : ∀ e < 4, scheduleLarge.steps[e]? = some (.look e ((large e).top 11) ((large e).lows 11)) := by
    decide +kernel
  have en := fun e he => entry_ok (k := k) h false he (hl e he) (lk e he)
  simp only [sgn, one_smul, Bool.false_eq_true, ite_false] at en
  obtain ⟨e₁, o₁⟩ := sreg_add (i := 4) (a := 0) (b := 1) hs (by decide +kernel) (by omega) (by omega)
  obtain ⟨e₂, o₂⟩ := sreg_add (i := 5) (a := 2) (b := 3) hs (by decide +kernel) (by omega) (by omega)
  obtain ⟨e₃, o₃⟩ := sreg_add (i := 6) (a := 4) (b := 5) hs (by decide +kernel) (by omega) (by omega)
  rw [e₁, e₂] at e₃ o₃
  obtain ⟨x₀, y₀, l₀, g₀⟩ := en 0 (by omega)
  obtain ⟨x₁, y₁, l₁, g₁⟩ := en 1 (by omega)
  obtain ⟨x₂, y₂, l₂, g₂⟩ := en 2 (by omega)
  obtain ⟨x₃, y₃, l₃, g₃⟩ := en 3 (by omega)
  rw [Comb.firstLarge, Comb.row, l₀, l₁, l₂, l₃, e₃]
  obtain ⟨p, q, u, s, t, e⟩ := offset_first.shape x₀ y₀ x₁ y₁ x₂ y₂ x₃ y₃ c.H
  have := offset_first.correct two_ne384 three_ne384 g₀ g₁ g₂ g₃ e o₁.ne o₁.ne_neg o₂.ne o₂.ne_neg
  refine ⟨_, _, _, _, _, _, _, e, this.1, this.2, ?_, by abel⟩
  simpa only [neg_add', ← neg_add'] using o₃.neg_left.neg_right

end NistP.Models.P384Adx
