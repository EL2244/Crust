import NistP.Models.P384Avx512f.Lanes

/-!
# Scalars as sums of signed powers of two, read in columns

The bits of a number `x` are signs. A look-up takes some of them, a column is a list of look-ups, and Horner's rule
over the columns puts each sign at its place.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime
open NistP.Sched

/-- A tooth: the place of its sign and the exponent of its weight. -/
abbrev Tooth := ℕ × ℕ

def sg (x p : ℕ) : ℤ := if x.testBit p then 1 else -1

/-- The sum of the teeth with their signs. -/
def val (x : ℕ) (l : List Tooth) : ℤ := (l.map fun t => sg x t.1 * 2 ^ t.2).sum

/-- The table of the combinations of `low` and `top`, with the top tooth positive. -/
def tableOf (low : List Tooth) (top : Tooth) : Table := ⟨2 ^ top.2, low.map fun t => 2 ^ t.2⟩

def sels (low : List Tooth) : List Sel := low.map fun t => .bit t.1

theorem val_append (x : ℕ) (l l' : List Tooth) : val x (l ++ l') = val x l + val x l' := by simp [val]

theorem val_perm (x : ℕ) {l l' : List Tooth} (h : l.Perm l') : val x l = val x l' := (h.map _).sum_eq

private theorem signedSum_index (x : ℕ) (s : Bool) (l : List Tooth) :
    signedSum (l.map fun t => 2 ^ t.2) (index x s (sels l)) = (if s then 1 else -1) * val x l := by
  induction l with
  | nil => simp [signedSum, val]
  | cons t l ih =>
    have e : ∀ (b : Prop) [Decidable b] (m : ℕ), ((if b then 1 else 0) + 2 * m) / 2 = m ∧
        (((if b then 1 else 0) + 2 * m) % 2 = 1 ↔ b) := fun b _ m => by split <;> simp [*] <;> omega
    have v : val x (t :: l) = sg x t.1 * 2 ^ t.2 + val x l := by simp [val]
    rw [sels, List.map_cons, List.map_cons, index, signedSum, (e _ _).1, ← sels, ih, v, sg]
    simp only [(e _ _).2]
    cases s <;> cases h : x.testBit t.1 <;> simp [Sel.eval, h] <;> ring

theorem looked_val {A : Type} [AddCommGroup A] {T : ℕ → ℕ → A} {H : A} {t x : ℕ} {low : List Tooth} {top : Tooth}
    (hT : ∀ i < 2 ^ low.length, T t i = (tableOf low top).entry i • H) :
    Schedule.looked T x t (.bit top.1) (sels low) = val x (low ++ [top]) • H := by
  have hi := index_lt x ((Sel.bit top.1).eval x) (sels low)
  rw [show (sels low).length = low.length by simp [sels]] at hi
  rw [Schedule.looked, hT _ hi, Table.entry, tableOf, signedSum_index, val_append]
  have v : val x [top] = sg x top.1 * 2 ^ top.2 := by simp [val]
  rw [v, sg]
  cases h : x.testBit top.1 <;> simp only [Sel.eval, h, Bool.false_eq_true, ite_true, ite_false, ← neg_zsmul] <;>
    congr 1 <;> ring

theorem pick_val {F : Type} [Field F] [DecidableEq F] {a b f : F} {H : Pt a b} {tab : ℕ → F × F} (x : ℕ)
    {low : List Tooth} {top : Tooth}
    (h : ∀ i < 2 ^ low.length, Rep.jac ((tableOf low top).entry i • H) (tab i).1 (tab i).2 f) :
    Rep.jac (val x (low ++ [top]) • H) (P384Avx512f.pick tab x (.bit top.1) (sels low)).1
      (P384Avx512f.pick tab x (.bit top.1) (sels low)).2 f := by
  rw [← looked_val (T := fun _ i => (tableOf low top).entry i • H) (t := 0) fun _ _ => rfl]
  exact P384Avx512f.pick_jac fun i hi => h i (by simpa [sels] using hi)

/-- All places below `L`. -/
def places (L : ℕ) : List Tooth := (List.range L).map fun i => (i, i)

theorem val_places {x L : ℕ} (h : x < 2 ^ L) : val x (places L) = 2 * x + 1 - 2 ^ L := by
  have : ∀ L, val x (places L) = 2 * (x % 2 ^ L : ℕ) + 1 - 2 ^ L := fun L => by
    induction L with
    | zero => simp [places, val, Nat.mod_one]
    | succ L ih =>
      rw [places, List.range_succ, List.map_append, val_append, ← places, ih, Nat.mod_pow_succ]
      simp only [val, sg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ L) with e | e <;> simp [e] <;> ring
  rw [this, Nat.mod_eq_of_lt h]

/-- The teeth of the columns `m - 1` down to `m - 1 - i`, after Horner's rule with `w` doublings a column. -/
def gathered (w m : ℕ) (col : ℕ → List Tooth) : ℕ → List Tooth
  | 0 => col (m - 1)
  | i + 1 => (gathered w m col i).map (fun t => (t.1, t.2 + w)) ++ col (m - 2 - i)

theorem val_gathered (x w m : ℕ) (col : ℕ → List Tooth) (i : ℕ) :
    val x (gathered w m col (i + 1)) = 2 ^ w * val x (gathered w m col i) + val x (col (m - 2 - i)) := by
  rw [gathered, val_append]
  congr 1
  generalize gathered w m col i = l
  induction l with
  | nil => simp [val]
  | cons t l ih => simp only [val, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

/-- The odd one of `k` and `n - k` from the signs of its 384 digits, for `k ≤ n`. -/
theorem odd_signs {A : Type} [AddCommGroup A] {P : A} (hP : (params384.n : ℤ) • P = 0) {k : ℕ}
    (hk : k ≤ params384.n) :
    (sgn (makeOdd params384.n k).2 * val (((makeOdd params384.n k).1 + 2 ^ 384) >>> 1) (places 384)) • P = k • P := by
  obtain ⟨odd, le, c, hc⟩ : (makeOdd params384.n k).1 % 2 = 1 ∧ (makeOdd params384.n k).1 ≤ params384.n ∧
      (params384.n : ℤ) ∣ sgn (makeOdd params384.n k).2 * (makeOdd params384.n k).1 - k := by
    rcases hk.lt_or_eq with hk | rfl
    · obtain ⟨a, b, -, c⟩ := makeOdd_spec (n := params384.n) (by decide +kernel) hk
      exact ⟨a, b, c⟩
    · decide +kernel
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  have e : ((2 : ℤ) ^ 384) = ((2 ^ 384 : ℕ) : ℤ) := by push_cast
  have ev : 2 ^ 384 % 2 = 0 := by decide +kernel
  rw [val_places (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.shiftRight_eq_div_pow, e,
    show 2 * (((((makeOdd params384.n k).1 + 2 ^ 384) / 2 ^ 1 : ℕ)) : ℤ) + 1 - (2 ^ 384 : ℕ) =
      (makeOdd params384.n k).1 by omega, eq_add_of_sub_eq hc, add_zsmul, mul_comm, mul_zsmul, hP, zsmul_zero,
    zero_add, natCast_zsmul]

theorem short_signs {k : ℕ} (h : k % 2 = 1 ∧ k < 2 ^ 192) : val ((k + 2 ^ 192) >>> 1) (places 192) = k := by
  have e : ((2 : ℤ) ^ 192) = ((2 ^ 192 : ℕ) : ℤ) := by push_cast
  have ev : 2 ^ 192 % 2 = 0 := by decide +kernel
  rw [val_places (by rw [Nat.shiftRight_eq_div_pow]; omega), Nat.shiftRight_eq_div_pow, e]
  omega

theorem half_fits {a : ℕ} (ha : a < params384.n) : a + (2 ^ 384 - 1 - params384.n) / 2 < 2 ^ 384 := by
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  omega

/-- `a` from 384 signs over `G / 2`. -/
theorem half_signs {H : P384.Point} (hH : (2 : ℤ) • H = P384.G) {a : ℕ}
    (ha : a + (2 ^ 384 - 1 - params384.n) / 2 < 2 ^ 384) :
    val (a + (2 ^ 384 - 1 - params384.n) / 2) (places 384) • H = a • P384.G := by
  have hn : params384.n < 2 ^ 384 := by decide +kernel
  have ho : params384.n % 2 = 1 := by decide +kernel
  have e : ((2 : ℤ) ^ 384) = ((2 ^ 384 : ℕ) : ℤ) := by push_cast
  have ev : 2 ^ 384 % 2 = 0 := by decide +kernel
  have h0 : H ≠ 0 := fun e => P384.G_ne_zero (by rw [← hH, e, zsmul_zero])
  have z : (params384.n : ℤ) • H = 0 := (P384.zsmul_eq_zero_iff h0 _).2 dvd_rfl
  rw [val_places ha, e, show 2 * ((a + (2 ^ 384 - 1 - params384.n) / 2 : ℕ) : ℤ) + 1 - (2 ^ 384 : ℕ) =
    a * 2 - params384.n by omega, sub_zsmul, z, mul_zsmul, hH, natCast_zsmul, neg_zero, add_zero]

end NistP.Models.Vartime
