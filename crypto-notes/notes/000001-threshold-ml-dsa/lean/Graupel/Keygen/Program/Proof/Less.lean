import Graupel.Keygen.Program.Proof.Signs
/-! # Comparisons on true values -/
noncomputable section
namespace Graupel.Keygen.Program
open Classical Finset Layout
open Moulin (Fp coords)
open Moulin.Proof (psi)
open MoulinUnaided.Box (root unity cubeRoot)

variable {τ V : ℕ → Fp} {l : Line}
/-- A segment holds two bits, which are not both 1. -/
def Seg (τ : ℕ → Fp) (y : Val × Val) : Prop := y.1 τ = 0 ∧ y.2 τ = 0 ∨ y.1 τ = 1 ∧ y.2 τ = 0 ∨ y.1 τ = 0 ∧ y.2 τ = 1
/-- What a list of segments says. -/
def lessOf (τ : ℕ → Fp) : List (Val × Val) → Fp
  | [] => 0
  | y :: x => y.1 τ + y.2 τ * lessOf τ x
theorem Seg.bits {y} (h : Seg τ y) : IsBit (y.1 τ) ∧ IsBit (y.2 τ) := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [IsBit, a, b]
theorem factors_later (x y : Val × Val) (rest) (u : ℕ) : factors (x :: y :: rest) (u + 2) = factors rest u := by
  simp only [factors, Nat.add_div_right u (show 0 < 2 by decide), Nat.add_mod_right, Nat.mul_succ, List.getD_cons_succ]
theorem join_true : ∀ (x : List (Val × Val)) (i : ℕ), (∀ y ∈ x, Seg τ y) →
    (∀ u, u + 1 < x.length → square V l (i + u) τ = factors x u τ ^ 2) →
    (∀ y ∈ join V l i x, Seg τ y) ∧ lessOf τ (join V l i x) = lessOf τ x ∧ (join V l i x).length = (x.length + 1) / 2
  | [], _, a, _ => ⟨by simpa [join] using a, rfl, rfl⟩
  | [_], _, a, _ => ⟨by simpa [join] using a, rfl, by simp [join]⟩
  | x :: y :: rest, i, a, b => by
    have sx := a x (by simp); have sy := a y (by simp)
    obtain ⟨ia, ib, ic⟩ := join_true rest (i + 2) (fun z hz => a z (by simp [hz])) fun u hu => by
      rw [Nat.add_assoc, Nat.add_comm 2 u, b (u + 2) (by simp; omega), factors_later]
    have p0 : both V l i x.2 y.1 τ = x.2 τ * y.1 τ := both_bits (b 0 (by simp)) sx.bits.2 sy.bits.1
    have p1 (ne : rest ≠ []) : both V l (i + 1) x.2 y.2 τ = x.2 τ * y.2 τ :=
      both_bits (b 1 (by have := List.length_pos_iff.2 ne; simp; omega)) sx.bits.2 sy.bits.2
    rw [join]
    refine ⟨fun z hz => ?_, ?_, by simp only [List.length_cons, ic]; omega⟩
    · rcases List.mem_cons.1 hz with rfl | hz
      · unfold Seg
        by_cases ne : rest = []
        · simp only [if_pos ne, Pi.add_apply, p0, Pi.zero_apply]
          rcases sx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases sy with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> simp [a, b, c]
        · simp only [if_neg ne, Pi.add_apply, p0, p1 ne]
          rcases sx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rcases sy with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;> simp [a, b, c, d]
      · exact ia z hz
    · simp only [lessOf, ib, Pi.add_apply, p0]
      by_cases ne : rest = []
      · subst ne; simp [lessOf]
      · rw [if_neg ne, p1 ne]; ring
theorem segments_true {L : ℕ → Line} {c : ℕ} {x : List (Val × Val)} (hx : x.length = 22) (sx : ∀ y ∈ x, Seg τ y)
    (sq : ∀ r < 5, ∀ u < joins r, square V (L r) (joins r * c + u) τ = factors (segments V L c x r) u τ ^ 2) :
    ∀ r ≤ 5, (∀ y ∈ segments V L c x r, Seg τ y) ∧ lessOf τ (segments V L c x r) = lessOf τ x ∧
      (segments V L c x r).length = joins r + 1
  | 0, _ => ⟨sx, rfl, hx⟩
  | r + 1, hr => by
    obtain ⟨a, b, e⟩ := segments_true hx sx sq r (by omega)
    obtain ⟨a', b', e'⟩ := join_true (V := V) (l := L r) _ (joins r * c) a fun u hu => sq r (by omega) u (by omega)
    refine ⟨a', b'.trans b, e'.trans ?_⟩
    rw [e]
    obtain rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    all_goals rfl
theorem less_lessOf {x : List (Val × Val)} (h : x.length = 1) : less x τ = lessOf τ x := by
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 h
  simp [less, lessOf]

/-! ## Digits -/
/-- The number that the first n digits in base 4 give, for the bits β. -/
def numeral (β : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range (2 * n), 2 ^ j * β j
theorem numeral_succ (β n) : numeral β (n + 1) = numeral β n + 4 ^ n * (2 * β (2 * n + 1) + β (2 * n)) := by
  rw [numeral, numeral, Nat.mul_succ, sum_range_succ, sum_range_succ, pow_succ, pow_mul]; norm_num; ring
theorem numeral_lt {β : ℕ → ℕ} (hβ : ∀ j, β j ≤ 1) : ∀ n, numeral β n < 4 ^ n
  | 0 => by simp [numeral]
  | n + 1 => by
    have := numeral_lt hβ n; have := hβ (2 * n + 1); have := hβ (2 * n)
    have : 4 ^ n * (2 * β (2 * n + 1) + β (2 * n)) ≤ 4 ^ n * 3 := Nat.mul_le_mul_left _ (by omega)
    rw [numeral_succ, pow_succ]; omega
theorem lt_digit {N a b d e : ℕ} (ha : a < N) (hb : b < N) : a + N * d < b + N * e ↔ d < e ∨ d = e ∧ a < b := by
  rcases lt_trichotomy d e with h | rfl | h
  · have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
  · omega
  · have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt h); rw [Nat.mul_succ] at this; omega
/-- One digit against the digit e of the public number. -/
theorem digit_true {u v w : Val} {a b e : ℕ} (one : τ Layout.one = 1) (ha : a ≤ 1) (hb : b ≤ 1) (he : e < 4) (hu : u τ = a) (hv : v τ = b)
    (hw : w τ = u τ * v τ) : let is (d : ℕ) := [unit - u - v + w, v - w, u - w, w].getD d 0
    (∑ d ∈ range e, is d) τ = (if 2 * a + b < e then 1 else 0) ∧ is e τ = if 2 * a + b = e then 1 else 0 := by
  rw [hu, hv] at hw
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals obtain rfl | rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
  all_goals simp [sum_range_succ, unit, cell, one, hu, hv, hw]

variable (h : Opened τ V) (S : Squares V) {c : ℕ} (hc : c < 6)
/-- The bits of candidate c as numbers. -/
def bitsOf (τ V : ℕ → Fp) (c j : ℕ) : ℕ := if bitOf V c j τ = 1 then 1 else 0
theorem bitsOf_le (j) : bitsOf τ V c j ≤ 1 := by unfold bitsOf; split <;> omega
include h S hc
theorem Opened.bitOf {j : ℕ} (hj : j < 44) : IsBit (bitOf V c j τ) := h.bit S (.inr ⟨_, by omega, rfl⟩)
theorem Opened.bitsOf {j : ℕ} (hj : j < 44) : Program.bitOf V c j τ = bitsOf τ V c j := by
  unfold Program.bitsOf
  rcases h.bitOf S hc hj with e | e <;> simp [e]
theorem Opened.pair {i : ℕ} (hi : i < 22) : pair V c i τ = Program.bitOf V c (2 * i + 1) τ * Program.bitOf V c (2 * i) τ := by
  have mem : Line.pairs c ∈ order := (by decide : ∀ c < 6, Line.pairs c ∈ order) c hc
  exact both_bits (h.square mem rfl hi) (h.bitOf S hc (by omega)) (h.bitOf S hc (by omega))
theorem Opened.digits {k : ℕ} (hk : k < 4 ^ 22) : (digits V c k).length = 22 ∧ (∀ y ∈ digits V c k, Seg τ y) ∧
    lessOf τ (digits V c k) = if numeral (Program.bitsOf τ V c) 22 < k then 1 else 0 := by
  have one (i) (hi : i < 22) := digit_true (w := Program.pair V c i) h.one (bitsOf_le (τ := τ) (V := V) (c := c) (2 * i + 1))
    (bitsOf_le (τ := τ) (V := V) (c := c) (2 * i)) (Nat.mod_lt (k / 4 ^ i) (show 0 < 4 by decide)) (h.bitsOf S hc (by omega))
    (h.bitsOf S hc (by omega)) (h.pair S hc hi)
  refine ⟨by simp [Program.digits], fun y hy => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a, b⟩ := one i (by simpa using hi)
    unfold Seg
    dsimp only at a b ⊢
    rw [a, b]
    split_ifs <;> first | omega | simp
  · have all : ∀ n ≤ 22, lessOf τ ((List.range n).reverse.map fun i =>
        let u := Program.bitOf V c (2 * i + 1); let v := Program.bitOf V c (2 * i); let w := Program.pair V c i
        let is (d : ℕ) := [unit - u - v + w, v - w, u - w, w].getD d 0
        (∑ d ∈ range (k / 4 ^ i % 4), is d, is (k / 4 ^ i % 4))) =
        if numeral (Program.bitsOf τ V c) n < k % 4 ^ n then 1 else 0 := by
      intro n hn
      induction n with
      | zero => simp [lessOf, numeral, Nat.mod_one]
      | succ n ih =>
        obtain ⟨a, b⟩ := one n (by omega)
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons, lessOf, ih (by omega)]
        dsimp only at a b ⊢
        rw [a, b, numeral_succ, Nat.mod_pow_succ]
        simp only [lt_digit (numeral_lt (bitsOf_le (τ := τ) (V := V) (c := c)) n) (Nat.mod_lt k (show 0 < 4 ^ n by positivity))]
        split_ifs <;> first | omega | simp
    have := all 22 le_rfl
    rwa [Nat.mod_eq_of_lt hk] at this
omit S hc in
theorem Opened.round {L : ℕ → Line} {n e r u : ℕ} {F : ℕ → ℕ → List (Val × Val)} (mem : L r ∈ order) (sq : (L r).Squares = true)
    (len : (L r).len = n * joins r) (he : e < n) (hu : u < joins r)
    (val : ∀ i, value V (L r) i = factors (F (i / joins r) r) (i % joins r)) :
    Program.square V (L r) (joins r * e + u) τ = factors (F e r) u τ ^ 2 := by
  have : joins r * (e + 1) ≤ joins r * n := Nat.mul_le_mul_left _ he
  rw [Nat.mul_succ, Nat.mul_comm _ n] at this
  rw [h.square mem sq (by omega), val, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hu, Nat.mod_eq_of_lt hu, Nat.add_zero]
theorem Opened.good : value V .good c τ = if numeral (Program.bitsOf τ V c) 22 < Moulin.P then 1 else 0 := by
  obtain ⟨a, b, e⟩ := h.digits S hc (k := Moulin.P) (by decide)
  obtain ⟨-, f, g⟩ := segments_true (V := V) (L := .range) (c := c) a b (fun r hr u hu =>
    h.round (F := ranges V) (n := 6) ((by decide : ∀ r < 5, Line.range r ∈ order) r hr) rfl rfl hc hu fun _ => rfl) 5 le_rfl
  rw [← e, ← f]
  exact less_lessOf g
omit hc in
theorem Opened.ends {e : ℕ} (he : e < 4) (hc : chosen V (e / 2) < 6) : let o := Program.told V .masked (e / 2)
    less (ends V e 5) τ = if numeral (Program.bitsOf τ V (chosen V (e / 2))) 22 <
      (if e % 2 = 0 then o.val + 1 else (o - cap (e / 2)).val) then 1 else 0 := by
  intro o
  have lt : (if e % 2 = 0 then o.val + 1 else (o - cap (e / 2)).val) < 4 ^ 22 := by
    have := o.val_lt; have := (o - cap (e / 2)).val_lt
    simp only [Moulin.P] at *
    split <;> omega
  obtain ⟨a, b, d⟩ := h.digits S hc lt
  obtain ⟨-, f, g⟩ := segments_true (V := V) (L := .ends) (c := e) a b (fun r hr u hu =>
    h.round (F := Program.ends V) (n := 4) ((by decide : ∀ r < 5, Line.ends r ∈ order) r hr) rfl rfl he hu fun _ => rfl) 5 le_rfl
  rw [← d, ← f]
  exact less_lessOf g
omit h S hc in
theorem interval {t : Fp} {R k : ℕ} (hR : R < Moulin.P) (hk : k < Moulin.P) : let o := t + R
    ((if R < o.val + 1 then 1 else 0) - (if R < (o - k).val then 1 else 0) + if o.val < k then 1 else 0 : Fp) =
      if t.val ≤ k then 1 else 0 := by
  intro o
  have T := t.val_lt
  have e : o.val = (t.val + R) % Moulin.P := by rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hR]
  have d : (o - k).val = (o.val + (Moulin.P - k)) % Moulin.P := by
    rw [show o - k = o + ((Moulin.P - k : ℕ) : Fp) by rw [Nat.cast_sub hk.le, ZMod.natCast_self]; ring, ZMod.val_add, ZMod.val_natCast,
      Nat.add_mod_mod]
  simp only [Moulin.P] at *
  split_ifs <;> first | omega | simp
omit h S hc in
theorem chosen_good {x : ℕ} (hx : x < 2) (two : 2 ≤ (goods V).length) : chosen V x < 6 ∧ told V .good (chosen V x) = 1 := by
  have mem : chosen V x ∈ goods V := by
    rw [chosen, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  obtain ⟨c6, g⟩ := List.mem_filter.1 mem
  exact ⟨List.mem_range.1 c6, of_decide_eq_true g⟩
theorem Opened.number : (∑ j ∈ range 44, (2 : Fp) ^ j • Program.bitOf V c j) τ = (numeral (Program.bitsOf τ V c) 22 : ℕ) := by
  rw [numeral, show 2 * 22 = 44 from rfl, Finset.sum_apply, Nat.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Pi.smul_apply, h.bitsOf S hc (mem_range.1 hj), smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
omit h hc in
theorem Truly.passes (T : Truly τ V) {x : ℕ} (hx : x < 2) (two : 2 ≤ (goods V).length) :
    passes V x τ = if (tested V x τ).val ≤ cap x then 1 else 0 := by
  have h := T.toOpened
  obtain ⟨c6, g⟩ := chosen_good hx two
  have lt : numeral (Program.bitsOf τ V (chosen V x)) 22 < Moulin.P := by
    by_contra n
    rw [T.good _ c6, h.good S c6, if_neg n] at g
    exact zero_ne_one g
  have o : Program.told V .masked x = tested V x τ + (numeral (Program.bitsOf τ V (chosen V x)) 22 : ℕ) := by
    rw [T.sums x hx, ← h.number S c6]; rfl
  have a := h.ends S (e := 2 * x) (by omega) (by rw [show 2 * x / 2 = x by omega]; exact c6)
  have b := h.ends S (e := 2 * x + 1) (by omega) (by rw [show (2 * x + 1) / 2 = x by omega]; exact c6)
  simp only [Nat.mul_div_cancel_left x (show 0 < 2 by decide), Nat.mul_mod_right, if_true] at a
  simp only [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega, one_ne_zero, if_false] at b
  rw [← interval lt (k := cap x) (by unfold cap; split <;> decide), ← o, ← a, ← b]
  simp only [Program.passes, Pi.add_apply, Pi.sub_apply]
  split_ifs <;> simp [unit, cell, h.one]
end Graupel.Keygen.Program
