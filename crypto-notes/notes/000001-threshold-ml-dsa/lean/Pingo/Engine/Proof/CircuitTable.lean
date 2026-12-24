import Pingo.Engine.Proof.CircuitOrder
import Pingo.Coin.Proof.Bits
/-! The circuit for the coin: one table computes its digit, and runs of ones mark the first zero. -/
noncomputable section
namespace Pingo.Engine.Proof.Wires
open Function Finset

/-- A Boolean as a bit. -/
def tb (b : Bool) : Bit := if b then 1 else 0
theorem tb_decide (x : Bit) : tb (decide (x = 1)) = x := by revert x; decide
theorem tb_and (a b : Bool) : tb (a && b) = tb a * tb b := by revert a b; decide
theorem tb_val (b : Bool) : (tb b).val = b.toNat := by revert b; decide
theorem tb_parity (n : ℕ) : tb (decide (n % 2 = 1)) = n := by
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> rfl
theorem length_filter {α : Type} (p : α → Bool) (l : List α) : ((l.filter p).length : Bit) = (l.map fun y => tb (p y)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih, tb, add_comm]

/-! Runs of ones -/
section Ones
variable {n : ℕ} (ρ : Fin n → Bool)
/-- Bit `k` of a list of bits, and zero past its end. -/
def bitAt (k : ℕ) : Bit := if h : k < n then tb (ρ ⟨k, h⟩) else 0
theorem run_eq {k : ℕ} (hk : k ≤ n) : ∏ i ∈ range k, bitAt ρ i = if k ≤ Coin.ones ρ then 1 else 0 := by
  obtain ⟨-, a, b⟩ := (Coin.Proof.ones_eq_iff ρ _).1 rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih (by omega), bitAt, dif_pos (by omega : k < n)]
    rcases lt_trichotomy k (Coin.ones ρ) with h | h | h
    · rw [if_pos h.le, if_pos (show k + 1 ≤ _ from h), a _ h]; rfl
    · rw [b ⟨k, _⟩ h, if_neg (show ¬ k + 1 ≤ Coin.ones ρ by omega)]; exact mul_zero _
    · rw [if_neg (by omega), if_neg (by omega), zero_mul]
theorem first_zero (θ : ℕ → Bit) :
    ∑ k ∈ range n, (∏ i ∈ range k, bitAt ρ i + ∏ i ∈ range (k + 1), bitAt ρ i) * θ k =
      if Coin.ones ρ < n then θ (Coin.ones ρ) else 0 := by
  have : ∀ k ∈ range n, (∏ i ∈ range k, bitAt ρ i + ∏ i ∈ range (k + 1), bitAt ρ i) * θ k =
      if Coin.ones ρ = k then θ k else 0 := fun k hk => by
    have := mem_range.1 hk
    rw [run_eq ρ (by omega), run_eq ρ (by omega)]
    rcases lt_trichotomy k (Coin.ones ρ) with h | h | h
    · rw [if_pos h.le, if_pos (show k + 1 ≤ _ from h), if_neg h.ne', CharTwo.add_self_eq_zero, zero_mul]
    · rw [if_pos h.le, if_neg (by omega), if_pos h.symm, add_zero, one_mul]
    · rw [if_neg (by omega), if_neg (by omega), if_neg h.ne, add_zero, zero_mul]
  rw [sum_congr rfl this, sum_ite_eq]
  simp only [mem_range]
end Ones

/-! One table -/
variable (t : Coin.Table) (f : Fin 4 ⊕ Fin 43 → Bit) (sv : Cell → Bit)
/-- The value of a term of a table, for the fair bits `f` and the shown values `sv`. -/
def lterm : Src (Fin 4 ⊕ Fin 43) Cell → Bit
  | .one => 1
  | .drawn i => f i
  | .shown c => sv c
def lval (w : Local) : Bit := (w.map (lterm f sv)).sum
def lform (c : CellName) : Bit := ((c.prods t).map fun p => lval f sv p.1 * lval f sv p.2).sum + lval f sv (c.lin t)
/-- The fair bits of the table as Booleans. -/
def lbits : Coin.DigitBits := (fun i => f (.inl i) = 1, fun i => f (.inr i) = 1)

theorem lval_append (w w' : Local) : lval f sv (w ++ w') = lval f sv w + lval f sv w' := by simp [lval]
theorem lval_nil : lval f sv [] = 0 := rfl
theorem lval_flatMap {α : Type} (p : α → Bool) (g : α → Local) (l : List α) :
    lval f sv ((l.filter p).flatMap g) = (l.map fun y => tb (p y) * lval f sv (g y)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih, tb, lval_append]
theorem lval_fair (k : ℕ) : lval f sv (fairWire k) = bitAt (lbits f).2 k := by
  unfold fairWire bitAt; split_ifs
  · simp [lval, lterm, lbits, tb_decide]
  · rfl

/-- The product of the bits that `x` names. -/
def mono (c : Fin 4 → Bit) (x : Fin 16) : Bit := ∏ e : Fin 4, if x.val.testBit e then c e else 1
theorem mono_split : ∀ (c : Fin 4 → Bit) (x : Fin 16), 2 ≤ weight16 x →
    mono c (firstPart x) * mono c (x - firstPart x) = mono c x := by decide +kernel
theorem weight_split : ∀ x : Fin 16, 2 ≤ weight16 x → weight16 (firstPart x) < weight16 x ∧
    weight16 (x - firstPart x) < weight16 x ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4 ∧ x ≠ 8 := by decide +kernel
theorem weight_small : ∀ x : Fin 16, ¬ 2 ≤ weight16 x → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 := by decide +kernel
theorem mono_small : ∀ c : Fin 4 → Bit, mono c 0 = 1 ∧ mono c 1 = c 0 ∧ mono c 2 = c 1 ∧ mono c 4 = c 2 ∧ mono c 8 = c 3 := by
  decide +kernel
theorem mono_cell : ∀ (c : Fin 4 → Bit) (x : Fin 16),
    mono c x = tb (decide (x.val &&& (Coin.cell fun i => c i = 1).val = x.val)) := by decide +kernel
theorem between : ∀ y c : Fin 16, ∑ x : Fin 16, tb (decide (y.val &&& x.val = y.val)) * tb (decide (x.val &&& c.val = x.val)) =
    if y = c then 1 else 0 := by decide +kernel
theorem cell_bit : ∀ (c : Fin 4 → Bit) (e : Fin 4), tb ((Coin.cell fun i => c i = 1).val.testBit e) = c e := by decide +kernel
theorem sum_finRange {n : ℕ} (g : Fin n → Bit) : ((List.finRange n).map g).sum = ∑ i, g i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- The bit of the threshold at position `k`, if the first zero is there. -/
def zterm (k : ℕ) : Bit := (∏ i ∈ range k, bitAt (lbits f).2 i + ∏ i ∈ range (k + 1), bitAt (lbits f).2 i) *
  tb ((t.th (Coin.cell (lbits f).1)).testBit (42 - k))
theorem split43 (g : ℕ → Bit) : ∑ k ∈ range 43, g k = ∑ s ∈ range 8, g (0 + s) + (∑ s ∈ range 8, g (8 + s) +
    (∑ s ∈ range 9, g (16 + s) + (∑ s ∈ range 9, g (25 + s) + ∑ s ∈ range 9, g (34 + s)))) := by
  rw [show 43 = 0 + 8 + 8 + 9 + 9 + 9 from rfl, sum_range_add, sum_range_add, sum_range_add, sum_range_add, sum_range_add]
  simp only [sum_range_zero, Nat.reduceAdd]
  ring
theorem lval_cons (s) (w : Local) : lval f sv (s :: w) = lterm f sv s + lval f sv w := rfl

variable {t f sv} (H : ∀ c : Cell, sv c = lform t f sv c.1)
include H
theorem lval_shown {c : CellName} (v : c.valid) : lval f sv (shownAt c) = lform t f sv c := by
  rw [shownAt, dif_pos v, ← H ⟨c, v⟩]; simp [lval, lterm]
theorem lval_m (x : Fin 16) : lval f sv (mWire x) = mono (fun i => f (.inl i)) x := by
  induction hn : weight16 x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    by_cases w : 2 ≤ weight16 x
    · obtain ⟨a, b, k0, k1, k2, k4, k8⟩ := weight_split x w
      rw [mWire, if_neg k0, if_neg k1, if_neg k2, if_neg k4, if_neg k8, lval_shown H (by simpa [CellName.valid] using w),
        ← mono_split _ x w, ← ih _ a _ rfl, ← ih _ b _ rfl]
      simp [lform, CellName.prods, CellName.lin, lval_nil]
    · obtain ⟨k0, k1, k2, k4, k8⟩ := mono_small fun i => f (.inl i)
      rcases weight_small x w with rfl | rfl | rfl | rfl | rfl
      exacts [k0 ▸ add_zero _, k1 ▸ add_zero _, k2 ▸ add_zero _, k4 ▸ add_zero _, k8 ▸ add_zero _]
theorem lval_cell (g : Fin 16 → Bool) : lval f sv (cellWire g) = tb (g (Coin.cell (lbits f).1)) := by
  rw [cellWire, lval_flatMap, sum_finRange]
  simp only [lval_m H, mono_cell, coefficient, tb_parity, length_filter, sum_finRange, tb_and, sum_mul]
  rw [sum_comm]
  simp only [mul_right_comm _ (tb (g _)), ← sum_mul, between, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
  rfl
theorem lval_h (b : Fin 5) {s : ℕ} (hs : s ≤ blockLen b) :
    lval f sv (hWire b s) = ∏ k ∈ range s, bitAt (lbits f).2 (blockStart b + k) := by
  have nine : blockLen b ≤ 9 := (by decide : ∀ b, blockLen b ≤ 9) b
  induction s with
  | zero => simp [hWire, lval, lterm]
  | succ s ih =>
    rcases s with _ | s
    · simp [hWire, lval_fair]
    · have v : (Fin.ofNat 10 (s + 1 + 1)).val = s + 1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hWire, if_neg (by omega), if_neg (by omega), lval_shown H (by simp only [CellName.valid, v]; simp; omega),
        prod_range_succ, ← ih (by omega), ← lval_fair f sv]
      simp only [lform, CellName.prods, CellName.lin, v, lval_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      rfl
theorem lval_zero (b : Fin 5) :
    (∏ k ∈ range (blockStart b), bitAt (lbits f).2 k) * ((zeroProducts t b).map fun p => lval f sv p.1 * lval f sv p.2).sum =
      ∑ s ∈ range (blockLen b), zterm t f (blockStart b + s) := by
  rw [zeroProducts, List.map_map, ← sum_list_map_range, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have := mem_range.1 hs
  simp only [comp, lval_append, lval_cell H, lval_h H b this.le, lval_h H b (s := s + 1) this, zterm]
  rw [add_assoc (blockStart b) s 1, prod_range_add _ (blockStart b) s, prod_range_add _ (blockStart b) (s + 1)]
  ring
where sum_list_map_range {n : ℕ} {g : ℕ → Bit} : ∑ i ∈ range n, g i = ((List.range n).map g).sum := rfl
theorem lval_p : lval f sv (pWire 0) = ∏ k ∈ range 8, bitAt (lbits f).2 k ∧ lval f sv (pWire 1) = ∏ k ∈ range 16, bitAt (lbits f).2 k ∧
    lval f sv (pWire 2) = ∏ k ∈ range 25, bitAt (lbits f).2 k ∧ lval f sv (pWire 3) = ∏ k ∈ range 34, bitAt (lbits f).2 k := by
  have step : ∀ b : Fin 5, (CellName.P b).valid → lval f sv (pWire (b - 1)) = ∏ k ∈ range (blockStart b), bitAt (lbits f).2 k →
      lval f sv (pWire b) = ∏ k ∈ range (blockStart b + blockLen b), bitAt (lbits f).2 k := fun b v h => by
    rw [pWire, if_neg (by rintro rfl; cases v), lval_shown H v, prod_range_add, ← h, ← lval_h H b le_rfl]
    simp [lform, CellName.prods, CellName.lin, lval_nil]
  have a : lval f sv (pWire 0) = ∏ k ∈ range 8, bitAt (lbits f).2 k := by
    simpa [blockStart, pWire] using lval_h H 0 (s := 8) le_rfl
  have b := step 1 rfl a
  have c := step 2 rfl b
  exact ⟨a, b, c, step 3 rfl c⟩
theorem lval_kp : lval f sv (shownAt .kp) = tb (Coin.keeps (t.th (Coin.cell (lbits f).1)) (lbits f).2) := by
  have V : ∀ b : Fin 5, (CellName.V b).valid →
      lval f sv (shownAt (.V b)) = ((zeroProducts t b).map fun p => lval f sv p.1 * lval f sv p.2).sum := fun b v => by
    rw [lval_shown H v]; simp [lform, CellName.prods, CellName.lin, lval_nil]
  obtain ⟨p0, p1, p2, p3⟩ := lval_p H
  have z : ∑ k ∈ range 43, zterm t f k = _ := first_zero (lbits f).2 fun k => tb ((t.th (Coin.cell (lbits f).1)).testBit (42 - k))
  have z0 : (∏ k ∈ range 0, bitAt (lbits f).2 k) * _ = ∑ s ∈ range 8, zterm t f (0 + s) := lval_zero H 0
  have z1 : (∏ k ∈ range 8, bitAt (lbits f).2 k) * _ = ∑ s ∈ range 8, zterm t f (8 + s) := lval_zero H 1
  have z2 : (∏ k ∈ range 16, bitAt (lbits f).2 k) * _ = ∑ s ∈ range 9, zterm t f (16 + s) := lval_zero H 2
  have z3 : (∏ k ∈ range 25, bitAt (lbits f).2 k) * _ = ∑ s ∈ range 9, zterm t f (25 + s) := lval_zero H 3
  have z4 : (∏ k ∈ range 34, bitAt (lbits f).2 k) * _ = ∑ s ∈ range 9, zterm t f (34 + s) := lval_zero H 4
  rw [prod_range_zero, one_mul] at z0
  rw [lval_shown H rfl]
  simp only [lform, CellName.prods, CellName.lin, lval_nil, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, V 1 rfl, V 2 rfl, V 3 rfl, V 4 rfl]
  rw [show pWire (1 - 1) = pWire 0 from rfl, show pWire (2 - 1) = pWire 1 from rfl, show pWire (3 - 1) = pWire 2 from rfl,
    show pWire (4 - 1) = pWire 3 from rfl, p0, p1, p2, p3, z0, z1, z2, z3, z4, ← split43, z]
  unfold Coin.keeps
  split_ifs with h <;> simp [h, tb]
theorem lval_J (e : Fin 4) : lval f sv (shownAt (.J e)) = tb ((t.digit (lbits f)).val.testBit e) := by
  rw [lval_shown H rfl]
  simp only [lform, CellName.prods, CellName.lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, lval_kp H,
    lval_cons, lterm, aliasWire, lval_cell H,
    Coin.Table.digit]
  split_ifs with k
  · rw [k, show tb true = 1 from rfl, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact (cell_bit (fun i => f (.inl i)) e).symm
  · rw [Bool.not_eq_true] at k
    rw [k, show tb false = 0 from rfl, zero_mul, zero_add]

end Pingo.Engine.Proof.Wires
