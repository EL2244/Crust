import Refine.Flat.Proof.Table.Sound
import Refine.Flat.Proof.Table.RowsA
import Refine.Flat.Proof.Table.RowsB
import Refine.Flat.Proof.Table.RowsC
import Refine.Flat.Proof.Table.RowsD
import Refine.Flat.Proof.Table.RowsE
import Refine.Flat.Proof.Table.RowsF
import Aggregate.Flat.Proof.BoolParts
import Aggregate.Inner.Proof.RingCheckBase.Link
/-! # The two files hold the tables of the slot circuit -/
namespace Refine.Flat.Table
open Finset Refine.Flat.Tables Aggregate.Iop Aggregate.Iop.Inner Aggregate.Circuit.Rounds.Circ
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Slot.Each
open Aggregate.Flat (cat circuit)
open scoped Classical

/-! ## The expressions of the circuit -/

theorem exprAt_none {c : CCirc} (h : Form c) {cr idx : ℕ} (hi : if cr = 1 then 320 ≤ idx else 4152 ≤ idx) :
    exprAt c cr idx = kc 0 := by
  unfold exprAt
  split
  · rw [if_pos ‹_›] at hi
    rw [List.getElem?_eq_none (by rw [h.2.1]; omega)]
  · rw [if_neg ‹_›] at hi
    rw [List.getElem?_eq_none (by rw [h.2.2.1]; omega)]
theorem exprAt_generic (idx : ℕ) : exprAt circuit 0 idx = generic idx := by
  have hp : ∀ g k, (10 + g, k) ∈ pub ↔ g = 0 ∧ k = 2 := fun g k => by
    simp only [pub, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, List.mem_singleton]
    exact ⟨fun h => h.elim (fun ⟨i, h1, h2, _⟩ => by omega) fun h => by omega, fun h => .inr (by omega)⟩
  have hg : circuit.genRows = eachCirc.genRows := by unfold circuit; generalize eachCirc = c; rfl
  rw [generic, exprAt, exprAt, if_neg (by decide), if_neg (by decide), hg, eachCirc, remap]
  simp only [List.getElem?_mapIdx, units_length]
  generalize (slotCirc []).genRows = l
  have h8 : idx % 8 < 8 := Nat.mod_lt _ (by norm_num)
  cases l[idx / 8]? with
  | none => simp [kc]
  | some r =>
    have e (k) (hk : idx % 8 = k) : ((10 + idx / 8, k) ∈ pub) = (idx = 2) := propext ((hp _ _).trans (by omega))
    simp only [Option.map_some]
    generalize hk : idx % 8 = k at h8
    interval_cases k <;> simp [e _ hk, kc]

theorem pick (f : ℕ → Bool) (a : ℕ) {n R : ℕ} (h : below (fun i => f (a + i)) n = true) (h1 : a ≤ R) (h2 : R < a + n) :
    f R = true := by
  have := below_lt h (R - a) (by omega)
  rwa [show a + (R - a) = R by omega] at this
theorem block (cr R : ℕ) (hcr : cr < 2) (hR : R < 32) :
    ∃ e, blockOk e cr R = true ∧ ∀ j < 256, e (256 * R + j) = exprAt circuit cr (256 * R + j) := by
  have none (j) (h : if cr = 1 then 320 ≤ 256 * R + j else 4152 ≤ 256 * R + j) :=
    (exprAt_none Aggregate.Flat.Boolean.form_circuit h).symm
  obtain rfl | rfl : cr = 0 ∨ cr = 1 := by omega
  · by_cases h : 17 ≤ R
    · exact ⟨fun _ => kc 0, pick (blockOk _ 0) 17 rows_none h (by omega), fun j _ => none j (by rw [if_neg (by decide)]; omega)⟩
    refine ⟨generic, ?_, fun j _ => (exprAt_generic _).symm⟩
    have : R < 3 ∨ 3 ≤ R ∧ R < 6 ∨ 6 ≤ R ∧ R < 9 ∨ 9 ≤ R ∧ R < 12 ∨ 12 ≤ R ∧ R < 15 ∨ 15 ≤ R := by omega
    rcases this with a | a | a | a | a | a
    · exact pick (blockOk generic 0) 0 rows_0 (by omega) (by omega)
    · exact pick (blockOk generic 0) 3 rows_1 a.1 a.2
    · exact pick (blockOk generic 0) 6 rows_2 a.1 a.2
    · exact pick (blockOk generic 0) 9 rows_3 a.1 a.2
    · exact pick (blockOk generic 0) 12 rows_4 a.1 a.2
    · exact pick (blockOk generic 0) 15 rows_5 a (by omega)
  · by_cases h : 2 ≤ R
    · exact ⟨fun _ => kc 0, pick (blockOk _ 1) 2 units_none h (by omega), fun j _ => none j (by rw [if_pos rfl]; omega)⟩
    · exact ⟨exprAt circuit 1, below_lt (f := fun R => blockOk (exprAt circuit 1) 1 R) units_some R (by omega),
        fun _ _ => rfl⟩

variable {L : Type} [Field L] [CharP L 2]

theorem sum_par {α : Type} (P : α → Prop) : ∀ l : List α,
    (l.map fun t => if P t then (1 : L) else 0).sum = if par (fun t => decide (P t)) l then 1 else 0
  | [] => rfl
  | t :: l => by
    rw [List.map_cons, List.sum_cons, sum_par P l, par]
    by_cases h : P t <;> cases par (fun t => decide (P t)) l <;> simp [h, CharTwo.add_self_eq_zero]

omit [CharP L 2] in
theorem slotTable_terms (c : CCirc) (ρ : ℕ) {w b : ℕ} (hw : w < 2 ^ 13) (hb : b < 2 ^ 6) : slotTable L c ρ (b + 2 ^ 6 * w) =
    ((exprAt c (ρ / 64 % 2) (ρ / 128)).terms.map fun t => if puts t w b (ρ % 64) then (1 : L) else 0).sum := by
  rw [slotTable, if_pos (by omega), show (b + 2 ^ 6 * w) / 64 = w by omega, show (b + 2 ^ 6 * w) % 64 = b by omega]

theorem bits {ρ : ℕ} (h : ρ < 2 ^ 20) :
    (∀ w < 2 ^ 13, ∀ b < 2 ^ 6, (if nodeBit (integer terms) (ρ + 2 ^ 20 * (w + 2 ^ 13 * b)) 39 15808 then (1 : L) else 0) =
      slotTable L circuit ρ (b + 2 ^ 6 * w)) ∧
    (if nodeBit (integer constants) ρ 20 449 then (1 : L) else 0) = slotTable L circuit ρ (2 ^ 19) := by
  obtain ⟨e, h1, h2⟩ := block (ρ / 64 % 2) (ρ / 32768) (by omega) (by omega)
  have := blockOk_sound h1 (by omega) (by omega) (j := ρ / 128 % 256) (b' := ρ % 64) (by omega) (by omega)
  rw [h2 _ (by omega), show 256 * (ρ / 32768) + ρ / 128 % 256 = ρ / 128 by omega,
    show ρ % 64 + 64 * (ρ / 64 % 2) + 128 * (ρ / 128) = ρ by omega] at this
  refine ⟨fun w hw b hb => by rw [this.1 w hw b hb, slotTable_terms _ _ hw hb, sum_par], ?_⟩
  rw [this.2, slotTable, if_neg (lt_irrefl _), Aggregate.Flat.Boolean.remap_circuit]
  simp

/-! ## Sums against eq -/

/-- The extension of f at p. -/
def extend (n : ℕ) (p f : ℕ → L) : L := ∑ x ∈ range (2 ^ n), eqv n p x * f x

section
omit [CharP L 2]
theorem eqv_congr {n : ℕ} {p q : ℕ → L} (h : ∀ k < n, p k = q k) (x : ℕ) : eqv n p x = eqv n q x :=
  prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]
theorem extend_congr {n : ℕ} {p q f g : ℕ → L} (h : ∀ k < n, p k = q k) (h' : ∀ x < 2 ^ n, f x = g x) :
    extend n p f = extend n q g := sum_congr rfl fun x hx => by rw [eqv_congr h, h' x (mem_range.1 hx)]
theorem extend_split (a b : ℕ) (p f : ℕ → L) :
    extend (a + b) p f = extend a p fun u => extend b (drop a p) fun v => f (u + 2 ^ a * v) := by
  rw [extend, sum_split]
  refine sum_congr rfl fun u hu => ?_
  simp only [extend, mul_sum]
  exact sum_congr rfl fun v _ => by rw [eqv_add a b p (mem_range.1 hu), mul_assoc]
theorem extend_comm (a b : ℕ) (p q : ℕ → L) (f : ℕ → ℕ → L) :
    (extend a p fun u => extend b q (f u)) = extend b q fun v => extend a p fun u => f u v := by
  simp only [extend, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem extend_add (n : ℕ) (p f g : ℕ → L) : (extend n p fun x => f x + g x) = extend n p f + extend n p g := by
  simp only [extend, mul_add, sum_add_distrib]
theorem extend_mul (n : ℕ) (p f : ℕ → L) (c : L) : (extend n p fun x => c * f x) = c * extend n p f := by
  simp only [extend, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
theorem extend_pick {n c : ℕ} (hc : c < 2 ^ n) (p : ℕ → L) (a : L) :
    (extend n p fun x => if x = c then a else 0) = eqv n p c * a := by
  simp [extend, hc]
theorem extend_one (p f : ℕ → L) : extend 1 p f = (1 + p 0) * f 0 + p 0 * f 1 := by
  simp [extend, eqv, sum_range_succ]

/-- The double sum of the closing test. -/
noncomputable def closing (c : CCirc) (row p : ℕ → L) (x : L) : L := ∑ i ∈ range (2 ^ 20), ∑ j ∈ range (2 ^ 20),
  eqv 20 row i * eqv 20 (cat 6 (drop 13 p) (cat 13 p fun _ => x)) j * slotTable L c i j

theorem closing_eq (c : CCirc) (row p : ℕ → L) (x : L) : closing c row p x =
    (1 + x) * extend 20 row (fun ρ => extend 13 p fun w => extend 6 (drop 13 p) fun b => slotTable L c ρ (b + 2 ^ 6 * w)) +
      x * eqv 19 p 0 * extend 20 row fun ρ => slotTable L c ρ (2 ^ 19) := by
  set q := cat 6 (drop 13 p) (cat 13 p fun _ => x) with hq
  have q6 (k) (hk : k < 6) : q k = drop 13 p k := if_pos hk
  have q13 (k) (hk : k < 13) : drop 6 q k = p k := by simp [hq, cat, drop, hk]
  have q19 : drop 19 q 0 = x := by simp [hq, cat, drop]
  have q0 : eqv 19 q 0 = eqv 19 p 0 := by
    have a := eqv_add 6 13 q (u := 0) (by norm_num) 0
    have b := eqv_add 13 6 p (u := 0) (by norm_num) 0
    rw [eqv_congr q6, eqv_congr q13] at a
    exact a.trans ((mul_comm _ _).trans b.symm)
  have : closing c row p x = extend 20 row fun ρ => extend (19 + 1) q (slotTable L c ρ) := by
    simp only [closing, extend, mul_sum, mul_assoc, hq]
  rw [this, ← extend_mul, ← extend_mul, ← extend_add]
  refine extend_congr (fun _ _ => rfl) fun ρ _ => ?_
  rw [extend_split]
  simp only [extend_one, q19, extend_add, extend_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  refine congrArg₂ (· + ·) (congrArg _ ?_) ?_
  · rw [extend_split 6 13, extend_comm]
    exact extend_congr q13 fun w _ => extend_congr q6 fun _ _ => rfl
  · rw [mul_assoc, ← q0, ← extend_pick (by norm_num : 0 < 2 ^ 19)]
    refine congrArg _ (extend_congr (fun _ _ => rfl) fun u _ => ?_)
    split
    · subst u; rw [Nat.zero_add]
    · rw [slotTable, if_neg (by omega), if_neg fun h => by omega]
end

/-- **The files give the closing sum of the whole forms.** P joins the row and the column, and Q is the row. -/
theorem tables_eq {row p P Q : ℕ → L} (x : L) (h1 : ∀ k < 20, P k = row k) (h2 : ∀ k < 19, P (20 + k) = p k)
    (h3 : ∀ k < 20, Q k = row k) :
    (1 + x) * value terms P + x * eqv 19 p 0 * value constants Q = closing circuit row p x := by
  have a0 : integer terms 0 = 39 := terms_head 0 (by norm_num)
  have a1 : integer terms (2 * 39 + 1) = 15808 := terms_head _ (by norm_num)
  have b0 : integer constants 0 = 20 := constants_head 0 (by norm_num)
  have b1 : integer constants (2 * 20 + 1) = 449 := constants_head _ (by norm_num)
  have t := value_eq terms_good P
  have k := value_eq constants_good Q
  rw [a0, a1] at t
  rw [b0, b1] at k
  rw [closing_eq]
  refine congrArg₂ (· + ·) (congrArg _ (t.trans ?_)) (congrArg _ (k.trans ?_))
  · refine (extend_split 20 19 P _).trans (extend_congr h1 fun ρ hρ => ?_)
    refine (extend_congr (q := p) h2 fun _ _ => rfl).trans ((extend_split 13 6 p _).trans ?_)
    exact extend_congr (fun _ _ => rfl) fun w hw => extend_congr (fun _ _ => rfl) fun b hb => (bits hρ).1 w hw b hb
  · exact extend_congr h3 fun ρ hρ => (bits hρ).2

end Refine.Flat.Table
