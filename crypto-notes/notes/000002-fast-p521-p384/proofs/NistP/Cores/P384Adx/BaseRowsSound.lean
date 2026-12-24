import NistP.Cores.P384Adx.BaseRows
import NistP.Cert.Field.Bridge
import NistP.Models.P384Adx.Tables
/-!
# From the table lookups by case to the rows of the model
-/
set_option exponentiation.threshold 400

namespace NistP.Cores.P384Adx
open Isa Isa.Sym NistP.Word NistP.Models.P384Adx NistP.Sched NistP.Shell NistP.Arith

theorem val_lt : ∀ l : List W, val 64 l < 2 ^ (64 * l.length)
  | [] => by simp [val]
  | a :: r => by
    have := val_lt r
    have := a.isLt
    rw [val, List.length_cons, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (64 * r.length))]
    calc _ < 2 ^ 64 * (val 64 r + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem testBit_seg (σ : Nat → W) : ∀ (n o p : Nat), p < 64 * n →
    (val 64 (seg σ o n)).testBit p = (σ (o + p / 64)).getLsbD (p % 64)
  | n + 1, o, p, h => by
    rw [seg, val, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (σ o).isLt]
    split
    · rename_i hp
      rw [Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp]; rfl
    · rw [testBit_seg σ n (o + 1) (p - 64) (by omega)]
      rw [show o + 1 + (p - 64) / 64 = o + p / 64 by omega, show (p - 64) % 64 = p % 64 by omega]

theorem bit_single (σ : Nat → W) (f : Nat → Nat) (r : List Slice) : ∀ (n s u : Nat),
    bit σ (((List.range' s n).map fun u => (bitAt (f u)).slice) ++ r) u =
      if u < n then (σ (f (s + u) / 64)).getLsbD (f (s + u) % 64) else bit σ r (u - n)
  | 0, _, _ => by simp
  | n + 1, s, 0 => by simp [List.range', bit, bitAt, Bits.slice, Atom.eval]
  | n + 1, s, u + 1 => by
    have := bit_single σ f r n (s + 1) u
    simp only [List.range', List.map_cons, List.cons_append, bit, bitAt, Bits.slice] at this ⊢
    simp only [show ¬ (u + 1 < 1) by omega, ite_false, Nat.add_sub_cancel, this, Nat.add_lt_add_iff_right,
      Nat.add_sub_add_right, show s + 1 + u = s + (u + 1) by omega]

theorem index_congr {x y : Nat} {s : Bool} (f : Nat → Nat) : ∀ (l : List Nat), (∀ u ∈ l, x.testBit u = y.testBit (f u)) →
    index x s (l.map .bit) = index y s (l.map fun u => .bit (f u))
  | [], _ => rfl
  | a :: r, h => by
    simp only [List.map_cons, Sched.index, Sel.eval, h a (by simp), index_congr f r fun u hu => h u (by simp [hu])]
    rfl

def Form.Wf (c : Form) : Prop :=
  ∀ i < c.n, (c.teeth (c.pos i).2).first + (c.teeth (c.pos i).2).spacing * (c.teeth (c.pos i).2).low + (c.pos i).1 < 384

/-- The stored entry number `i` for the scalar `k`. -/
def Form.entry (c : Form) (ls : List (List (Int × Int))) (k i : Nat) : Nat × Nat :=
  let s := c.teeth (c.pos i).2
  stored ((ls.getD (c.pos i).2 []).getD (s.place k (c.pos i).1) (0, 0)) (s.flip k (c.pos i).1 (decide ((c.pos i).1 ≠ c.top)))

/-- Each row is the entry that its bits select. -/
def Form.Selects (c : Form) (ls : List (List (Int × Int))) (F : Calls) (f : Fn) : Prop := ∀ x, ∀ i < c.n, bitsVal x (c.bits i) ∈ c.vals i →
  (entryOuts i).map ((f.eval F x).getD · 0) = (c.caseFn ls i (bitsVal x (c.bits i))).eval F x

theorem Form.selects {c : Form} {ls f} (h : c.selectOk ls f = true) (F : Calls) : c.Selects ls F f := rowsOk_sound h

theorem Form.select_entry {c : Form} {ls f} (F : Calls) (wf : c.Wf) (h : c.Selects ls F f) {x : List W} {k : Nat}
    (hK : val 64 (sub x 0 6) = signs k) (h6 : x.getD 6 0 = (c.mask (minus k)).1) (h7 : x.getD 7 0 = (c.mask (minus k)).2)
    {i : Nat} (hi : i < c.n) :
    (entryOuts i).map ((f.eval F x).getD · 0) = limbsOf (c.entry ls k i).1 6 ++ limbsOf (c.entry ls k i).2 6 := by
  set s := c.teeth (c.pos i).2 with hs
  set v := bitsVal x (c.bits i) with hv
  have hb : ∀ u, v.testBit u = if u < s.low + 1 then (signs k).testBit (s.first + s.spacing * u + (c.pos i).1)
      else (c.high (minus k)).testBit (u - (s.low + 1)) := by
    intro u
    rw [hv, bitsVal, catNat_testBit, Form.bits, Form.teethBits, ← hs, List.map_append, List.map_map, List.range_eq_range']
    refine (bit_single _ (fun u => s.first + s.spacing * u + (c.pos i).1) _ _ 0 u).trans ?_
    split
    · rename_i hu
      have := wf i hi
      rw [← hs] at this
      have : s.spacing * u ≤ s.spacing * s.low := Nat.mul_le_mul_left _ (by omega)
      rw [← hK, sub, testBit_seg _ _ _ _ (by omega)]
      simp
    · rw [← catNat_testBit, Form.high, ← h6, ← h7]
      have a := (x.getD 6 0).isLt
      have b := (x.getD 7 0).isLt
      simp only [List.map, catNat, Bits.slice, Atom.eval, Nat.shiftRight_zero, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b,
        Nat.mul_zero, Nat.add_zero]
  have hsplit : v = v % 2 ^ (s.low + 1) + 2 ^ (s.low + 1) * c.high (minus k) := by
    have : v / 2 ^ (s.low + 1) = c.high (minus k) := by
      apply Nat.eq_of_testBit_eq
      intro u
      rw [Nat.testBit_div_two_pow, hb, ite_eq_right (by omega), Nat.add_sub_cancel]
    rw [← this, Nat.mod_add_div]
  have hm : v ∈ c.vals i := by
    simp only [Form.vals, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨minus k, by cases minus k <;> simp, _, Nat.mod_lt _ (Nat.two_pow_pos _), hsplit.symm⟩
  rw [h x i hi hm, ← hv]
  have e : c.entryAt ls i v = c.entry ls k i := by
    have t : v.testBit s.low = (s.top (c.pos i).1).eval (signs k) := by rw [hb, ite_eq_left (by omega)]; rfl
    have m : v.testBit (s.low + 1) = minus k := by
      rw [hb, ite_eq_right (by omega), Nat.sub_self, Form.high, Form.mask]
      cases minus k <;> simp [Nat.testBit_zero, Nat.add_mod, Nat.mul_mod]
    simp only [Form.entryAt, Form.entry, ← hs, t, m, Teeth.place, Teeth.flip, Teeth.lows]
    rw [index_congr (y := signs k) (fun u => s.first + s.spacing * u + (c.pos i).1)]
    intro u hu
    rw [hb, ite_eq_left (by have := List.mem_range.1 hu; omega)]
  simp only [Form.caseFn, e, Fn.eval, List.map_map]
  exact List.map_id'' (fun _ => rfl) _

theorem val_limbsOf : ∀ (n x : Nat), x < 2 ^ (64 * n) → val 64 (limbsOf x n) = x
  | 0, x, h => by simp at h; simp [limbsOf, val, h]
  | n + 1, x, h => by
    rw [limbsOf, val, val_limbsOf n _ (by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← Nat.pow_add]; exact h), BitVec.toNat_ofNat, Nat.mod_add_div]

theorem length_limbsOf : ∀ (n x : Nat), (limbsOf x n).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [limbsOf, length_limbsOf n]

/-- The stored numbers are in their ranges. -/
def inRange (t : Int × Int) : Bool :=
  0 ≤ t.1 && t.1 < params384.p && (offset : Int) ≤ t.2 && t.2 < offset + params384.p

def Form.tablesOk (c : Form) (ls : List (List (Int × Int))) : Bool :=
  (List.range 4).all fun e => (ls.getD e []).length == 2 ^ (c.teeth e).low && (ls.getD e []).all inRange

/-- The rows: pairs of a canonical element and a y-coordinate with its offset. -/
def rowsSide (n : Nat) : Side where
  words := []
  sums := (List.range n).flatMap fun i =>
    [(limbsFrom 64 1 (12 * i) 6, ⟨0, params384.p - 1⟩), (limbsFrom 64 1 (12 * i + 6) 6, ⟨offset, offset + params384.p⟩)]
  elems := (List.range n).flatMap fun i => [limbsFrom 64 1 (12 * i) 6, limbsFrom 64 1 (12 * i + 6) 6]

def Form.rows (c : Form) (ls : List (List (Int × Int))) (twin : Bool) (k : Nat) : List P384.F :=
  (List.range c.n).flatMap fun i =>
    (combOf ls twin).entry c.teeth k (c.pos i).1 (decide ((c.pos i).1 ≠ c.top)) (c.pos i).2

theorem sub_of_map {y a b : List W} {i : Nat} (ha : a.length = 6) 
    (h : (entryOuts i).map (y.getD · 0) = a ++ b) : sub y (12 * i) 6 = a ∧ sub y (12 * i + 6) 6 = b :=
  List.append_inj (s₁ := sub y (12 * i) 6) (t₁ := sub y (12 * i + 6) 6) h (by simp [ha, sub, seg])

theorem Form.rows_ok {c : Form} {ls f} (F : Calls) (wf : c.Wf) (h4 : ∀ i < c.n, (c.pos i).2 < 4) (hn : c.n ≤ 64)
    (ht : c.tablesOk ls = true)
    (h : c.Selects ls F f) (twin : Bool) {x : List W} {k : Nat}
    (hK : val 64 (sub x 0 6) = signs k) (h6 : x.getD 6 0 = (c.mask (minus k)).1) (h7 : x.getD 7 0 = (c.mask (minus k)).2) :
    (rowsSide c.n).InRange (f.eval F x) ∧ (rowsSide c.n).res P384.p (f.eval F x) = c.rows ls twin k := by
  have key : ∀ i < c.n, ∃ (t : Int × Int) (fl : Bool), inRange t = true ∧
      (combOf ls twin).entry c.teeth k (c.pos i).1 (decide ((c.pos i).1 ≠ c.top)) (c.pos i).2 =
        [(t.1 : P384.F), if fl then ((2 ^ 384 - 1 : ℕ) : P384.F) - t.2 else t.2] ∧
      (val 64 (sub (f.eval F x) (12 * i) 6) : Int) = t.1 ∧
      (val 64 (sub (f.eval F x) (12 * i + 6) 6) : Int) = if fl then 2 ^ 384 - 1 - t.2 else t.2 := by
    intro i hi
    obtain ⟨a, b⟩ := sub_of_map (length_limbsOf _ _) (c.select_entry F wf h hK h6 h7 hi)
    have ht := List.all_eq_true.1 ht _ (List.mem_range.2 (h4 i hi))
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
    have hp : (c.teeth (c.pos i).2).place k (c.pos i).1 < (ls.getD (c.pos i).2 []).length := by
      have := index_lt (signs k) (((c.teeth (c.pos i).2).top (c.pos i).1).eval (signs k)) ((c.teeth (c.pos i).2).lows (c.pos i).1)
      rw [ht.1]; simpa [Teeth.lows, Teeth.place] using this
    have hr : inRange ((ls.getD (c.pos i).2 []).getD ((c.teeth (c.pos i).2).place k (c.pos i).1) (0, 0)) = true := by
      rw [List.getD_eq_getElem _ _ hp]; exact ht.2 _ (List.getElem_mem _)
    refine ⟨_, (c.teeth (c.pos i).2).flip k (c.pos i).1 (decide ((c.pos i).1 ≠ c.top)), hr, rfl, ?_⟩
    simp only [Form.entry] at a b
    generalize (ls.getD (c.pos i).2 []).getD _ (0, 0) = t at *
    generalize Teeth.flip _ _ _ _ = fl at *
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr
    have e1 : (offset : Int) + params384.p < 2 ^ 384 := by decide +kernel
    have e2 : (0 : Int) ≤ offset := Int.natCast_nonneg _
    rw [a, b, val_limbsOf, val_limbsOf]
    · cases fl <;> simp only [stored, ite_true, Bool.false_eq_true, ite_false] <;> omega
    · cases fl <;> simp only [stored, ite_true, Bool.false_eq_true, ite_false] <;> omega
    · simp only [stored]; omega
  have u : ∀ i < c.n, ∀ d ≤ 6, (limbsFrom 64 1 (12 * i + d) 6).val [] (f.eval F x) = (val 64 (sub (f.eval F x) (12 * i + d) 6) : Nat) :=
    fun i hi d hd => by rw [val_limbsFrom rfl _ _ _ _ _ (by unfold vbase; omega), one_mul]
  refine ⟨⟨nothing, ?_, nothing, nothing⟩, ?_⟩
  · intro e he
    simp only [rowsSide, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ⟨i, hi, he⟩ := he
    obtain ⟨t, fl, hr, -, a, b⟩ := key i hi
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr
    have e1 : (2 : Int) * offset + params384.p = 2 ^ 384 - 1 := by decide +kernel
    rcases he with rfl | rfl
    · have := u i hi 0 (by omega); simp only [rowsSide, Nat.add_zero] at this ⊢; omega
    · simp only [rowsSide, u i hi 6 le_rfl, b]; cases fl <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega
  · simp only [Side.res, Side.vals, rowsSide, Form.rows, List.map_flatMap]
    refine List.flatMap_congr fun i hi => ?_
    obtain ⟨t, fl, -, e, a, b⟩ := key i (List.mem_range.1 hi)
    rw [e]
    have u0 := u i (List.mem_range.1 hi) 0 (by omega)
    rw [Nat.add_zero] at u0
    simp only [List.map, u0, u i (List.mem_range.1 hi) 6 le_rfl, a, b]
    cases fl
    · rfl
    · have e : ((2 ^ 384 - 1 : ℕ) : ℤ) = 2 ^ 384 - 1 := by decide +kernel
      simp only [ite_true]
      rw [Int.cast_sub, ← e, Int.cast_natCast]

end NistP.Cores.P384Adx
