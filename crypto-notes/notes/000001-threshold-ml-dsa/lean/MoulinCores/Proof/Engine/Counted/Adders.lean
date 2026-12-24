import MoulinCores.Proof.Engine.Counted.Basic
import MoulinCores.Proof.Engine.CoreCircuit

/-! # One addition of a chain, as written sums and majority gates -/
noncomputable section
namespace MoulinCores.Run.Adders
open Common Finset Classical Circuits CoreGates
variable {V : Type} {x : V → Bit} {T : V → Prop} {n : ℕ}

/-- A word: one sum for each bit. -/
abbrev Wd (V : Type) := ℕ → Lin Unit V
def bits (x : V → Bit) (w : Wd V) (i : ℕ) : Bit := (w i).value () x
/-- The value of a word modulo `2^n`. -/
def val (x : V → Bit) (n : ℕ) (w : Wd V) : ZMod (2 ^ n) := (low (bits x w) n : ℕ)
def flip (w : Wd V) : Wd V := fun i => w i + .con 1
def shift (w : Wd V) : Wd V | 0 => 0 | i + 1 => w i
/-- A word with a factor of size at most 2. -/
def term (w : Wd V) (f : ℤ) : Wd V := if f = 0 then 0 else (if |f| = 1 then id else shift) (if f < 0 then flip w else w)
theorem val_zero : val x n 0 = 0 := by
  have : low (bits x (0 : Wd V)) n = 0 := sum_eq_zero fun i _ => by simp [bits]
  rw [val, this, Nat.cast_zero]
theorem val_flip (w : Wd V) : val x n (flip w) = -val x n w - 1 := by
  have := congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (low_flip (bits x w) n)
  rw [ZMod.natCast_self] at this
  push_cast at this
  have e : bits x (flip w) = fun i => bits x w i + 1 := funext fun i => by simp [bits, flip]
  rw [val, val, e]; linear_combination this
theorem val_shift (w : Wd V) : val x n (shift w) = 2 * val x n w := by
  have a (m) : low (bits x (shift w)) (m + 1) = 2 * low (bits x w) m := by
    induction m with
    | zero => rw [low_succ]; simp [Circuits.low, bits, shift]
    | succ m ih => rw [low_succ, ih, low_succ, pow_succ]; show _ + _ * (bits x w m).val = _; ring
  have := congrArg (Nat.cast : ℕ → ZMod (2 ^ n)) (a n)
  rw [low_succ] at this
  push_cast at this
  have z : (2 : ZMod (2 ^ n)) ^ n = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ n)
  rw [z, zero_mul, add_zero] at this
  exact this
theorem val_term (w : Wd V) {f : ℤ} (hf : |f| ≤ 2) : val x n (term w f) = f * val x n w + ((min f 0 : ℤ) : ZMod (2 ^ n)) := by
  obtain ⟨lo, hi⟩ := abs_le.1 hf
  interval_cases f <;> simp [term, val_zero, val_flip, val_shift] <;> ring
theorem term_ind {P : ℕ → Lin Unit V → Prop} {w : Wd V} (z : ∀ i, P i 0) (h : ∀ i, P i (w i) ∧ P i (flip w i)) (up : ∀ i l, P i l → P (i + 1) l)
    (f i) : P i (term w f i) := by
  have a (j) : P j ((if f < 0 then flip w else w) j) := by split_ifs; exacts [(h j).2, (h j).1]
  unfold term
  generalize (if f < 0 then flip w else w) = v at a
  split_ifs
  · exact z i
  · exact a i
  · cases i; exacts [z _, up _ _ (a _)]
theorem reads_term {w : Wd V} {i : ℕ} (h : ∀ j ≤ i, (w j).Reads T) (f) : (term w f i).Reads T :=
  term_ind (P := fun j l => j ≤ i → l.Reads T) (fun _ _ => Lin.reads_zero)
    (fun j => ⟨h j, fun hj => Lin.reads_add.2 ⟨h j hj, Lin.reads_con _⟩⟩) (fun _ _ a hj => a (Nat.le_of_succ_le hj)) f i le_rfl
theorem len_term {w : Wd V} {L : ℕ} (h : ∀ j, (w j).len ≤ L) (f i) : (term w f i).len ≤ L :=
  term_ind (P := fun _ l => l.len ≤ L) (fun _ => Nat.zero_le _) (fun j => ⟨h j, by simpa [flip] using h j⟩) (fun _ _ a => a) f i

variable (c : ℕ → Wd V) (ws : List (Wd V))
def termAt (t : ℕ × ℤ) : Wd V := term (ws.getD t.1 0) t.2
/-- The sum of the terms, where `c k` holds the carries of the adder that has `k + 2` terms left. -/
def sum : List (ℕ × ℤ) → Wd V
  | [] => 0
  | [t] => termAt ws t
  | t :: t' :: rest => fun i => termAt ws t i + sum (t' :: rest) i + c rest.length i
/-- The gate for the carry out of column `i` in adder `k`. -/
def gate (a : List (ℕ × ℤ)) (k i : ℕ) : Quad Unit V :=
  let s := a.drop (a.length - (k + 2)); .maj (termAt ws (s.headD 0) i) (sum c ws s.tail i) (c k i)
variable {c ws}
theorem val_sum (a : List (ℕ × ℤ)) (hf : ∀ t ∈ a, |t.2| ≤ 2) (h0 : ∀ k, bits x (c k) 0 = 0)
    (h : ∀ k < a.length - 1, ∀ i < n - 1, bits x (c k) (i + 1) = (gate c ws a k i).value () x) :
    ∀ s, s <:+ a → val x n (sum c ws s) = addUp (ws.map (val x n)) s := by
  have one (t) (ht : t ∈ a) : val x n (termAt ws t) = t.2 * (ws.map (val x n)).getD t.1 0 + ((min t.2 0 : ℤ) : ZMod (2 ^ n)) := by
    rw [termAt, val_term _ (hf t ht), ← val_zero (x := x), List.getD_map]
  intro s hs
  induction s with
  | nil => exact val_zero
  | cons t s ih =>
    have ht := hs.subset (List.mem_cons_self ..)
    have ih := ih ((List.suffix_cons t s).trans hs)
    cases s with
    | nil => rw [sum, one t ht]; simp [addUp]
    | cons t' rest =>
      have e : a.drop (a.length - (rest.length + 2)) = t :: t' :: rest := (List.suffix_iff_eq_drop.1 hs).symm
      have car (i) (hi : i < n) : bits x (c rest.length) i = carry (bits x (termAt ws t)) (bits x (sum c ws (t' :: rest))) i := by
        induction i with
        | zero => exact h0 _
        | succ i ih =>
          rw [h _ (by have := hs.length_le; simp only [List.length_cons] at this; omega) i (by omega), gate, e, Quad.value_maj, carry, ← ih (by omega)]
          rfl
      have : low (bits x (sum c ws (t :: t' :: rest))) n = low (plus (bits x (termAt ws t)) (bits x (sum c ws (t' :: rest)))) n :=
        low_congr fun i hi => by rw [plus, ← car i hi]; simp only [bits, sum, Lin.value_add]
      rw [val, this, low_plus, ZMod.natCast_mod, Nat.cast_add]
      exact (congrArg₂ (· + ·) (one t ht) ih).trans (by simp [addUp])
theorem reads_termAt {i : ℕ} (hw : ∀ w ∈ ws, ∀ j ≤ i, (w j).Reads T) (t) : (termAt ws t i).Reads T := reads_term (fun j hj => by
  by_cases h : t.1 < ws.length
  · rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem h) j hj
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; exact Lin.reads_zero) _
theorem reads_sum {i : ℕ} (hw : ∀ w ∈ ws, ∀ j ≤ i, (w j).Reads T) (hc : ∀ k, (c k i).Reads T) : ∀ s, (sum c ws s i).Reads T
  | [] => Lin.reads_zero
  | [t] => reads_termAt hw t
  | t :: t' :: rest => by simp only [sum, Lin.reads_add]; exact ⟨⟨reads_termAt hw t, reads_sum hw hc _⟩, hc _⟩
theorem reads_gate {i : ℕ} (hw : ∀ w ∈ ws, ∀ j ≤ i, (w j).Reads T) (hc : ∀ k, (c k i).Reads T) (a k) : (gate c ws a k i).Reads T :=
  Quad.reads_maj (reads_termAt hw _) (reads_sum hw hc _) (hc _)
/-- The bound on the size of a sum. -/
def weigh (L : List ℕ) (a : List (ℕ × ℤ)) : ℕ := (a.map fun t => L.getD t.1 0 + 1).sum
variable {L : List ℕ} (hw : ∀ j i, (ws.getD j 0 i).len ≤ L.getD j 0) (hc : ∀ k i, (c k i).len ≤ 1)
include hw hc
theorem len_sum (i) : ∀ s, (sum c ws s i).len ≤ weigh L s
  | [] => Nat.zero_le _
  | [t] => (len_term (hw t.1) _ _).trans (by simp [weigh])
  | t :: t' :: rest => by
    have a := len_term (hw t.1) t.2 i; have b := len_sum i (t' :: rest); have d := hc rest.length i
    simp only [sum, Lin.len_add, termAt, weigh, List.map_cons, List.sum_cons] at *
    omega
theorem small_gate (a : List (ℕ × ℤ)) {k} (hk : k < a.length - 1) (i) : (gate c ws a k i).Small 1 (weigh L a) := by
  have le : weigh L (a.drop (a.length - (k + 2))) ≤ weigh L a := ((List.drop_sublist _ _).map _).sum_le_sum fun _ _ => Nat.zero_le _
  unfold gate
  have ln : (a.drop (a.length - (k + 2))).length = k + 2 := by rw [List.length_drop]; omega
  generalize a.drop (a.length - (k + 2)) = s at le ln
  obtain _ | ⟨t, s⟩ := s
  · cases ln
  have a₁ := len_term (hw t.1) t.2 i; have a₂ := len_sum hw hc i s; have a₃ := hc k i
  simp only [weigh, List.map_cons, List.sum_cons] at le a₂
  exact Quad.small_maj le_rfl (by simp only [List.headD_cons, termAt, weigh]; omega) (by simp only [List.tail_cons, weigh]; omega)

end MoulinCores.Run.Adders
