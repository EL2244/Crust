import NistP.Models.Vartime.Signs

/-!
# Sums of teeth that cannot vanish

Whatever the signs are, a sum of teeth is not zero if one tooth is lower than all others, and it is not larger than the sum
of the weights.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime
open NistP.Sched

/-- Neither equal nor opposite. -/
def Unlike {A : Type} [Neg A] (X Y : A) : Prop := X ≠ Y ∧ X ≠ -Y

theorem Unlike.of {A : Type} [AddCommGroup A] {X Y : A} (h₁ : X - Y ≠ 0) (h₂ : X + Y ≠ 0) : Unlike X Y :=
  ⟨sub_ne_zero.1 h₁, fun e => h₂ (by rw [e, neg_add_cancel])⟩

theorem Unlike.map {A B : Type} [AddCommGroup A] [AddCommGroup B] {f : A →+ B} (hf : ∀ {P}, f P = 0 ↔ P = 0) {X Y : A}
    (h : Unlike X Y) : Unlike (f X) (f Y) :=
  ⟨fun e => h.1 (sub_eq_zero.1 (hf.1 (by rw [map_sub, e, sub_self]))),
    fun e => h.2 (eq_neg_of_add_eq_zero_left (hf.1 (by rw [map_add, e, neg_add_cancel])))⟩

def weight (l : List Tooth) : ℕ := (l.map fun t => 2 ^ t.2).sum

/-- The teeth of `2 ^ w` times the sum. -/
def shift (w : ℕ) (l : List Tooth) : List Tooth := l.map fun t => (t.1, t.2 + w)

theorem val_cons (x : ℕ) (t : Tooth) (l : List Tooth) : val x (t :: l) = sg x t.1 * 2 ^ t.2 + val x l := by simp [val]

theorem val_shift (x w : ℕ) (l : List Tooth) : val x (shift w l) = 2 ^ w * val x l := by
  induction l with
  | nil => simp [val, shift]
  | cons t l ih => rw [shift, List.map_cons, val_cons, ← shift, ih, val_cons]; ring

theorem val_xor_off (x m : ℕ) {l : List Tooth} (h : l.all (!m.testBit ·.1) = true) : val (x ^^^ m) l = val x l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [val_cons, val_cons, ih h.2, sg, sg, Nat.testBit_xor, h.1, Bool.xor_false]

theorem val_xor_on (x m : ℕ) {l : List Tooth} (h : l.all (m.testBit ·.1) = true) : val (x ^^^ m) l = -val x l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [val_cons, val_cons, ih h.2, sg, sg, Nat.testBit_xor, h.1]
    cases x.testBit t.1 <;> simp <;> ring

theorem abs_val_le (x : ℕ) (l : List Tooth) : |val x l| ≤ weight l := by
  induction l with
  | nil => simp [val, weight]
  | cons t l ih =>
    have : |sg x t.1 * 2 ^ t.2| = 2 ^ t.2 := by unfold sg; split <;> simp
    rw [val_cons, weight, List.map_cons, List.sum_cons, ← weight]
    push_cast
    exact (abs_add_le _ _).trans (by rw [this]; gcongr)

theorem val_parity (x e : ℕ) (l : List Tooth) (h : l.all (e ≤ ·.2) = true) :
    ∃ m : ℤ, val x l = 2 ^ e * (2 * m + l.countP (·.2 == e)) := by
  induction l with
  | nil => exact ⟨0, by simp [val]⟩
  | cons t l ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨m, hm⟩ := ih h.2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h.1
    rw [val_cons, hm, List.countP_cons, hd]
    cases d with
    | zero => unfold sg; split; exacts [⟨m, by simp; ring⟩, ⟨m - 1, by simp; ring⟩]
    | succ d => exact ⟨m + sg x t.1 * 2 ^ d, by simp; ring⟩

/-- One tooth of the two lists is lower than all others, and the weights add up to less than `n`. -/
def safe (X Y : List Tooth) : Bool :=
  let e := ((X ++ Y).map (·.2)).foldr min 384
  X.all (e ≤ ·.2) && Y.all (e ≤ ·.2) && X.countP (·.2 == e) + Y.countP (·.2 == e) == 1 && weight X + weight Y < params384.n

theorem safe_not_dvd {X Y : List Tooth} (h : safe X Y = true) (x y : ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ¬ (P384.n : ℤ) ∣ val x X + s * val y Y := by
  simp only [safe, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  generalize ((X ++ Y).map (·.2)).foldr min 384 = e at h
  obtain ⟨⟨⟨hX, hY⟩, hc⟩, hw⟩ := h
  obtain ⟨m, hm⟩ := val_parity x e X hX
  obtain ⟨m', hm'⟩ := val_parity y e Y hY
  have bX := abs_val_le x X
  have bY := abs_val_le y Y
  have hw' : (weight X : ℤ) + weight Y < (params384.n : ℤ) := by exact_mod_cast hw
  intro hd
  have z := Int.eq_zero_of_abs_lt_dvd hd (show _ < (params384.n : ℤ) by
    rcases hs with rfl | rfl <;> refine (abs_add_le _ _).trans_lt ?_ <;> simp only [one_mul, neg_mul, abs_neg] <;> omega)
  rw [hm, hm', mul_left_comm, ← mul_add, mul_eq_zero] at z
  rcases z with z | z
  · exact absurd z (by positivity)
  · rcases hs with rfl | rfl <;> omega

/-- The check refuses two lowest teeth, no tooth at all, and weights that reach `n`. -/
example : safe [(0, 0)] [(1, 0)] = false ∧ safe [] [] = false ∧ safe (places 384) [] = false ∧
    safe (places 383) [] = true := by decide +kernel

theorem sgn_cases (s : Bool) : sgn s = 1 ∨ sgn s = -1 := by cases s <;> simp [sgn]

theorem not_dvd_sgn {n v : ℤ} (s : Bool) (h : ¬ n ∣ v) : ¬ n ∣ sgn s * v := by cases s <;> simpa [sgn] using h

/-- Two such sums times one finite point are unlike. -/
theorem unlike_same {Q A B : P384.Point} (hQ : Q ≠ 0) {X Y : List Tooth} (h : safe X Y = true) (x : ℕ) (s : Bool)
    (hA : A = sgn s • val x X • Q) (hB : B = sgn s • val x Y • Q) : Unlike A B := by
  have k : ∀ t : ℤ, t = 1 ∨ t = -1 → (sgn s * (val x X + t * val x Y)) • Q ≠ 0 := fun t ht e =>
    not_dvd_sgn s (safe_not_dvd h x x ht) ((P384.zsmul_eq_zero_iff hQ _).1 e)
  subst hA hB
  exact .of (fun e => k (-1) (.inr rfl) (by rw [← e]; module)) fun e => k 1 (.inl rfl) (by rw [← e]; module)

/-- Columns of eight places: what Horner's rule has gathered before the last `j` columns is the upper part of the whole. -/
theorem gathered_near {col : ℕ → List Tooth} (h : ∀ c < 24, weight (col c) ≤ 255) (x : ℕ) : ∀ j ≤ 23,
    |val x (gathered 8 24 col 23) - 2 ^ (8 * j) * val x (gathered 8 24 col (23 - j))| ≤ 2 ^ (8 * j) - 1
  | 0, _ => by simp
  | j + 1, hj => by
    have ih := gathered_near h x j (by omega)
    have b : |val x (col j)| ≤ 255 := (abs_val_le x _).trans (by exact_mod_cast h j (by omega))
    rw [show 23 - j = 23 - (j + 1) + 1 by omega, val_gathered x 8 24 col (23 - (j + 1)), show 24 - 2 - (23 - (j + 1)) = j by omega] at ih
    have p : (0 : ℤ) < 2 ^ (8 * j) := by positivity
    rw [show 8 * (j + 1) = 8 * j + 8 by ring, pow_add]
    generalize (2 : ℤ) ^ (8 * j) = q at *
    rw [abs_le] at *
    constructor <;> nlinarith [ih.1, ih.2, b.1, b.2]

end NistP.Models.Vartime
