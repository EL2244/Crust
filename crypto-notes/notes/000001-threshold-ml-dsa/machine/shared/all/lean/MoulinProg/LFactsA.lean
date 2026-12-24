import MoulinProg.LDef
/-! Packed lists of numbers: what stands where. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Lean.Grind Classical

theorem length_le (n x : Nat) : (le n x).length = n := by simp [le, tab]
theorem le_bytes (n x : Nat) : IsBytes (le n x) := fun y hy => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy; exact Nat.mod_lt _ (by decide)
theorem getD_le {n x i : Nat} (t : Bytes) (h : i < n) : (le n x ++ t).getD i 0 = x / 256 ^ i % 256 := by
  simp [le, tab, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]
theorem num_le_le (x : Nat) (t : Bytes) {n m : Nat} (h : m ≤ n) : Num.le (le n x ++ t) 0 m = x % 256 ^ m := by
  induction m with
  | zero => simp [Num.le, Nat.mod_one]
  | succ m ih => rw [le_step, ih (by omega), Nat.zero_add, getD_le t (by omega), Nat.pow_succ, Nat.mod_mul, Nat.mul_comm]
theorem num_le_skip (x : Nat) (t : Bytes) (n o m : Nat) : Num.le (le n x ++ t) (n + o) m = Num.le t o m := by
  rw [← le_drop, List.drop_left' (length_le n x)]
theorem num_le_lt {b : Bytes} (h : IsBytes b) (o n : Nat) : Num.le b o n < 256 ^ n := by
  have := le_below (a := b.toArray) (o := o) (n := n) (Bnd.toArray (by decide) h); simpa using this
theorem le_num {b : Bytes} (h : IsBytes b) {n : Nat} (hn : n ≤ b.length) : le n (Num.le b 0 n) = b.take n := by
  apply List.ext_getElem (by simp [length_le]; omega)
  intro i h1 h2
  rw [length_le] at h1
  have e : Num.le b 0 n = Num.le b 0 i + (b.getD i 0 + Num.le b (i + 1) (n - i - 1) * 256) * 256 ^ i := by
    have a := le_split (b := b) (o := 0) (n := i) (m := n - i)
    have c := le_split (b := b) (o := 0 + i) (n := 1) (m := n - i - 1)
    rw [show i + (n - i) = n by omega] at a
    rw [show 1 + (n - i - 1) = n - i by omega] at c
    rw [a, c]; simp [Num.le]
  have l1 := num_le_lt h 0 i
  have l2 : b.getD i 0 < 256 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact h _ (List.getElem_mem _)
  simp only [le, tab, List.getElem_map, List.getElem_range, List.getElem_take]
  rw [e, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt l1, Nat.zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt l2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem encN_q (l : List Nat) : encN 8380417 l = l.flatMap (le 3) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => simp [encN]
    | cons b l => rw [encN, if_pos rfl, ih]; rfl
theorem encN_cons2 {p : Nat} (h : p ≠ 8380417) (a b : Nat) (l : List Nat) : encN p (a :: b :: l) = le 9 (a + 2 ^ 34 * b) ++ encN p l := by
  rw [encN, if_neg h]
theorem length_encN (p : Nat) : ∀ l : List Nat, (encN p l).length = lenZ p l.length
  | [] => by simp [encN, lenZ, lenP]
  | [a] => by simp only [encN, lenZ, lenP, length_le]; split <;> simp
  | a :: b :: l => by
    have i1 := length_encN p (b :: l)
    have i2 := length_encN p l
    rw [encN]; unfold lenZ lenP at *
    split <;> simp only [List.length_append, length_le, List.length_cons, *, if_true, if_false] at * <;> omega
theorem encN_bytes (p : Nat) : ∀ l : List Nat, IsBytes (encN p l)
  | [] => nofun
  | [a] => le_bytes _ _
  | a :: b :: l => by
    rw [encN]; split <;> intro x hx <;> rcases List.mem_append.1 hx with h | h
    · exact le_bytes _ _ x h
    · exact encN_bytes p (b :: l) x h
    · exact le_bytes _ _ x h
    · exact encN_bytes p l x h
theorem encN_append (p : Nat) (l' : List Nat) : ∀ l : List Nat, l.length % 2 = 0 → encN p (l ++ l') = encN p l ++ encN p l'
  | [], _ => by simp [encN]
  | [a], h => by simp at h
  | a :: b :: l, h => by
    by_cases e : p = 8380417
    · subst e; simp only [encN_q, List.flatMap_append]
    · rw [List.cons_append, List.cons_append, encN_cons2 e, encN_cons2 e, encN_append p l' l (by simp at h; omega), List.append_assoc]
theorem readQ : ∀ (l : List Nat) (i : Nat), i < l.length → Num.le (encN 8380417 l) (3 * i) 3 = l.getD i 0 % 256 ^ 3
  | a :: l, 0, _ => by rw [encN_q, List.flatMap_cons, num_le_le _ _ (Nat.le_refl _)]; rfl
  | a :: l, i + 1, h => by
    rw [encN_q, List.flatMap_cons, show 3 * (i + 1) = 3 + 3 * i by omega, num_le_skip, ← encN_q, readQ l i (by simpa using h)]; rfl
theorem readP {p : Nat} (hp : p ≠ 8380417) : ∀ (i : Nat) (l : List Nat) (m : Nat), 2 * i < l.length → m ≤ (if 2 * i + 1 < l.length then 9 else 5) →
    Num.le (encN p l) (9 * i) m = (l.getD (2 * i) 0 + 2 ^ 34 * l.getD (2 * i + 1) 0) % 256 ^ m
  | 0, [a], m, _, h => by
    have := num_le_le a [] (n := 5) (m := m) (by simpa using h)
    rw [List.append_nil] at this
    simp only [encN, if_neg hp]; simpa using this
  | 0, a :: b :: l, m, _, h => by rw [encN_cons2 hp, num_le_le _ _ (by simpa using h)]; rfl
  | i + 1, [a], _, h, _ => by simp at h
  | i + 1, a :: b :: l, m, h, h' => by
    rw [encN_cons2 hp, show 9 * (i + 1) = 9 + 9 * i by omega, num_le_skip, readP hp i l m (by simp at h; omega)
      (by simp only [List.length_cons] at h'; split <;> split at h' <;> omega)]; rfl
theorem split_bytes {b : Bytes} (h : IsBytes b) {n : Nat} (hn : n ≤ b.length) : b = le n (Num.le b 0 n) ++ b.drop n := by
  rw [le_num h hn, List.take_append_drop]
theorem drop_bytes {b : Bytes} (h : IsBytes b) (n : Nat) : IsBytes (b.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem ofQ : ∀ (l : List Nat) (b : Bytes), IsBytes b → b.length = 3 * l.length → (∀ i, i < l.length → Num.le b (3 * i) 3 = l.getD i 0) →
    b = encN 8380417 l
  | [], b, _, h, _ => List.eq_nil_of_length_eq_zero h
  | a :: l, b, hb, h, e => by
    have e0 := e 0 (by simp)
    have := ofQ l (b.drop 3) (drop_bytes hb _) (by simp at h ⊢; omega) fun i hi => by
      rw [le_drop, show 3 + 3 * i = 3 * (i + 1) by omega, e (i + 1) (by simpa using hi)]; rfl
    rw [encN_q, List.flatMap_cons, ← encN_q, ← this, show a = Num.le b 0 3 from e0.symm]
    exact split_bytes hb (by simp at h; omega)
theorem ofP {p : Nat} (hp : p ≠ 8380417) : ∀ (l : List Nat) (b : Bytes), IsBytes b → b.length = lenP l.length →
    (∀ i, 2 * i + 1 < l.length → Num.le b (9 * i) 9 = l.getD (2 * i) 0 + 2 ^ 34 * l.getD (2 * i + 1) 0) →
    (l.length % 2 = 1 → Num.le b (9 * (l.length / 2)) 5 = l.getD (l.length - 1) 0) → b = encN p l
  | [], b, _, h, _, _ => List.eq_nil_of_length_eq_zero h
  | [a], b, hb, h, _, e => by
    have e0 : Num.le b 0 5 = a := by simpa using e
    have h6 : b.length = 5 := by simpa [lenP] using h
    simp only [encN, if_neg hp]
    rw [← e0, le_num hb (by omega), List.take_of_length_le (by omega)]
  | a :: c :: l, b, hb, h, e, e' => by
    have e0 : Num.le b 0 9 = a + 2 ^ 34 * c := e 0 (by simp)
    simp only [lenP, List.length_cons] at h e e'
    have := ofP hp l (b.drop 9) (drop_bytes hb _) (by simp only [lenP, List.length_drop]; omega) (fun i hi => by
      rw [le_drop, show 9 + 9 * i = 9 * (i + 1) by omega, e (i + 1) (by omega)]; rfl) fun hl => by
      rw [le_drop, show 9 + 9 * (l.length / 2) = 9 * ((l.length + 1 + 1) / 2) by omega, e' (by omega),
        show l.length + 1 + 1 - 1 = l.length - 1 + 1 + 1 by omega]; rfl
    rw [encN_cons2 hp, ← this, ← e0]
    exact split_bytes hb (by omega)
end Threshold.JPf
