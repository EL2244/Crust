import Lang.ArraysMore
import Lang.LogicVal
/-! Upper bounds of expressions, as the tactics use them. -/
namespace Threshold.Lang
variable {x y a b c k : Nat}

/-- A mark that tells the tactics the names of variables and arrays. -/
def Names (_ : Head) : Prop := True
theorem Names.intro (h : Head) : Names h := trivial

theorem ub_lit (h : x = a) : x ≤ a := Nat.le_of_eq h
theorem ub_add (hx : x ≤ a) (hy : y ≤ b) (h : a + b = c) : x + y ≤ c := by omega
theorem ub_mul (hx : x ≤ a) (hy : y ≤ b) (h : a * b = c) : x * y ≤ c := h ▸ Nat.mul_le_mul hx hy
theorem ub_sub (hx : x ≤ a) (hy : y = b) (h : a - b = c) : x - y ≤ c := by omega
theorem ub_sub0 (hx : x ≤ a) : x - y ≤ a := by omega
theorem ub_div (hx : x ≤ a) (hy : y = b) (h : a / b = c) : x / y ≤ c := h ▸ hy ▸ Nat.div_le_div_right hx
theorem ub_div0 (hx : x ≤ a) : x / y ≤ a := Nat.le_trans (Nat.div_le_self _ _) hx
theorem ub_mod (hy : y = b) (h : b = c + 1) : x % y ≤ c := by
  have := Nat.mod_lt x (show 0 < y by omega); omega
theorem ub_mod0 (hx : x ≤ a) : x % y ≤ a := Nat.le_trans (Nat.mod_le _ _) hx
theorem ub_andL (hx : x ≤ a) : x &&& y ≤ a := Nat.le_trans Nat.and_le_left hx
theorem ub_andR (hy : y ≤ b) : x &&& y ≤ b := Nat.le_trans Nat.and_le_right hy
theorem ub_or (hx : x ≤ a) (hy : y ≤ b) (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : 2 ^ k - 1 = c) : x ||| y ≤ c := by
  have := Nat.or_lt_two_pow (x := x) (y := y) (n := k) (by omega) (by omega); omega
theorem ub_xor (hx : x ≤ a) (hy : y ≤ b) (ha : a < 2 ^ k) (hb : b < 2 ^ k) (h : 2 ^ k - 1 = c) : x ^^^ y ≤ c := by
  have := Nat.xor_lt_two_pow (x := x) (y := y) (n := k) (by omega) (by omega); omega
theorem ub_bit {p : Prop} [Decidable p] : bit p ≤ 1 := by unfold bit; split <;> omega
theorem ub_ite {p : Prop} [Decidable p] (hx : x ≤ a) (hy : y ≤ b) (ha : a ≤ c) (hb : b ≤ c) : (if p then x else y) ≤ c := by
  split <;> omega
theorem ub_pow (hy : y ≤ b) (h : 2 ^ b = c) : 2 ^ y ≤ c := h ▸ Nat.pow_le_pow_right (by decide) hy
theorem ub_rd {A : Vec} (h : Bnd A b) (hb : b = c + 1) : rd A x ≤ c := by have := h x; omega
theorem ub_lt (h : x < y) (hy : y ≤ b) (hb : b - 1 = c) : x ≤ c := by omega
theorem ub_le (h : x ≤ y) (hy : y ≤ b) : x ≤ b := by omega
theorem ub_eq (h : x = y) (hy : y ≤ b) : x ≤ b := by omega
theorem ub_enc {z : Int} (hy : y = b) (h : b = c + 1) : enc y z ≤ c := by
  have := enc_lt (L := y) (z := z) (by omega); omega
theorem ub_rotl {w : W} (hx : x ≤ a) (ha : a < w.lim) (h : w.lim - 1 = c) : rotl w x y ≤ c := by
  have h1 : x <<< y % w.lim < 2 ^ w.bits := by cases w <;> exact Nat.mod_lt _ (by decide)
  have h2 : x >>> (w.bits - y) < 2 ^ w.bits := by
    refine Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ?_
    cases w <;> exact Nat.lt_of_le_of_lt hx ha
  have := Nat.or_lt_two_pow h1 h2
  have h3 : w.lim = 2 ^ w.bits := by cases w <;> rfl
  unfold rotl; omega
theorem lt_of_ub (hx : x ≤ a) (hy : y = b) (h : a < b) : x < y := by omega
theorem le_of_ub (hx : x ≤ a) (hy : y = b) (h : a ≤ b) : x ≤ y := by omega
theorem pow_pos' : 0 < 2 ^ y := Nat.two_pow_pos y

theorem bnd_cast {A : Vec} (h : Bnd A x) (hx : x = b) : Bnd A b := hx ▸ h
theorem bnd_wr {A : Vec} {i : Nat} (h : Bnd A a) (hx : x ≤ b) (ha : a ≤ c) (hb : b < c) : Bnd (wr A i x) c :=
  (h.mono ha).wr (by omega)
theorem bnd_splice {A B : Vec} {o : Nat} (h : Bnd A a) (h' : Bnd B b) (ha : a ≤ c) (hb : b ≤ c) : Bnd (splice A o B) c :=
  (h.mono ha).splice (h'.mono hb)
theorem bnd_slice {A : Vec} {o n : Nat} (h : Bnd A a) : Bnd (slice A o n) a := h.slice
theorem bnd_zeros {n : Nat} : Bnd (zeros n) 1 := Bnd.zeros (by decide)
theorem bnd_goal {A : Vec} (h : Bnd A a) (hy : y = b) (ha : a ≤ b) : Bnd A y := hy ▸ h.mono ha
theorem sz_wr {A : Vec} {i n : Nat} (h : A.size = n) : (wr A i x).size = n := size_wr.trans h
theorem sz_splice {A B : Vec} {o n : Nat} (h : A.size = n) : (splice A o B).size = n := size_splice.trans h
theorem sz_slice {A : Vec} {o n m : Nat} (h : A.size = m) (h' : o + n ≤ m) : (slice A o n).size = n := size_slice (h ▸ h')
theorem cons_eq {A B : Vec} {l m : List Vec} (h : A = B) (h' : l = m) : A :: l = B :: m := by rw [h, h']
theorem splice_empty {A B : Vec} {o : Nat} (h : B.size = 0) : splice A o B = A := by simp [splice, h]

section
variable {A B : Vec} {i j v o p n m : Nat}
theorem thru_wr_eq (hn : A.size = n) (h : j = i ∧ i < n) : rd (wr A i v) j = v := by rw [h.1]; exact rd_wr_same (by omega)
theorem thru_wr_ne (h : j ≠ i) : rd (wr A i v) j = rd A j := rd_wr_ne h
theorem thru_out (hm : B.size = m) (h : j < o ∨ o + m ≤ j) : rd (splice A o B) j = rd A j := rd_splice_out (hm ▸ h)
theorem thru_in (hn : A.size = n) (hm : B.size = m) (h : j = o + k ∧ k < m ∧ j < n) : rd (splice A o B) j = rd B k := by
  rw [rd_splice_in (by omega) (by omega) (by omega)]; congr 1; omega
theorem thru_slice (h : j < n ∧ o + j = k) : rd (slice A o n) j = rd A k := by rw [rd_slice_lt h.1, h.2]
theorem cut_wr (h : i < o ∨ o + n ≤ i) : slice (wr A i v) o n = slice A o n := slice_wr_out h
theorem cut_out (hm : B.size = m) (h : o + n ≤ p ∨ p + m ≤ o) : slice (splice A p B) o n = slice A o n := slice_splice_out (hm ▸ h)
theorem cut_same (hn : A.size = j) (hm : B.size = m) (h : o = p ∧ n = m ∧ p + m ≤ j) : slice (splice A p B) o n = B := by
  rw [h.1, h.2.1]; exact slice_splice_same hm (by omega)
theorem cut_in (hn : A.size = j) (hm : B.size = m) (h : o = p + k ∧ k + n ≤ m ∧ p + m ≤ j) : slice (splice A p B) o n = slice B k n := by
  rw [slice_splice_in (by omega) (by omega) (by omega)]; congr 1; omega
theorem cut_slice (h : o + n ≤ m ∧ p + o = k) : slice (slice A p m) o n = slice A k n := by rw [slice_slice h.1, h.2]
theorem cut_zeros (h : o + n ≤ m) : slice (zeros m) o n = zeros n := slice_zeros h
theorem cut_all (hn : A.size = j) (h : o = 0 ∧ n = j) : slice A o n = A := by rw [h.1, h.2]; exact slice_all hn
theorem Reg.cast {vs : List Nat} {as : List Vec} {s : Slice} {r : Region} (h : Reg vs as s r A) (e : A = B) : Reg vs as s r B := e ▸ h
theorem bnd_eq (h : Bnd B a) (e : A = B) : Bnd A a := e ▸ h
theorem Is.size {f : Nat → Nat} (h : Is A n f) : A.size = n := h.1
theorem nth_nil {α : Type} {d : α} {m : Nat} : ([] : List α).getD m d = d := by simp
theorem nth_zero {α : Type} {u d : α} {l : List α} : (u :: l).getD 0 d = u := by simp
theorem nth_succ {α : Type} {u d z : α} {l : List α} {m : Nat} (hm : m = n + 1) (h : l.getD n d = z) : (u :: l).getD m d = z := by
  rw [hm, ← h]; simp
theorem sz_nth {l : List Vec} (hb : B.size = (l.getD j #[]).size) (h : l.getD j #[] = A) (hn : A.size = n) : B.size = n := by rw [hb, h, hn]
theorem splice_nth {l : List Vec} {C : Vec} (h : l.getD j #[] = A) (e : splice A o B = C) : splice (l.getD j #[]) o B = C := by rw [h, e]
theorem sz_empty : (#[] : Vec).size = 0 := rfl
end

end Threshold.Lang
