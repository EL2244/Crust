import Lang.Arrays
/-! Rules for expressions and slices. -/
namespace Threshold.Lang
variable {vs : List Nat} {as : List Vec} {x y v n j L B k : Nat} {w : W} {A : Vec} {a b c e i : Expr}

theorem arr_of {a : Nat} : (St.of vs as).arr a = as.getD a #[] := by
  simp [St.of, St.arr, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
theorem var_of : (St.of vs as).var x = vs.getD x 0 := rd_toArray vs

theorem Val.lit : Val vs as (.lit n) n := rfl
theorem Val.var {x : Nat} (h : vs.getD x 0 = v) : Val vs as (.var x) v := by simp [Val, Expr.eval, St.of, St.var, rd, ← h, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
theorem Val.len {a : Nat} (ha : as.getD a #[] = A) (hn : A.size = n) : Val vs as (.len a) n := by simp only [Val, Expr.eval, arr_of, ha, hn]
theorem Val.get {a : Nat} (ha : as.getD a #[] = A) (hn : A.size = n) (hi : Val vs as i j) (hj : j < n) :
    Val vs as (.get a i) (rd A j) := by
  unfold Val at *; simp only [Expr.eval, hi, arr_of, ha, hn]; simp [given, hj]
theorem Val.tab {T : Table} (hn : T.data.size = n) (hi : Val vs as i j) (hj : j < n) : Val vs as (.tab T i) (rd T.data j) := by
  unfold Val at *; simp [Expr.eval, hi, hn, given, hj]
theorem Val.bin {op : Op} (ha : Val vs as a x) (hb : Val vs as b y) (h : op.eval w x y = some v) : Val vs as (.bin op w a b) v := by
  unfold Val at *; simp [Expr.eval, ha, hb, h]
theorem Val.sel (hc : Val vs as c v) (ha : Val vs as a x) (hb : Val vs as b y) (h : v ≤ 1) :
    Val vs as (.sel c a b) (if v = 1 then x else y) := by
  unfold Val at *; simp [Expr.eval, ha, hb, hc, given, h]
theorem Val.selBit {p : Prop} [Decidable p] (hc : Val vs as c (bit p)) (ha : Val vs as a x) (hb : Val vs as b y) :
    Val vs as (.sel c a b) (if p then x else y) := by
  have := Val.sel hc ha hb (by unfold bit; split <;> omega)
  by_cases hp : p <;> simpa [bit, hp] using this
theorem Val.low (hL : w.lim = L) (h : Val vs as e v) : Val vs as (.low w e) (v % L) := by
  unfold Val at *; simp [Expr.eval, h, hL]
theorem Val.fit (hL : w.lim = L) (h : Val vs as e v) (hv : v < L) : Val vs as (.fit w e) v := by
  unfold Val at *; simp [Expr.eval, h, hL, given, hv]
theorem Val.cast (h : Val vs as e v) (hv : v = x) : Val vs as e x := hv ▸ h

theorem op_add (hL : w.lim = L) (h : x + y < L) : Op.add.eval w x y = some (x + y) := by simp [Op.eval, given, hL, h]
theorem op_sub (h : y ≤ x) : Op.sub.eval w x y = some (x - y) := by simp [Op.eval, given, h]
theorem op_mul (hL : w.lim = L) (h : x * y < L) : Op.mul.eval w x y = some (x * y) := by simp [Op.eval, given, hL, h]
theorem op_shl (hL : w.lim = L) (hB : w.bits = B) (h1 : y < B) (h2 : x * 2 ^ y < L) : Op.shl.eval w x y = some (x * 2 ^ y) := by
  simp [Op.eval, given, hL, hB, h1, h2, Nat.shiftLeft_eq]
theorem op_shl_one (hB : w.bits = B) (h1 : y < B) : Op.shl.eval w 1 y = some (2 ^ y) := by
  have : 2 ^ y < w.lim := by
    have h : w.lim = 2 ^ w.bits := by cases w <;> rfl
    rw [h, hB]; exact Nat.pow_lt_pow_right (by omega) h1
  simp [Op.eval, given, hB, h1, this, Nat.shiftLeft_eq]
theorem op_wadd (hL : w.lim = L) : Op.wadd.eval w x y = some ((x + y) % L) := by simp [Op.eval, hL]
theorem op_wsub (hL : w.lim = L) : Op.wsub.eval w x y = some ((x + L - y) % L) := by simp [Op.eval, hL]
theorem op_wmul (hL : w.lim = L) : Op.wmul.eval w x y = some (x * y % L) := by simp [Op.eval, hL]
theorem op_wshl (hL : w.lim = L) (hB : w.bits = B) (h1 : y < B) : Op.wshl.eval w x y = some (x * 2 ^ y % L) := by
  simp [Op.eval, given, hL, hB, h1, Nat.shiftLeft_eq]
theorem op_mulhi (hL : w.lim = L) : Op.mulhi.eval w x y = some (x * y / L) := by simp [Op.eval, hL]
theorem op_and : Op.and.eval w x y = some (x &&& y) := rfl
theorem op_and_mask (h : y = 2 ^ k - 1) : Op.and.eval w x y = some (x % 2 ^ k) := by
  simp only [Op.eval, h, Nat.and_two_pow_sub_one_eq_mod]
theorem op_and_bit {p q : Prop} [Decidable p] [Decidable q] : Op.and.eval w (bit p) (bit q) = some (bit (p ∧ q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [Op.eval, bit, hp, hq]
theorem op_or : Op.or.eval w x y = some (x ||| y) := rfl
theorem op_or_bit {p q : Prop} [Decidable p] [Decidable q] : Op.or.eval w (bit p) (bit q) = some (bit (p ∨ q)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [Op.eval, bit, hp, hq]
theorem op_xor : Op.xor.eval w x y = some (x ^^^ y) := rfl
theorem op_xor_bit {p : Prop} [Decidable p] : Op.xor.eval w (bit p) 1 = some (bit (¬p)) := by
  by_cases hp : p <;> simp [Op.eval, bit, hp]
theorem op_shr (hB : w.bits = B) (h1 : y < B) : Op.shr.eval w x y = some (x / 2 ^ y) := by
  simp [Op.eval, given, hB, h1, Nat.shiftRight_eq_div_pow]
theorem op_rotl (hB : w.bits = B) (h1 : y < B) : Op.rotl.eval w x y = some (rotl w x y) := by
  subst hB; simp [Op.eval, given, h1, rotl]
theorem op_div (h : 0 < y) : Op.div.eval w x y = some (x / y) := by simp [Op.eval, given]; omega
theorem op_mod (h : 0 < y) : Op.mod.eval w x y = some (x % y) := by simp [Op.eval, given]; omega
theorem op_lt : Op.lt.eval w x y = some (bit (x < y)) := rfl
theorem op_le : Op.le.eval w x y = some (bit (x ≤ y)) := rfl
theorem op_eq : Op.eq.eval w x y = some (bit (x = y)) := rfl
theorem op_ne : Op.ne.eval w x y = some (bit (x ≠ y)) := rfl

theorem Reg.part {a o l : Nat} {off len : Expr} (ha : as.getD a #[] = A) (hn : A.size = n) (ho : Val vs as off o) (hl : Val vs as len l)
    (h : o + l ≤ n) : Reg vs as ⟨a, off, len⟩ ⟨a, o, l⟩ (slice A o l) :=
  ⟨rfl, ho, hl, by simp only [ha, hn]; exact h, by simp only [ha]⟩
theorem Reg.all {a : Nat} {off len : Expr} (ha : as.getD a #[] = A) (hn : A.size = n) (ho : Val vs as off 0) (hl : Val vs as len n) :
    Reg vs as ⟨a, off, len⟩ ⟨a, 0, n⟩ A :=
  ⟨rfl, ho, hl, by simp only [ha, hn]; omega, by simp only [ha]; exact slice_all hn⟩

end Threshold.Lang
