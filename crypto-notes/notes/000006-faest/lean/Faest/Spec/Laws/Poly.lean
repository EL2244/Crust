import Faest.Spec.GF
namespace Faest

/-- well-founded form of `clmul` -/
def cm (a b : Nat) : Nat :=
  if b = 0 then 0 else (if b % 2 = 1 then a else 0) ^^^ (cm a (b / 2) <<< 1)
termination_by b
decreasing_by omega

theorem cm_rec (a b : Nat) : cm a b = (if b % 2 = 1 then a else 0) ^^^ (cm a (b / 2) <<< 1) := by
  by_cases h : b = 0
  · subst h; rw [cm]; simp
  · rw [cm]; simp [h]

theorem cm_zero (a : Nat) : cm a 0 = 0 := by rw [cm]; simp

theorem cm_shl_left (a b : Nat) : cm (a <<< 1) b = cm a b <<< 1 := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases h : b = 0
    · subst h; simp [cm_zero]
    · rw [cm_rec, cm_rec a b, ih (b/2) (by omega), Nat.shiftLeft_xor_distrib]
      split <;> simp

theorem clmulAux_eq (f a b acc : Nat) (h : b < 2 ^ f) : clmulAux f a b acc = acc ^^^ cm a b := by
  induction f generalizing a b acc with
  | zero => have : b = 0 := by omega
            subst this; simp [clmulAux, cm_zero]
  | succ f ih =>
    have e : b >>> 1 = b / 2 := by rw [Nat.shiftRight_eq_div_pow]
    rw [clmulAux, e, ih _ _ _ (by omega), cm_rec a b, cm_shl_left]
    split <;> simp [Nat.xor_assoc]

theorem clmul_eq_cm (a b : Nat) : clmul a b = cm a b := by
  rw [clmul, clmulAux_eq _ _ _ _ Nat.lt_log2_self]; simp

theorem clmul_rec (a b : Nat) :
    clmul a b = (if b % 2 = 1 then a else 0) ^^^ (clmul a (b / 2) <<< 1) := by
  simp only [clmul_eq_cm]; exact cm_rec a b

@[simp] theorem clmul_zero (a : Nat) : clmul a 0 = 0 := by rw [clmul_eq_cm, cm_zero]

@[simp] theorem clmul_one (a : Nat) : clmul a 1 = a := by rw [clmul_rec]; simp

@[simp] theorem zero_clmul (b : Nat) : clmul 0 b = 0 := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases h : b = 0
    · subst h; simp
    · rw [clmul_rec, ih (b/2) (by omega)]; simp

theorem xor4 (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> cases d.testBit i <;> rfl

theorem clmul_xor_left (a a' b : Nat) : clmul (a ^^^ a') b = clmul a b ^^^ clmul a' b := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases h : b = 0
    · subst h; simp
    · rw [clmul_rec, clmul_rec a b, clmul_rec a' b, ih (b/2) (by omega), Nat.shiftLeft_xor_distrib, xor4]
      split <;> simp

theorem clmul_xor_right (a b b' : Nat) : clmul a (b ^^^ b') = clmul a b ^^^ clmul a b' := by
  induction b using Nat.strongRecOn generalizing b' with
  | _ b ih =>
    by_cases h : b = 0
    · subst h; simp
    · rw [clmul_rec, clmul_rec a b, clmul_rec a b', Nat.xor_div_two, ih (b/2) (by omega),
        Nat.shiftLeft_xor_distrib, xor4]
      congr 1
      have := @Nat.xor_mod_two_eq_one b b'
      by_cases h1 : b % 2 = 1 <;> by_cases h2 : b' % 2 = 1 <;> simp_all

theorem clmul_shl1_left (a b : Nat) : clmul (a <<< 1) b = clmul a b <<< 1 := by
  simp only [clmul_eq_cm]; exact cm_shl_left a b

theorem clmul_shl1_right (a b : Nat) : clmul a (b <<< 1) = clmul a b <<< 1 := by
  rw [clmul_rec, Nat.shiftLeft_eq b]
  have h1 : b * 2 ^ 1 % 2 = 0 := by omega
  have h2 : b * 2 ^ 1 / 2 = b := by omega
  simp [h1, h2]

theorem mod_xor_div (b : Nat) : b = (if b % 2 = 1 then 1 else 0) ^^^ ((b / 2) <<< 1) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => by_cases h : b % 2 = 1 <;> simp [h]
  | succ i =>
    have : (if b % 2 = 1 then 1 else 0 : Nat).testBit (i+1) = false := by
      split <;> simp [Nat.testBit_succ]
    simp [this, Nat.testBit_shiftLeft, Nat.testBit_succ b]

@[simp] theorem one_clmul (b : Nat) : clmul 1 b = b := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    by_cases h : b = 0
    · subst h; simp
    · rw [clmul_rec, ih (b/2) (by omega)]; exact (mod_xor_div b).symm

theorem clmul_comm (a b : Nat) : clmul a b = clmul b a := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    by_cases h : a = 0
    · subst h; simp
    · rw [clmul_rec b a, ← ih (a/2) (by omega), ← clmul_shl1_left]
      conv => lhs; rw [mod_xor_div a]
      rw [clmul_xor_left]; split <;> simp

theorem clmul_assoc (a b c : Nat) : clmul (clmul a b) c = clmul a (clmul b c) := by
  induction c using Nat.strongRecOn with
  | _ c ih =>
    by_cases h : c = 0
    · subst h; simp
    · rw [clmul_rec _ c, clmul_rec b c, ih (c/2) (by omega), clmul_xor_right, clmul_shl1_right]
      split <;> simp

theorem clmul_shiftLeft_right (a b k : Nat) : clmul a (b <<< k) = clmul a b <<< k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.shiftLeft_add, clmul_shl1_right, ih, ← Nat.shiftLeft_add]

theorem clmul_shiftLeft_left (a b k : Nat) : clmul (a <<< k) b = clmul a b <<< k := by
  rw [clmul_comm, clmul_shiftLeft_right, clmul_comm]

theorem clmul_two_pow (a k : Nat) : clmul a (2 ^ k) = a <<< k := by
  rw [← Nat.one_shiftLeft, clmul_shiftLeft_right, clmul_one]

theorem two_pow_clmul (a k : Nat) : clmul (2 ^ k) a = a <<< k := by
  rw [clmul_comm, clmul_two_pow]

/-! ## degrees -/

theorem log2_xor_of_lt {x y k : Nat} (hx : x < 2 ^ k) (hy : 2 ^ k ≤ y) (hy' : y < 2 ^ (k + 1)) :
    2 ^ k ≤ x ^^^ y ∧ x ^^^ y < 2 ^ (k + 1) := by
  constructor
  · apply Nat.ge_two_pow_of_testBit
    rw [Nat.testBit_xor, Nat.testBit_lt_two_pow hx, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hy hy']
    rfl
  · exact Nat.xor_lt_two_pow (by omega) hy'

theorem xor_lt_of_same_log {x y k : Nat} (hx : 2 ^ k ≤ x) (hx' : x < 2 ^ (k + 1)) (hy : 2 ^ k ≤ y)
    (hy' : y < 2 ^ (k + 1)) : x ^^^ y < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  by_cases h : i = k
  · subst h
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hx hx',
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hy hy']; rfl
  · have : 2 ^ (k+1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]; rfl

theorem clmul_bounds {a b i j : Nat} (ha : 2 ^ i ≤ a) (ha' : a < 2 ^ (i + 1)) (hb : 2 ^ j ≤ b)
    (hb' : b < 2 ^ (j + 1)) : 2 ^ (i + j) ≤ clmul a b ∧ clmul a b < 2 ^ (i + j + 1) := by
  induction j generalizing b with
  | zero => have : b = 1 := by omega
            subst this; simp; omega
  | succ j ih =>
    have := ih (b := b / 2) (by omega) (by omega)
    rw [clmul_rec]
    have hp : 2 ^ (i + 1) ≤ 2 ^ (i + (j + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have e1 : 2 ^ (i + (j + 1)) = 2 * 2 ^ (i + j) := by rw [← Nat.add_assoc, Nat.pow_succ]; omega
    have e2 : 2 ^ (i + (j + 1) + 1) = 2 * 2 ^ (i + j + 1) := by
      rw [← Nat.add_assoc, Nat.pow_succ]; omega
    apply log2_xor_of_lt
    · split
      · omega
      · exact Nat.two_pow_pos _
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega

theorem clmul_ne_zero {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : clmul a b ≠ 0 := by
  have := (clmul_bounds (Nat.log2_self_le ha) Nat.lt_log2_self (Nat.log2_self_le hb) Nat.lt_log2_self).1
  have := Nat.two_pow_pos (a.log2 + b.log2); omega

theorem log2_clmul {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : (clmul a b).log2 = a.log2 + b.log2 :=
  (Nat.log2_eq_iff (clmul_ne_zero ha hb)).2
    (clmul_bounds (Nat.log2_self_le ha) Nat.lt_log2_self (Nat.log2_self_le hb) Nat.lt_log2_self)

/-- degrees add: `deg a < i`, `deg b ≤ j` gives `deg (ab) < i + j` -/
theorem clmul_lt {a b i j : Nat} (ha : a < 2 ^ i) (hb : b < 2 ^ (j + 1)) : clmul a b < 2 ^ (i + j) := by
  by_cases h0 : a = 0
  · subst h0; simp [Nat.two_pow_pos]
  by_cases h1 : b = 0
  · subst h1; simp [Nat.two_pow_pos]
  rw [← Nat.log2_lt (clmul_ne_zero h0 h1), log2_clmul h0 h1]
  rw [← Nat.log2_lt h0] at ha; rw [← Nat.log2_lt h1] at hb; omega

/-! ## remainder -/

theorem pmodAux_spec (m : Nat) (hm : m ≠ 0) (f a : Nat) (h : a < 2 ^ f) :
    pmodAux f a m < 2 ^ m.log2 ∧ ∃ q, a = clmul q m ^^^ pmodAux f a m := by
  induction f generalizing a with
  | zero => have : a = 0 := by omega
            subst this; exact ⟨Nat.two_pow_pos _, 0, by simp [pmodAux]⟩
  | succ f ih =>
    rw [pmodAux]
    split
    · next hc =>
      refine ⟨?_, 0, by simp⟩
      by_cases h0 : a = 0
      · subst h0; exact Nat.two_pow_pos _
      · exact (Nat.log2_lt h0).1 (by omega)
    · next hc =>
      have h0 : a ≠ 0 := by omega
      have hl : m.log2 ≤ a.log2 := by omega
      have hb := clmul_bounds (Nat.le_refl (2 ^ (a.log2 - m.log2)))
        (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)) (Nat.log2_self_le hm) Nat.lt_log2_self
      rw [two_pow_clmul, Nat.sub_add_cancel hl] at hb
      have hx := xor_lt_of_same_log (Nat.log2_self_le h0) Nat.lt_log2_self hb.1 hb.2
      have : a.log2 < f + 1 := (Nat.log2_lt h0).2 h
      have hp : 2 ^ a.log2 ≤ 2 ^ f := Nat.pow_le_pow_right (by omega) (by omega)
      obtain ⟨h1, q, hq⟩ := ih _ (Nat.lt_of_lt_of_le hx hp)
      refine ⟨h1, q ^^^ 2 ^ (a.log2 - m.log2), ?_⟩
      rw [clmul_xor_left, two_pow_clmul, Nat.xor_assoc, Nat.xor_comm (m <<< _), ← Nat.xor_assoc, ← hq,
        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem pmod_lt {m : Nat} (hm : m ≠ 0) (a : Nat) : pmod a m < 2 ^ m.log2 :=
  (pmodAux_spec m hm _ a Nat.lt_log2_self).1

theorem pmod_spec {m : Nat} (hm : m ≠ 0) (a : Nat) : ∃ q, a = clmul q m ^^^ pmod a m :=
  (pmodAux_spec m hm _ a Nat.lt_log2_self).2

theorem xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    have : a ^^^ (a ^^^ b) = a := by rw [h]; simp
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this; exact this.symm
  · rintro rfl; simp

theorem eq_zero_of_clmul_lt {m q : Nat} (hm : m ≠ 0) (h : clmul q m < 2 ^ m.log2) : q = 0 := by
  apply Classical.byContradiction; intro hq
  have := (Nat.log2_lt (clmul_ne_zero hq hm)).2 h
  rw [log2_clmul hq hm] at this; omega

/-- congruence modulo `m` in F₂[x] -/
def Cong (m a b : Nat) : Prop := ∃ q, a ^^^ b = clmul q m

namespace Cong
variable {m a b c d : Nat}
theorem refl (m a : Nat) : Cong m a a := ⟨0, by simp⟩
theorem of_eq (h : a = b) : Cong m a b := h ▸ refl m a
theorem symm : Cong m a b → Cong m b a := fun ⟨q, h⟩ => ⟨q, by rw [Nat.xor_comm, h]⟩
theorem xor : Cong m a b → Cong m c d → Cong m (a ^^^ c) (b ^^^ d) :=
  fun ⟨q, h⟩ ⟨q', h'⟩ => ⟨q ^^^ q', by rw [xor4, h, h', clmul_xor_left]⟩
theorem trans : Cong m a b → Cong m b c → Cong m a c := fun ⟨q, h⟩ ⟨q', h'⟩ =>
  ⟨q ^^^ q', by rw [clmul_xor_left, ← h, ← h', Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_self, Nat.zero_xor]⟩
theorem mul_left (c : Nat) : Cong m a b → Cong m (clmul c a) (clmul c b) :=
  fun ⟨q, h⟩ => ⟨clmul c q, by rw [← clmul_xor_right, h, clmul_assoc]⟩
theorem mul_right (c : Nat) (h : Cong m a b) : Cong m (clmul a c) (clmul b c) := by
  rw [clmul_comm a, clmul_comm b]; exact h.mul_left c
theorem mul (h : Cong m a b) (h' : Cong m c d) : Cong m (clmul a c) (clmul b d) :=
  (h.mul_right c).trans (h'.mul_left b)
theorem shiftLeft (k : Nat) (h : Cong m a b) : Cong m (a <<< k) (b <<< k) := by
  rw [← clmul_two_pow, ← clmul_two_pow]; exact h.mul_right _
theorem mul_self (q m : Nat) : Cong m (clmul q m) 0 := ⟨q, by simp⟩
theorem of_dvd (k : Nat) : Cong (clmul k m) a b → Cong m a b :=
  fun ⟨q, h⟩ => ⟨clmul q k, by rw [h, clmul_assoc]⟩
theorem pmod (hm : m ≠ 0) (a : Nat) : Cong m (pmod a m) a := by
  obtain ⟨q, h⟩ := pmod_spec hm a
  refine ⟨q, ?_⟩
  conv => lhs; rhs; rw [h]
  rw [Nat.xor_comm (clmul q m), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem eq_of_lt (hm : m ≠ 0) (h : Cong m a b) (ha : a < 2 ^ m.log2) (hb : b < 2 ^ m.log2) : a = b := by
  obtain ⟨q, h⟩ := h
  have := eq_zero_of_clmul_lt hm (h ▸ Nat.xor_lt_two_pow ha hb)
  subst this; exact xor_eq_zero_iff.1 (by simpa using h)
theorem xor_zero_iff : Cong m (a ^^^ b) 0 ↔ Cong m a b := by simp [Cong]
end Cong

theorem pmod_unique {m a r : Nat} (hm : m ≠ 0) (h : Cong m a r) (hr : r < 2 ^ m.log2) : pmod a m = r :=
  ((Cong.pmod hm a).trans h).eq_of_lt hm (pmod_lt hm a) hr

theorem pmod_eq_iff_cong {m a b : Nat} (hm : m ≠ 0) : pmod a m = pmod b m ↔ Cong m a b :=
  ⟨fun h => (Cong.pmod hm a).symm.trans (h ▸ Cong.pmod hm b),
   fun h => pmod_unique hm (h.trans (Cong.pmod hm b).symm) (pmod_lt hm b)⟩

theorem pmod_of_lt {m a : Nat} (hm : m ≠ 0) (h : a < 2 ^ m.log2) : pmod a m = a :=
  pmod_unique hm (Cong.refl _ _) h

theorem pmod_xor {m : Nat} (hm : m ≠ 0) (a b : Nat) : pmod (a ^^^ b) m = pmod a m ^^^ pmod b m :=
  pmod_unique hm ((Cong.pmod hm a).xor (Cong.pmod hm b)).symm
    (Nat.xor_lt_two_pow (pmod_lt hm a) (pmod_lt hm b))

@[simp] theorem pmod_zero (m : Nat) : pmod 0 m = 0 := by simp [pmod, pmodAux]

theorem pmod_clmul_xor {m r : Nat} (hm : m ≠ 0) (q : Nat) (hr : r < 2 ^ m.log2) :
    pmod (clmul q m ^^^ r) m = r :=
  pmod_unique hm (by simpa using (Cong.mul_self q m).xor (Cong.refl m r)) hr

theorem pmod_eq_zero_iff {m a : Nat} (hm : m ≠ 0) : pmod a m = 0 ↔ Cong m a 0 := by
  rw [← pmod_eq_iff_cong hm, pmod_zero]

end Faest
