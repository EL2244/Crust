/-! Word-level lemmas, by hand. -/
namespace Word
theorem add_xor_and {w} (a b : BitVec w) : a + b = (a ^^^ b) + ((a &&& b) + (a &&& b)) := by
  have d (x y : BitVec w) (h : x &&& y = 0#w) := BitVec.add_eq_or_of_and_eq_zero x y h
  have ha : a = (a &&& ~~~b) + (a &&& b) := by
    rw [d]; ext i hi; simp; cases a[i] <;> cases b[i] <;> simp
    ext i hi; simp; cases a[i] <;> cases b[i] <;> simp
  have hb : b = (b &&& ~~~a) + (a &&& b) := by
    rw [d]; ext i hi; simp; cases a[i] <;> cases b[i] <;> simp
    ext i hi; simp; cases a[i] <;> cases b[i] <;> simp
  have hx : a ^^^ b = (a &&& ~~~b) + (b &&& ~~~a) := by
    rw [d]; ext i hi; simp; cases a[i] <;> cases b[i] <;> simp
    ext i hi; simp; cases a[i] <;> cases b[i] <;> simp
  rw [hx]; generalize a &&& b = u at *; generalize a &&& ~~~b = p at *; generalize b &&& ~~~a = q at *
  rw [ha, hb]; ac_rfl
def maj {w} (a b c : BitVec w) : BitVec w := ((a ^^^ c) &&& (b ^^^ c)) ^^^ c
theorem shl1 {w} (a : BitVec w) : a <<< 1 = a + a := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_two]
theorem csa {w} (a b c : BitVec w) : (a ^^^ b ^^^ c) + (maj a b c <<< 1) = a + b + c := by
  have h : maj a b c = ((a ^^^ b) &&& c) + (a &&& b) := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi; simp [maj]; cases a[i] <;> cases b[i] <;> cases c[i] <;> simp
    · ext i hi; simp; cases a[i] <;> cases b[i] <;> cases c[i] <;> simp
  have h2 := add_xor_and (a ^^^ b) c
  rw [shl1, h, add_xor_and a b]
  calc _ = ((a ^^^ b ^^^ c) + (((a ^^^ b) &&& c) + ((a ^^^ b) &&& c))) + ((a &&& b) + (a &&& b)) := by ac_rfl
    _ = _ := by rw [← h2]; ac_rfl
theorem maj_iff {w} (a b c m : BitVec w) : ((a ^^^ c) &&& (b ^^^ c) = m ^^^ c) ↔ m = maj a b c := by
  unfold maj; constructor
  · intro h; rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  · intro h; rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
/-- the carry recurrence characterises the carry chain -/
theorem carry_iff {w} (x y : BitVec w) (cin : Bool) (c : Nat → Bool) (n : Nat) :
    (c 0 = cin ∧ ∀ i, i < n → ((x.getLsbD i ^^ c i) && (y.getLsbD i ^^ c i)) = (c i ^^ c (i+1))) ↔
    ∀ i, i ≤ n → c i = BitVec.carry i x y cin := by
  constructor
  · rintro ⟨h0, h⟩ i hi
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      rw [BitVec.carry_succ, ← ih (by omega)]
      have := h i (by omega)
      revert this; cases x.getLsbD i <;> cases y.getLsbD i <;> cases c i <;> cases c (i+1) <;> simp
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
    rw [h (i+1) (by omega), BitVec.carry_succ, ← h i (by omega)]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases c i <;> simp
theorem L_bit : ∀ i, i < 32 → (0x7fffffff#32).getLsbD i = decide (i < 31) := by decide
theorem add_iff (s y o : BitVec 32) :
    (((o ^^^ y) &&& 0x7fffffff#32) &&& ((o ^^^ s) &&& 0x7fffffff#32) =
      ((s ^^^ y ^^^ o) &&& 0x7fffffff#32) ^^^ (s ^^^ y ^^^ o).rotateRight 1) ↔ o = s + y := by
  have key := carry_iff s y false (fun i => (s ^^^ y ^^^ o).getLsbD i) 31
  have rot : ∀ (c : BitVec 32) i, i < 32 → (c.rotateRight 1).getLsbD i = c.getLsbD ((1 + i) % 32) := by
    intro c i hi; rw [BitVec.getLsbD_rotateRight]
    by_cases h : i < 31
    · simp [h, Nat.mod_eq_of_lt (show 1 + i < 32 by omega)]
    · have : i = 31 := by omega
      subst this; simp
  rw [BitVec.eq_of_getLsbD_eq_iff, BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h i hi
    have := key.1 ⟨?_, ?_⟩ i (by omega)
    · rw [BitVec.getLsbD_add hi, ← this]; simp only [BitVec.getLsbD_xor]
      cases s.getLsbD i <;> cases y.getLsbD i <;> cases o.getLsbD i <;> simp
    · have := h 31 (by omega)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor (x := _ &&& _), rot _ 31 (by omega), L_bit 31 (by omega)] at this
      simpa using this.symm
    · intro i hi
      have := h i (by omega)
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor (x := _ &&& _), rot _ i (by omega), L_bit i (by omega), hi, Nat.mod_eq_of_lt (show i + 1 < 32 by omega), Nat.add_comm 1 i, decide_true, Bool.and_true] at this
      rw [← this]; simp only [BitVec.getLsbD_xor]
      cases s.getLsbD i <;> cases y.getLsbD i <;> cases o.getLsbD i <;> simp
  · intro h
    obtain ⟨k0, k1⟩ := key.2 (fun i hi => by
      have := h i (by omega); rw [BitVec.getLsbD_add (by omega)] at this
      simp only [BitVec.getLsbD_xor, this]
      cases s.getLsbD i <;> cases y.getLsbD i <;> simp)
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor (x := _ &&& _), rot _ i hi, L_bit i hi]
    by_cases h31 : i < 31
    · have := k1 i h31
      simp only [h31, Nat.mod_eq_of_lt (show i + 1 < 32 by omega), Nat.add_comm 1 i, decide_true, Bool.and_true]
      rw [← this]; simp only [BitVec.getLsbD_xor]
      cases s.getLsbD i <;> cases y.getLsbD i <;> cases o.getLsbD i <;> simp
    · have : i = 31 := by omega
      subst this; simpa using k0
end Word
