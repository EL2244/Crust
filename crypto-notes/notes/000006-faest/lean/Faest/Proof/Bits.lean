import Faest.Spec.Scheme
namespace Faest

/-! ## xorNat -/
@[simp] theorem xorNat_zero (f : Nat → Nat) : xorNat 0 f = 0 := rfl
theorem xorNat_succ (n : Nat) (f : Nat → Nat) : xorNat (n + 1) f = xorNat n f ^^^ f n := rfl

theorem xorNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    xorNat n f = xorNat n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorNat_succ, xorNat_succ, ih fun i hi => h i (by omega), h n (by omega)]

theorem xorNat_xor (n : Nat) (f g : Nat → Nat) :
    xorNat n (fun i => f i ^^^ g i) = xorNat n f ^^^ xorNat n g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [xorNat_succ, ih]; ac_rfl

theorem xorNat_lt {n k : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i < 2 ^ k) : xorNat n f < 2 ^ k := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih => exact Nat.xor_lt_two_pow (ih fun i hi => h i (by omega)) (h n (by omega))

theorem xorNat_eq_zero {n : Nat} {f : Nat → Nat} (h : ∀ i, i < n → f i = 0) : xorNat n f = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorNat_succ, ih fun i hi => h i (by omega), h n (by omega)]; rfl

/-- any map that is additive for xor commutes with `xorNat` -/
theorem map_xorNat (φ : Nat → Nat) (h0 : φ 0 = 0) (hx : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b)
    (n : Nat) (f : Nat → Nat) : φ (xorNat n f) = xorNat n fun i => φ (f i) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [xorNat_succ, xorNat_succ, hx, ih]

/-! ## parity sums -/
/-- XOR of `f 0, …, f (n-1)` over `Bool`. -/
def parity (n : Nat) (f : Nat → Bool) : Bool := Nat.rec false (fun j acc => acc ^^ f j) n
@[simp] theorem parity_zero (f : Nat → Bool) : parity 0 f = false := rfl
theorem parity_succ (n : Nat) (f : Nat → Bool) : parity (n + 1) f = (parity n f ^^ f n) := rfl

theorem parity_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = g i) :
    parity n f = parity n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity_succ, parity_succ, ih fun i hi => h i (by omega), h n (by omega)]

theorem parity_xor (n : Nat) (f g : Nat → Bool) :
    parity n (fun i => f i ^^ g i) = (parity n f ^^ parity n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [parity_succ, ih]
    cases parity n f <;> cases parity n g <;> cases f n <;> cases g n <;> rfl

theorem parity_false {n : Nat} {f : Nat → Bool} (h : ∀ i, i < n → f i = false) : parity n f = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity_succ, ih fun i hi => h i (by omega), h n (by omega)]; rfl

theorem parity_and_left (n : Nat) (b : Bool) (f : Nat → Bool) :
    parity n (fun i => b && f i) = (b && parity n f) := by
  cases b
  · exact parity_false fun _ _ => rfl
  · rfl

theorem parity_and_right (n : Nat) (b : Bool) (f : Nat → Bool) :
    parity n (fun i => f i && b) = (parity n f && b) := by
  rw [Bool.and_comm, ← parity_and_left]; exact parity_congr fun _ _ => Bool.and_comm _ _

theorem parity_single {n k : Nat} {f : Nat → Bool} (hk : k < n) (h : ∀ i, i < n → i ≠ k → f i = false) :
    parity n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [parity_succ]
    by_cases e : k = n
    · subst e; rw [parity_false fun i hi => h i (by omega) (by omega)]; simp
    · rw [ih (by omega) fun i hi => h i (by omega), h n (by omega) (by omega)]; simp

theorem parity_add (n m : Nat) (f : Nat → Bool) :
    parity (n + m) f = (parity n f ^^ parity m fun j => f (n + j)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, parity_succ, parity_succ, ih, Bool.xor_assoc]

theorem testBit_xorNat (n : Nat) (f : Nat → Nat) (b : Nat) :
    (xorNat n f).testBit b = parity n fun i => (f i).testBit b := by
  induction n with
  | zero => simp
  | succ n ih => rw [xorNat_succ, parity_succ, Nat.testBit_xor, ih]

/-! ## bvOfFn -/
theorem bv_ext {n : Nat} {a b : BitVec n} (h : ∀ i, i < n → a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq h

private theorem testBit_acc (n : Nat) (f : Nat → Bool) (j : Nat) :
    Nat.testBit (Nat.rec 0 (fun i acc => if f i then acc ||| (1 <<< i) else acc) n) j
      = (decide (j < n) && f j) := by
  induction n with
  | zero => show Nat.testBit 0 j = _; simp
  | succ n ih =>
    show Nat.testBit (if f n then _ ||| (1 <<< n) else _) j = _
    by_cases e : j = n
    · subst e
      cases hf : f j
      · simp only [Bool.false_eq_true, ite_false]; rw [ih]; simp
      · simp [Nat.one_shiftLeft]
    · have : decide (j < n + 1) = decide (j < n) := by simp; omega
      rw [this, ← ih]
      split
      · simp [Nat.one_shiftLeft, Ne.symm e]
      · rfl

@[simp] theorem getLsbD_bvOfFn (n : Nat) (f : Nat → Bool) (i : Nat) :
    (bvOfFn n f).getLsbD i = (decide (i < n) && f i) := by
  rw [bvOfFn, BitVec.getLsbD_ofNat, testBit_acc]; cases decide (i < n) <;> simp

@[simp] theorem getElem_bvOfFn (n : Nat) (f : Nat → Bool) (i : Nat) (h : i < n) :
    (bvOfFn n f)[i] = f i := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_bvOfFn]; simp [h]

theorem bvOfFn_congr {n : Nat} {f g : Nat → Bool} (h : ∀ i, i < n → f i = g i) :
    bvOfFn n f = bvOfFn n g := bv_ext fun i hi => by simp only [getLsbD_bvOfFn, h i hi]

theorem bvOfFn_inj {n : Nat} {f g : Nat → Bool} (h : bvOfFn n f = bvOfFn n g) (i : Nat) (hi : i < n) :
    f i = g i := by
  have := congrArg (·.getLsbD i) h; simpa only [getLsbD_bvOfFn, hi, decide_true, Bool.true_and] using this

theorem eq_bvOfFn {n : Nat} {x : BitVec n} {f : Nat → Bool} (h : ∀ i, i < n → x.getLsbD i = f i) :
    x = bvOfFn n f := bv_ext fun i hi => by simp only [getLsbD_bvOfFn, h i hi, hi, decide_true, Bool.true_and]

theorem bvOfFn_xor (n : Nat) (f g : Nat → Bool) :
    bvOfFn n (fun i => f i ^^ g i) = bvOfFn n f ^^^ bvOfFn n g :=
  bv_ext fun i hi => by simp only [getLsbD_bvOfFn, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]

theorem bvOfFn_and (n : Nat) (f g : Nat → Bool) :
    bvOfFn n (fun i => f i && g i) = bvOfFn n f &&& bvOfFn n g :=
  bv_ext fun i hi => by simp only [getLsbD_bvOfFn, BitVec.getLsbD_and, hi, decide_true, Bool.true_and]

/-! ## toBits, ofBits -/
@[simp] theorem toBits_length {n : Nat} (x : BitVec n) : (toBits x).length = n := by simp [toBits]

theorem toBits_getElem {n : Nat} (x : BitVec n) (i : Nat) (h : i < (toBits x).length) :
    (toBits x)[i] = x.getLsbD i := by simp only [toBits, List.getElem_map, List.getElem_range]

@[simp] theorem toBits_getD {n : Nat} (x : BitVec n) (i : Nat) : (toBits x).getD i false = x.getLsbD i := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h), toBits_getElem]; rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h),
      BitVec.getLsbD_of_ge _ _ (by omega)]; rfl

theorem toBits_injective {n : Nat} {a b : BitVec n} (h : toBits a = toBits b) : a = b :=
  bv_ext fun i _ => by rw [← toBits_getD, h, toBits_getD]

@[simp] theorem toBits_inj {n : Nat} {a b : BitVec n} : toBits a = toBits b ↔ a = b :=
  ⟨toBits_injective, fun h => h ▸ rfl⟩

theorem toBits_append_inj {n : Nat} {a b : BitVec n} {r s : List Bool}
    (h : toBits a ++ r = toBits b ++ s) : a = b ∧ r = s :=
  have := List.append_inj h (by simp); ⟨toBits_injective this.1, this.2⟩

theorem append_toBits_inj {n : Nat} {a b : BitVec n} {r s : List Bool}
    (h : r ++ toBits a = s ++ toBits b) : r = s ∧ a = b :=
  have := List.append_inj' h (by simp); ⟨this.1, toBits_injective this.2⟩

@[simp] theorem getLsbD_ofBits (n : Nat) (l : List Bool) (i : Nat) :
    (ofBits n l).getLsbD i = (decide (i < n) && l.getD i false) := by
  simp only [ofBits, getLsbD_bvOfFn]; simp

theorem ofBits_congr {n : Nat} {l l' : List Bool} (h : ∀ i, i < n → l.getD i false = l'.getD i false) :
    ofBits n l = ofBits n l' := bv_ext fun i hi => by simp only [getLsbD_ofBits, h i hi]

@[simp] theorem ofBits_toBits_append {n : Nat} (x : BitVec n) (r : List Bool) :
    ofBits n (toBits x ++ r) = x := bv_ext fun i hi => by
  rw [getLsbD_ofBits, ← toBits_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hi)]; simp [hi]

@[simp] theorem ofBits_toBits {n : Nat} (x : BitVec n) : ofBits n (toBits x) = x := by
  simpa using ofBits_toBits_append x []

theorem ofBits_take (n : Nat) (l : List Bool) {m : Nat} (h : n ≤ m) : ofBits n (l.take m) = ofBits n l :=
  ofBits_congr fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; rw [ite_eq_left (by omega)]

theorem ofBits_drop_append {n : Nat} (p : List Bool) (x : BitVec n) (r : List Bool) {k : Nat}
    (hk : p.length = k) : ofBits n ((p ++ toBits x ++ r).drop k) = x := by
  subst hk; rw [List.append_assoc, List.drop_left, ofBits_toBits_append]

theorem drop_toBits_append {n : Nat} (x : BitVec n) (r : List Bool) : (toBits x ++ r).drop n = r :=
  List.drop_left' (by simp)

theorem toBits_ofBits {n : Nat} {l : List Bool} (h : l.length = n) : toBits (ofBits n l) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  rw [toBits_getElem, getLsbD_ofBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  simp [h ▸ h2]

theorem toBits_ofBits_take {n : Nat} {l : List Bool} (h : n ≤ l.length) :
    toBits (ofBits n l) = l.take n := by
  rw [← ofBits_take n l (Nat.le_refl n), toBits_ofBits (by simp; omega)]

/-! ## bitsL, bitsK -/
@[simp] theorem bitsL_nil {n : Nat} : bitsL ([] : List (BitVec n)) = [] := rfl
theorem bitsL_cons {n : Nat} (a : BitVec n) (l : List (BitVec n)) : bitsL (a :: l) = toBits a ++ bitsL l := rfl
theorem bitsK_eq_bitsL {n : Nat} (l : List (GF n)) : bitsK l = bitsL (l.map (·.val)) := by
  simp [bitsK, bitsL, List.flatMap_map]
theorem bitsK_cons {n : Nat} (a : GF n) (l : List (GF n)) : bitsK (a :: l) = toBits a.val ++ bitsK l := rfl

@[simp] theorem bitsL_length {n : Nat} (l : List (BitVec n)) : (bitsL l).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => rw [bitsL_cons, List.length_append, ih, toBits_length, List.length_cons, Nat.succ_mul]; omega

@[simp] theorem bitsK_length {n : Nat} (l : List (GF n)) : (bitsK l).length = l.length * n := by
  rw [bitsK_eq_bitsL, bitsL_length, List.length_map]

theorem bitsL_append_inj {n : Nat} {l l' : List (BitVec n)} {r s : List Bool} (hl : l.length = l'.length)
    (h : bitsL l ++ r = bitsL l' ++ s) : l = l' ∧ r = s := by
  induction l generalizing l' with
  | nil => cases l' with
    | nil => exact ⟨rfl, h⟩
    | cons => cases hl
  | cons a l ih => cases l' with
    | nil => cases hl
    | cons b l' =>
      rw [bitsL_cons, bitsL_cons, List.append_assoc, List.append_assoc] at h
      have h1 := toBits_append_inj h
      have h2 := ih (by simpa using hl) h1.2
      exact ⟨by rw [h1.1, h2.1], h2.2⟩

theorem bitsL_inj {n : Nat} {l l' : List (BitVec n)} (hl : l.length = l'.length)
    (h : bitsL l = bitsL l') : l = l' :=
  (bitsL_append_inj (r := []) (s := []) hl (by simpa using h)).1

theorem map_val_inj {n : Nat} {l l' : List (GF n)} (h : l.map (·.val) = l'.map (·.val)) : l = l' :=
  (List.map_inj_right fun a b hab => by cases a; cases b; cases hab; rfl).1 h

theorem bitsK_append_inj {n : Nat} {l l' : List (GF n)} {r s : List Bool} (hl : l.length = l'.length)
    (h : bitsK l ++ r = bitsK l' ++ s) : l = l' ∧ r = s := by
  rw [bitsK_eq_bitsL, bitsK_eq_bitsL] at h
  have := bitsL_append_inj (by simpa using hl) h
  exact ⟨map_val_inj this.1, this.2⟩

theorem bitsK_inj {n : Nat} {l l' : List (GF n)} (hl : l.length = l'.length)
    (h : bitsK l = bitsK l') : l = l' :=
  (bitsK_append_inj (r := []) (s := []) hl (by simpa using h)).1

theorem bitsL_vec_append_inj {n m : Nat} {v v' : Vector (BitVec n) m} {r s : List Bool}
    (h : bitsL v.toList ++ r = bitsL v'.toList ++ s) : v = v' ∧ r = s :=
  have := bitsL_append_inj (by simp) h; ⟨Vector.toList_inj.1 this.1, this.2⟩

theorem bitsK_vec_append_inj {n m : Nat} {v v' : Vector (GF n) m} {r s : List Bool}
    (h : bitsK v.toList ++ r = bitsK v'.toList ++ s) : v = v' ∧ r = s :=
  have := bitsK_append_inj (by simp) h; ⟨Vector.toList_inj.1 this.1, this.2⟩

end Faest
