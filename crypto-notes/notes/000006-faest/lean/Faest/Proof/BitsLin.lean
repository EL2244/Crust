import Faest.Proof.Bits
namespace Faest

/-! ## xor-sums of bit vectors -/
def bvSum {m : Nat} (n : Nat) (f : Nat → BitVec m) : BitVec m := Nat.rec 0 (fun j acc => acc ^^^ f j) n
variable {m n : Nat}
@[simp] theorem bvSum_zero (f : Nat → BitVec m) : bvSum 0 f = 0 := rfl
theorem bvSum_succ (n : Nat) (f : Nat → BitVec m) : bvSum (n + 1) f = bvSum n f ^^^ f n := rfl

theorem getLsbD_bvSum (n : Nat) (f : Nat → BitVec m) (i : Nat) :
    (bvSum n f).getLsbD i = parity n fun j => (f j).getLsbD i := by
  induction n with
  | zero => simp
  | succ n ih => rw [bvSum_succ, parity_succ, BitVec.getLsbD_xor, ih]

theorem bvSum_congr {f g : Nat → BitVec m} (h : ∀ i, i < n → f i = g i) : bvSum n f = bvSum n g :=
  bv_ext fun i _ => by rw [getLsbD_bvSum, getLsbD_bvSum]; exact parity_congr fun j hj => by rw [h j hj]

theorem bvSum_xor (n : Nat) (f g : Nat → BitVec m) :
    bvSum n (fun i => f i ^^^ g i) = bvSum n f ^^^ bvSum n g :=
  bv_ext fun i _ => by simp only [getLsbD_bvSum, BitVec.getLsbD_xor, parity_xor]

theorem bvSum_eq_zero {f : Nat → BitVec m} (h : ∀ i, i < n → f i = 0) : bvSum n f = 0 :=
  bv_ext fun i _ => by
    rw [getLsbD_bvSum, parity_false fun j hj => by rw [h j hj]; simp]; simp

theorem bvSum_single {k : Nat} {f : Nat → BitVec m} (hk : k < n) (h : ∀ i, i < n → i ≠ k → f i = 0) :
    bvSum n f = f k :=
  bv_ext fun i _ => by
    rw [getLsbD_bvSum, parity_single hk fun j hj hjk => by rw [h j hj hjk]; simp]

theorem bvSum_add (n k : Nat) (f : Nat → BitVec m) :
    bvSum (n + k) f = bvSum n f ^^^ bvSum k fun j => f (n + j) :=
  bv_ext fun i _ => by simp only [getLsbD_bvSum, BitVec.getLsbD_xor]; exact parity_add _ _ _

/-- isolate one summand -/
theorem bvSum_split {k : Nat} (hk : k < n) (f : Nat → BitVec m) :
    bvSum n f = f k ^^^ bvSum n fun j => if j = k then 0 else f j := by
  have : f k = bvSum n fun j => if j = k then f k else 0 := by
    rw [bvSum_single hk fun i _ h => ite_eq_right h]; simp
  rw [this, ← bvSum_xor]
  exact bvSum_congr fun i _ => by
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left h, h]; simp
    · rw [ite_eq_right h, ite_eq_right h]; simp

theorem map_bvSum {m' : Nat} (φ : BitVec m → BitVec m') (h0 : φ 0 = 0)
    (hx : ∀ a b, φ (a ^^^ b) = φ a ^^^ φ b) (n : Nat) (f : Nat → BitVec m) :
    φ (bvSum n f) = bvSum n fun i => φ (f i) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [bvSum_succ, bvSum_succ, hx, ih]

theorem bvSum_ite (n : Nat) (b : Nat → Bool) (u : BitVec m) :
    bvSum n (fun j => if b j then u else 0) = if parity n b then u else 0 :=
  bv_ext fun i _ => by
    rw [getLsbD_bvSum, parity_congr (g := fun j => b j && u.getLsbD i) fun j _ => by
      cases b j <;> simp, parity_and_right]
    cases parity n b <;> simp

theorem toNat_bvSum (n : Nat) (f : Nat → BitVec m) : (bvSum n f).toNat = xorNat n fun j => (f j).toNat := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bvSum_succ, xorNat_succ, BitVec.toNat_xor, ih]

/-! ## dot -/
theorem dot_eq_parity (a b : BitVec n) : dot a b = parity n fun j => a.getLsbD j && b.getLsbD j := rfl
theorem dot_comm (a b : BitVec n) : dot a b = dot b a := parity_congr fun _ _ => Bool.and_comm _ _
theorem dot_xor_left (a a' b : BitVec n) : dot (a ^^^ a') b = (dot a b ^^ dot a' b) := by
  simp only [dot_eq_parity, ← parity_xor, BitVec.getLsbD_xor, Bool.and_xor_distrib_right]
theorem dot_xor_right (a b b' : BitVec n) : dot a (b ^^^ b') = (dot a b ^^ dot a b') := by
  simp only [dot_eq_parity, ← parity_xor, BitVec.getLsbD_xor, Bool.and_xor_distrib_left]
@[simp] theorem zero_dot (a : BitVec n) : dot 0#n a = false := parity_false fun _ _ => by simp

/-! ## matVec -/
theorem matVec_eq_bvSum (cols : Vector (BitVec m) n) (z : BitVec n) :
    matVec cols z = bvSum n fun j => if z.getLsbD j then cols.getD j 0 else 0 := by
  have : ∀ k, (Nat.rec 0 (fun j acc => if z.getLsbD j then acc ^^^ cols.getD j 0 else acc) k : BitVec m)
      = bvSum k fun j => if z.getLsbD j then cols.getD j 0 else 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [bvSum_succ, ← ih]
      show (if _ then _ else _) = _
      split <;> simp
  exact this n

theorem getLsbD_matVec (cols : Vector (BitVec m) n) (z : BitVec n) (i : Nat) :
    (matVec cols z).getLsbD i = parity n fun j => z.getLsbD j && (cols.getD j 0).getLsbD i := by
  rw [matVec_eq_bvSum, getLsbD_bvSum]
  exact parity_congr fun j _ => by cases z.getLsbD j <;> simp

theorem getLsbD_matVec_dot (cols : Vector (BitVec m) n) (z : BitVec n) (i : Nat) :
    (matVec cols z).getLsbD i = dot z (bvOfFn n fun j => (cols.getD j 0).getLsbD i) := by
  rw [getLsbD_matVec]; exact parity_congr fun j hj => by rw [getLsbD_bvOfFn]; simp [hj]

theorem matVec_xor (cols : Vector (BitVec m) n) (z z' : BitVec n) :
    matVec cols (z ^^^ z') = matVec cols z ^^^ matVec cols z' :=
  bv_ext fun i _ => by simp only [getLsbD_matVec_dot, BitVec.getLsbD_xor, dot_xor_left]

@[simp] theorem matVec_zero (cols : Vector (BitVec m) n) : matVec cols 0#n = 0#m :=
  bv_ext fun i _ => by rw [getLsbD_matVec_dot]; simp

theorem matVec_single (cols : Vector (BitVec m) n) {z : BitVec n} {k : Nat} (hk : k < n)
    (h : ∀ j, j < n → z.getLsbD j = decide (j = k)) : matVec cols z = cols.getD k 0 := by
  rw [matVec_eq_bvSum, bvSum_single hk fun i hi hik => by rw [h i hi]; simp [hik], h k hk]; simp

theorem matVec_twoPow (cols : Vector (BitVec m) n) {k : Nat} (hk : k < n) :
    matVec cols (BitVec.twoPow n k) = cols.getD k 0 :=
  matVec_single cols hk fun j _ => by rw [BitVec.getLsbD_twoPow]; simp [hk, eq_comm]

/-- `c = a + u δᵀ` -/
theorem matVec_add_rankOne {a c : Vector (BitVec m) n} {δ : BitVec n} {u : BitVec m}
    (h : ∀ j, j < n → c.getD j 0 = a.getD j 0 ^^^ if δ.getLsbD j then u else 0) (z : BitVec n) :
    matVec c z = matVec a z ^^^ if dot z δ then u else 0 := by
  rw [matVec_eq_bvSum, matVec_eq_bvSum, dot_eq_parity, ← bvSum_ite, ← bvSum_xor]
  exact bvSum_congr fun j hj => by rw [h j hj]; cases z.getLsbD j <;> simp

/-- every vector is the sum of its basis components -/
theorem eq_bvSum_twoPow (z : BitVec n) :
    z = bvSum n fun j => if z.getLsbD j then BitVec.twoPow n j else 0 :=
  bv_ext fun i hi => by
    rw [getLsbD_bvSum, parity_single hi fun j _ hj => by
      split
      · rw [BitVec.getLsbD_twoPow]; simp [hj]
      · simp]
    cases z.getLsbD i <;> simp [hi]

/-! ## width changes -/
theorem setWidth_xor' (k : Nat) (a b : BitVec n) :
    (a ^^^ b).setWidth k = a.setWidth k ^^^ b.setWidth k := BitVec.setWidth_xor
theorem extractLsb'_xor' (s k : Nat) (a b : BitVec n) :
    (a ^^^ b).extractLsb' s k = a.extractLsb' s k ^^^ b.extractLsb' s k :=
  bv_ext fun i hi => by simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
theorem setWidth_ite (k : Nat) (b : Bool) (a : BitVec n) :
    (if b then a else 0).setWidth k = if b then a.setWidth k else 0 := by cases b <;> simp
theorem setWidth_bvSum (k n : Nat) (f : Nat → BitVec m) :
    (bvSum n f).setWidth k = bvSum n fun j => (f j).setWidth k :=
  map_bvSum _ (by simp) (setWidth_xor' k) n f
theorem getD_map_setWidth (k : Nat) (Y : Vector (BitVec m) n) (j : Nat) :
    (Y.map (·.setWidth k)).getD j 0 = (Y.getD j 0).setWidth k := by
  by_cases h : j < n <;> simp [Vector.getD, Array.getD, h]
theorem getD_ofFn {α : Type} (f : Fin n → α) (j : Nat) (h : j < n) (d : α) :
    (Vector.ofFn f).getD j d = f ⟨j, h⟩ := by simp [Vector.getD, Array.getD, h]
theorem vec_getD_eq {α : Type} (v : Vector α n) (j : Nat) (h : j < n) (d : α) : v.getD j d = v[j] := by
  simp [Vector.getD, Array.getD, h]
theorem bv_xor_eq_zero_iff {a b : BitVec n} : a ^^^ b = 0#n ↔ a = b := BitVec.xor_eq_zero_iff
theorem bv_xor_cancel_left (a b : BitVec n) : a ^^^ (a ^^^ b) = b := by
  rw [← BitVec.xor_assoc]; simp
theorem bv_xor_cancel_right (a b : BitVec n) : a ^^^ b ^^^ b = a := by
  rw [BitVec.xor_assoc]; simp

end Faest
