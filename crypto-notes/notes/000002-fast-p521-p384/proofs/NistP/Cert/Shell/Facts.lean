import Isa.IR
/-!
# Word operations as facts about natural numbers

Each lemma restates one operation in linear arithmetic with division and remainder by constants.
-/
namespace NistP.Shell
open Isa

def ones : W := 0xffffffffffffffff#64

theorem W.lt (a : W) : a.toNat < 18446744073709551616 := a.isLt

variable {r a b c : W}

theorem n_add (h : r = Op.eval .add a b c) : r.toNat = (a.toNat + b.toNat) % 18446744073709551616 := by
  subst h; simp [Op.eval, BitVec.toNat_add]

theorem n_sub (h : r = Op.eval .sub a b c) :
    r.toNat = (a.toNat + (18446744073709551616 - b.toNat)) % 18446744073709551616 := by
  subst h; simp only [Op.eval, BitVec.toNat_sub]; omega

theorem and_one (c : W) : (c &&& 1).toNat = c.toNat % 2 := by
  rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _

theorem n_adc (h : r = Op.eval .adc a b c) (hc : c.toNat ≤ 1) :
    r.toNat = (a.toNat + b.toNat + c.toNat) % 18446744073709551616 := by
  subst h; simp only [Op.eval, BitVec.toNat_add, and_one]; omega

theorem ofBool_toNat (p : Bool) : (W.ofBool p).toNat = if p then 1 else 0 := by
  cases p <;> rfl

theorem n_carry (h : r = Op.eval (.carry 64) a b c) (hc : c.toNat ≤ 1) :
    r.toNat = (a.toNat + b.toNat + c.toNat) / 18446744073709551616 ∧ r.toNat ≤ 1 := by
  subst h; have := W.lt a; have := W.lt b
  simp only [Op.eval, ofBool_toNat, decide_eq_true_eq]; split <;> omega

theorem n_sbb (h : r = Op.eval .sbb a b c) (hc : c.toNat ≤ 1) :
    r.toNat = (a.toNat + (18446744073709551616 - b.toNat - c.toNat)) % 18446744073709551616 := by
  subst h; have := W.lt a; have := W.lt b
  simp only [Op.eval, BitVec.toNat_sub, and_one]; omega

theorem n_borrow (h : r = Op.eval (.borrow 64) a b c) (hc : c.toNat ≤ 1) :
    r.toNat + (a.toNat + (18446744073709551616 - b.toNat - c.toNat)) / 18446744073709551616 = 1 ∧ r.toNat ≤ 1 := by
  subst h; have := W.lt a; have := W.lt b
  simp only [Op.eval, ofBool_toNat, decide_eq_true_eq]; split <;> omega

/-- A difference and its borrow, without division. -/
theorem n_sbb_borrow {s : W} (h : r = Op.eval .sbb a b c) (h' : s = Op.eval (.borrow 64) a b c) (hc : c.toNat ≤ 1) :
    r.toNat + b.toNat + c.toNat = a.toNat + 18446744073709551616 * s.toNat ∧ s.toNat ≤ 1 := by
  have h1 := n_sbb h hc; have h2 := n_borrow h' hc; have := W.lt a; have := W.lt b; omega

theorem n_adc_carry {s : W} (h : r = Op.eval .adc a b c) (h' : s = Op.eval (.carry 64) a b c) (hc : c.toNat ≤ 1) :
    r.toNat + 18446744073709551616 * s.toNat = a.toNat + b.toNat + c.toNat ∧ s.toNat ≤ 1 := by
  have h1 := n_adc h hc; have h2 := n_carry h' hc; omega

theorem n_and_low (k : Nat) (h : r = Op.eval .and a b c) (hb : b.toNat = 2 ^ k - 1) : r.toNat = a.toNat % 2 ^ k := by
  subst h; simp only [Op.eval, BitVec.toNat_and, hb, Nat.and_two_pow_sub_one_eq_mod]

theorem n_and_low' (k : Nat) (h : r = Op.eval .and a b c) (hb : a.toNat = 2 ^ k - 1) : r.toNat = b.toNat % 2 ^ k := by
  subst h; simp only [Op.eval]; rw [BitVec.and_comm]
  simp only [BitVec.toNat_and, hb, Nat.and_two_pow_sub_one_eq_mod]

theorem n_shr (k : Nat) (h : r = Op.eval .shr a b c) (hb : b.toNat = k) (hk : k < 64) : r.toNat = a.toNat / 2 ^ k := by
  subst h; simp only [Op.eval, hb, hk, ite_true, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem n_shl (k : Nat) (h : r = Op.eval .shl a b c) (hb : b.toNat = k) (hk : k < 64) :
    r.toNat = a.toNat * 2 ^ k % 18446744073709551616 := by
  subst h; simp only [Op.eval, hb, hk, ite_true, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem n_ext {lo len : Nat} (h : r = Op.eval (.ext lo len) a b c) : r.toNat = a.toNat / 2 ^ lo % 2 ^ len := by
  subst h; simp only [Op.eval, W.ext, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)) a.isLt

/-- Bits that do not overlap are added. -/
theorem n_or_add (k : Nat) (h : r = Op.eval .or a b c) (ha : a.toNat < 2 ^ k) (hb : b.toNat % 2 ^ k = 0) :
    r.toNat = a.toNat + b.toNat := by
  subst h; simp only [Op.eval, BitVec.toNat_or]
  have e : b.toNat = 2 ^ k * (b.toNat / 2 ^ k) := by have := Nat.div_add_mod b.toNat (2 ^ k); omega
  rw [e, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha, Nat.add_comm]

theorem n_or_add' (k : Nat) (h : r = Op.eval .or a b c) (ha : b.toNat < 2 ^ k) (hb : a.toNat % 2 ^ k = 0) :
    r.toNat = a.toNat + b.toNat := by
  have : r = Op.eval .or b a c := by rw [h]; simp only [Op.eval, BitVec.or_comm]
  rw [n_or_add k this ha hb, Nat.add_comm]

theorem n_or_zero (h : r = Op.eval .or a b c) : r.toNat = 0 ↔ a.toNat = 0 ∧ b.toNat = 0 := by
  subst h; simp only [Op.eval, BitVec.toNat_or, Nat.or_eq_zero_iff]

theorem n_xor_zero (h : r = Op.eval .xor a b c) : r.toNat = 0 ↔ a.toNat = b.toNat := by
  subst h; simp only [Op.eval]
  constructor
  · intro e
    have : a ^^^ b = 0#64 := BitVec.eq_of_toNat_eq e
    rw [BitVec.xor_eq_zero_iff.1 this]
  · intro e; rw [BitVec.eq_of_toNat_eq e]; simp

theorem n_not (h : r = Op.eval .xor a b c) (hb : b.toNat = 18446744073709551615) :
    r.toNat + a.toNat = 18446744073709551615 := by
  subst h
  have : b = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq hb
  subst this; have := W.lt a
  simp only [Op.eval, BitVec.xor_allOnes, BitVec.toNat_not]; omega

theorem n_eqz (h : r = Op.eval .eqz a b c) : (a.toNat = 0 ∧ r.toNat = 1) ∨ (0 < a.toNat ∧ r.toNat = 0) := by
  subst h; simp only [Op.eval, ofBool_toNat, decide_eq_true_eq]
  split
  · next h => left; subst h; exact ⟨rfl, rfl⟩
  · next h => right; refine ⟨Nat.pos_of_ne_zero fun e => h (BitVec.eq_of_toNat_eq e), rfl⟩

theorem n_ltu (h : r = Op.eval .ltu a b c) : (a.toNat < b.toNat ∧ r.toNat = 1) ∨ (b.toNat ≤ a.toNat ∧ r.toNat = 0) := by
  subst h; simp only [Op.eval, ofBool_toNat, decide_eq_true_eq]; split <;> omega

theorem n_sar63 (h : r = Op.eval .sar a b c) (hb : 63 ≤ b.toNat) :
    r.toNat = 18446744073709551615 * (a.toNat / 9223372036854775808) := by
  subst h
  have e : min b.toNat 63 = 63 := by omega
  simp only [Op.eval, e]
  have := W.lt a
  by_cases hm : a.msb
  · have h2 := hm; rw [BitVec.msb_eq_decide] at h2
    simp only [decide_eq_true_eq] at h2
    rw [BitVec.toNat_sshiftRight_of_msb_true hm, Nat.shiftRight_eq_div_pow]; omega
  · have hm' : a.msb = false := by simpa using hm
    have h2 := hm'; rw [BitVec.msb_eq_decide] at h2
    simp only [decide_eq_false_iff_not] at h2
    rw [BitVec.toNat_sshiftRight_of_msb_false hm', Nat.shiftRight_eq_div_pow]; omega

theorem zero_of (h : a.toNat = 0) : a = 0 := BitVec.eq_of_toNat_eq h
theorem ones_of (h : a.toNat = 18446744073709551615) : a = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq h

theorem tern_sel (a b c : W) : Op.eval (.tern 0xCA) a b c = (a &&& b) ||| (~~~a &&& c) := by
  have h0 : Nat.testBit 0xCA 0 = false := by decide
  have h1 : Nat.testBit 0xCA 1 = true := by decide
  have h2 : Nat.testBit 0xCA 2 = false := by decide
  have h3 : Nat.testBit 0xCA 3 = true := by decide
  have h4 : Nat.testBit 0xCA 4 = false := by decide
  have h5 : Nat.testBit 0xCA 5 = false := by decide
  have h6 : Nat.testBit 0xCA 6 = true := by decide
  have h7 : Nat.testBit 0xCA 7 = true := by decide
  simp only [Op.eval, ternBit, h0, h1, h2, h3, h4, h5, h6, h7]
  ext i hi
  simp
  cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

theorem sel_zero (h : r = Op.eval (.tern 0xCA) a b c) (ha : a.toNat = 0) : r = c := by
  rw [h, tern_sel, zero_of ha]
  have e : ~~~(0 : W) = BitVec.allOnes 64 := by decide
  rw [e, BitVec.allOnes_and]; simp
theorem sel_ones (h : r = Op.eval (.tern 0xCA) a b c) (ha : a.toNat = 18446744073709551615) : r = b := by
  rw [h, tern_sel, ones_of ha, BitVec.allOnes_and, BitVec.not_allOnes]; simp
theorem and_zero_l (h : r = Op.eval .and a b c) (ha : a.toNat = 0) : r = 0 := by
  rw [h, zero_of ha]; simp [Op.eval]
theorem and_zero_r (h : r = Op.eval .and a b c) (ha : b.toNat = 0) : r = 0 := by
  rw [h, zero_of ha]; simp [Op.eval]
theorem and_ones_l (h : r = Op.eval .and a b c) (ha : a.toNat = 18446744073709551615) : r = b := by
  rw [h, ones_of ha]; simp only [Op.eval, BitVec.allOnes_and]
theorem and_ones_r (h : r = Op.eval .and a b c) (ha : b.toNat = 18446744073709551615) : r = a := by
  rw [h, ones_of ha]; simp only [Op.eval, BitVec.and_allOnes]
theorem or_zero_l (h : r = Op.eval .or a b c) (ha : a.toNat = 0) : r = b := by
  rw [h, zero_of ha]; simp [Op.eval]
theorem or_ones_l (h : r = Op.eval .or a b c) (ha : a.toNat = 18446744073709551615) : r = a := by
  rw [h, ones_of ha]; simp only [Op.eval, BitVec.allOnes_or]
theorem or_zero_r (h : r = Op.eval .or a b c) (ha : b.toNat = 0) : r = a := by
  rw [h, zero_of ha]; simp [Op.eval]
theorem or_ones_r (h : r = Op.eval .or a b c) (ha : b.toNat = 18446744073709551615) : r = b := by
  rw [h, ones_of ha]; simp only [Op.eval, BitVec.or_allOnes]
theorem xor_zero_l (h : r = Op.eval .xor a b c) (ha : a.toNat = 0) : r = b := by
  rw [h, zero_of ha]; simp [Op.eval]
theorem xor_zero_r (h : r = Op.eval .xor a b c) (ha : b.toNat = 0) : r = a := by
  rw [h, zero_of ha]; simp [Op.eval]
theorem n_not' (h : r = Op.eval .xor a b c) (hb : a.toNat = 18446744073709551615) :
    r.toNat + b.toNat = 18446744073709551615 :=
  n_not (c := c) (by rw [h]; simp only [Op.eval, BitVec.xor_comm]) hb

theorem n_mux (h : r = Op.eval .mux a b c) : (a.toNat = 0 ∧ r = c) ∨ (0 < a.toNat ∧ r = b) := by
  subst h; simp only [Op.eval]
  split
  · next h => left; subst h; exact ⟨rfl, rfl⟩
  · next h => right; refine ⟨Nat.pos_of_ne_zero fun e => h (BitVec.eq_of_toNat_eq e), rfl⟩

theorem mux_zero (h : r = Op.eval .mux a b c) (ha : a.toNat = 0) : r = c := by
  rw [h, zero_of ha]; rfl
theorem mux_one (h : r = Op.eval .mux a b c) (ha : a.toNat = 1) : r = b := by
  have : a ≠ 0 := fun e => by simp [e] at ha
  rw [h]; exact ite_eq_right this
theorem sub_sbb (h : r = Op.eval .sub a b c) : r = Op.eval .sbb a b (BitVec.ofNat 64 0) := by
  simp [h, Op.eval]

theorem n_mul (h : r = Op.eval .mul a b c) : r.toNat = a.toNat * b.toNat % 18446744073709551616 := by
  subst h; simp only [Op.eval, BitVec.toNat_mul]

theorem n_umulh (h : r = Op.eval .umulh a b c) : r.toNat = a.toNat * b.toNat / 18446744073709551616 := by
  subst h; simp only [Op.eval, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' a.isLt b.isLt)

theorem n_mul_pair {s : W} (h : r = Op.eval .mul a b c) (h' : s = Op.eval .umulh a b c) :
    r.toNat + 18446744073709551616 * s.toNat = a.toNat * b.toNat := by
  rw [n_mul h, n_umulh h']; omega

theorem add_adc (h : r = Op.eval .add a b c) : r = Op.eval .adc a b (BitVec.ofNat 64 0) := by
  rw [h]; simp [Op.eval]

theorem n_adc' (h : r = Op.eval .adc a b c) (hc : c.toNat ≤ 1)
    (hs : a.toNat + b.toNat + c.toNat < 18446744073709551616) : r.toNat = a.toNat + b.toNat + c.toNat := by
  have := n_adc h hc; omega

theorem n_sub_le (h : r = Op.eval .sub a b c) (hs : b.toNat ≤ a.toNat) : r.toNat + b.toNat = a.toNat := by
  have := n_sub h; have := W.lt a; omega

theorem n_const {o : Op} (u v w : Nat) (h : r = Op.eval o a b c) (ha : a.toNat = u) (hb : b.toNat = v)
    (hc : c.toNat = w) :
    r.toNat = (Op.eval o (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) (BitVec.ofNat 64 w)).toNat := by
  subst ha hb hc; simp only [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem n_cat {σ : Nat → W} {l : List Slice} (h : r = catEval σ l) : r.toNat = catNat σ l % 18446744073709551616 := by
  subst h; simp only [catEval, BitVec.toNat_ofNat]

theorem n_or_le (h : r = Op.eval .or a b c) :
    a.toNat ≤ r.toNat ∧ b.toNat ≤ r.toNat ∧ r.toNat ≤ a.toNat + b.toNat := by
  subst h; simp only [Op.eval, BitVec.toNat_or]
  refine ⟨Nat.left_le_or, Nat.right_le_or, ?_⟩
  generalize a.toNat = x; generalize b.toNat = y
  induction x using Nat.strongRecOn generalizing y with
  | _ x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h1 := ih (x / 2) (by omega) (y / 2)
      rw [← Nat.or_div_two] at h1
      have h2 : (x ||| y) % 2 = 1 ↔ x % 2 = 1 ∨ y % 2 = 1 := Nat.or_mod_two_eq_one
      omega

theorem n_and_le (h : r = Op.eval .and a b c) : r.toNat ≤ a.toNat ∧ r.toNat ≤ b.toNat := by
  subst h; simp only [Op.eval, BitVec.toNat_and]; exact ⟨Nat.and_le_left, Nat.and_le_right⟩

theorem n_xor_cases (h : r = Op.eval .xor a b c) :
    (r.toNat = 0 ∧ a.toNat = b.toNat) ∨ (0 < r.toNat ∧ a.toNat ≠ b.toNat) := by
  have := n_xor_zero h; omega

theorem n_eq (h : r = a) : r.toNat = a.toNat := by rw [h]

theorem n_add' (h : r = Op.eval .add a b c) (hb : a.toNat + b.toNat < 18446744073709551616) :
    r.toNat = a.toNat + b.toNat := by
  have := n_add h; omega

theorem n_shl' (k : Nat) (h : r = Op.eval .shl a b c) (hb : b.toNat = k) (hk : k < 64)
    (ha : a.toNat * 2 ^ k < 18446744073709551616) : r.toNat = a.toNat * 2 ^ k := by
  rw [n_shl k h hb hk, Nat.mod_eq_of_lt ha]

theorem n_mul' (h : r = Op.eval .mul a b c) (ha : a.toNat * b.toNat < 18446744073709551616) :
    r.toNat = a.toNat * b.toNat := by
  rw [n_mul h, Nat.mod_eq_of_lt ha]

/-- A difference with its wrap-around as a fresh number. -/
theorem n_sub' (h : r = Op.eval .sub a b c) :
    ∃ t, r.toNat + b.toNat = a.toNat + 18446744073709551616 * t ∧ t ≤ 1 := by
  have := n_sub h; have := W.lt a; have := W.lt b
  by_cases hab : a.toNat < b.toNat
  · exact ⟨1, by omega⟩
  · exact ⟨0, by omega⟩

theorem sat_op {F σ i o a b c r} (h : Sat F σ i (.op o a b c :: r)) :
    σ i = Op.eval o (a.eval σ) (b.eval σ) (c.eval σ) ∧ Sat F σ (i + 1) r := h
theorem sat_cat {F σ i l r} (h : Sat F σ i (.cat l :: r)) : σ i = catEval σ l ∧ Sat F σ (i + 1) r := h
theorem sat_sel {F σ i x alts r} (h : Sat F σ i (.sel x alts :: r)) :
    σ i = (alts.getD (x.eval σ).toNat (.c 0)).eval σ ∧ Sat F σ (i + 1) r := h
theorem sat_assert {F σ i a r} (h : Sat F σ i (.assert a :: r)) : True ∧ Sat F σ (i + 0) r := h

/-- The words `o .. o+k-1` of a valuation. -/
def seg (σ : Nat → W) : Nat → Nat → List W
  | _, 0 => []
  | o, k + 1 => σ o :: seg σ (o + 1) k

/-- The words `o .. o+k-1` of a list (zeros past its end). -/
def sub (x : List W) (o k : Nat) : List W := seg (x.getD · 0) o k

/-- Word `i` of a list. -/
def word (x : List W) (i : Nat) : W := x.getD i 0

theorem sat_sel' {σ : Nat → W} {w : W} {alts : List Atom} {j : Nat} {p : Prop}
    (h : w = (alts.getD j (.c 0)).eval σ ∧ p) : w = word (alts.map (·.eval σ)) j ∧ p := by
  refine ⟨h.1.trans ?_, h.2⟩
  simp only [word, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases alts[j]? <;> rfl

theorem seg_congr {σ τ : Nat → W} {k o o' : Nat} (h : ∀ j, j < k → σ (o + j) = τ (o' + j)) :
    seg σ o k = seg τ o' k := by
  induction k generalizing o o' with
  | zero => rfl
  | succ k ih =>
    simp only [seg]
    rw [show σ o = τ o' from h 0 (by omega), ih]
    intro j hj
    have := h (j + 1) (by omega)
    rwa [show o + (j + 1) = o + 1 + j by omega, show o' + (j + 1) = o' + 1 + j by omega] at this

@[simp] theorem length_seg (σ : Nat → W) (o k : Nat) : (seg σ o k).length = k := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => simp [seg, ih]

@[simp] theorem length_sub (x : List W) (o k : Nat) : (sub x o k).length = k := length_seg _ _ _

/-- The results of a call: any part of them. -/
def Res (y : List W) (σ : Nat → W) (i k : Nat) : Prop :=
  (∀ o n, o + n ≤ k → sub y o n = seg σ (i + o) n) ∧ ∀ o, o < k → word y o = σ (i + o)

theorem Res.part {y σ i k} (h : Res y σ i k) (o n : Nat) (hn : o + n ≤ k) : sub y o n = seg σ (i + o) n := h.1 o n hn
theorem Res.one {y σ i k} (h : Res y σ i k) (o : Nat) (ho : o < k) : word y o = σ (i + o) := h.2 o ho

theorem sat_app {F σ i f args k r} (h : Sat F σ i (.app f args k :: r)) :
    Res (F.fn f (args.map (·.eval σ))) σ i k ∧ Sat F σ (i + k) r := by
  refine ⟨⟨fun o n hn => seg_congr fun j hj => ?_, fun o ho => (h.1 o ho).symm⟩, h.2⟩
  have := h.1 (o + j) (by omega)
  rw [← Nat.add_assoc] at this
  exact this.symm

/-- The entry to a proof about a function: a valuation of its nodes. -/
theorem Fn.intro (F : Calls) (f : Fn) (x : List W) (wf : wfBody f.nIn f.body = true) :
    ∃ σ, Sat F σ f.nIn f.body ∧ Res x σ 0 f.nIn ∧ f.eval F x = f.outs.map (·.eval σ) ∧
      (f.Pre F x ↔ Ok F σ f.body) := by
  refine ⟨f.nodes F.fn x, f.nodes_sat F x wf, ⟨fun o n hn => seg_congr fun j hj => ?_, fun o ho => ?_⟩, rfl, Iff.rfl⟩
  · rw [Nat.zero_add, f.nodes_in F x _ (by omega)]
  · rw [Nat.zero_add, f.nodes_in F x _ ho]; rfl

end NistP.Shell
