import NistP.Models.Vartime.P521Ifma512HalfDefs
/-!
# P-521, IFMA on 512-bit registers: `[u]A + [w]B + [t]G` for public data

`P521Ifma512HalfNet` has examples with `Z ≠ 0`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P521Ifma512
open NistP.Link NistP.Sched NistP.Arith.Net NistP.Models.P521Ifma512

/-- The size of the low digit: `k mod 256`, or `256` less that where bit 8 is not set. -/
def lowAbs (k : Nat) : Nat := if k.testBit 8 then k % 256 else 256 - k % 256

def halfX (u w : Nat) : Nat := u + 2 ^ 263 + 2 ^ 300 * (w + 2 ^ 300 * (lowAbs u + 2 ^ 20 * lowAbs w))

/-- The numbers that the method decides. -/
def Short (k : Nat) : Prop := k < 2 ^ 263 ∧ k % 512 ≠ 0

def E.word (C : Curve) (W : Nat → Nat) : Entry C :=
  { id := 90, pred := fun _ _ a => ∀ t < 64, a.getD 1 0 = (t : Nat) → a.headD 0 = (W t : Nat) }

theorem halfPat_holds {C : Curve} {I : Interp C.Point C.F} {x j v : Nat} {P} {a : List C.F}
    (e : Expr.eval a (.var v) = (halfVal x j : C.F)) (hi : Has I (E.idx C 21 perm)) (hm : Has I (E.mask C))
    (h1 : Has I (E.whichWord C)) (h2 : Has I (E.useWord C)) : (halfPat j v).Holds I x P a := by
  unfold halfVal halfPat at e
  unfold halfPat
  by_cases c1 : j < 56
  · simp only [c1, show j < 112 by omega, ite_true] at e ⊢; exact hi.intro rfl rfl e
  by_cases c2 : j < 112
  · simp only [c1, c2, ite_true, ite_false] at e ⊢; exact hi.intro rfl rfl e
  by_cases c3 : j < 288
  · simp only [c1, c2, c3, ite_true, ite_false] at e ⊢
    refine hm.intro rfl rfl ?_
    change Expr.eval _ _ = if parity _ then ((ones : ℤ) : C.F) else 0
    rw [e]; simp
  by_cases c4 : j < 296
  · simp only [c1, c2, c3, c4, ite_true, ite_false] at e ⊢; exact h1.intro rfl rfl e
  · simp only [c1, c2, c3, c4, ite_false] at e ⊢
    refine h2.intro rfl rfl ?_
    change Expr.eval _ _ = (((j - 296 : ℕ) : ℤ) : C.F) + if any _ then 8 else 0
    rw [e, Nat.cast_add, Nat.cast_ite, Int.cast_natCast, Nat.cast_zero, Nat.cast_ofNat]

theorem wordSpec_sound {I : Interp P521.Point P521.F} {W val : Nat → Nat} {x n : Nat} {tags : List Nat} {no keep}
    {R : List P521.F → List P521.F → Prop}
    (hR : ∀ b, R (tags.map fun t => (W t : P521.F)) b → b = (List.range n).map fun j => (val j : P521.F))
    (hv : ∀ j < n, ∀ k, no j = some k → val j = halfVal x k) (hk : keep = true → ∀ j < n, val j = W (10 + j) ∧ j < 54)
    (ht : ∀ t ∈ tags, t < 64) (hw : Has I (E.word P521 W) := by rfl) (hi : Has I (E.idx P521 21 perm) := by rfl)
    (hm : Has I (E.mask P521) := by rfl) (h1 : Has I (E.whichWord P521) := by rfl)
    (h2 : Has I (E.useWord P521) := by rfl) : (wordSpec tags n no keep).Sound I x R := by
  intro a g b P y ha hg hb _ hy hab hpre _
  obtain rfl := hy rfl
  obtain rfl := List.length_eq_zero_iff.1 hg
  change a.length = tags.length at ha
  obtain rfl : a = tags.map fun t => (W t : P521.F) := by
    refine List.ext_getElem (by simp [ha]) fun i h1 h2 => ?_
    have hi : i < tags.length := ha ▸ h1
    have := hw.elim (hpre _ (List.mem_map_of_mem (a := (tags[i], i)) (List.mem_zipIdx_iff_getElem?.2 (by simp [hi])))) rfl rfl
      tags[i] (ht _ (List.getElem_mem hi)) (Int.cast_natCast _)
    simpa [word, Expr.eval, List.getD_eq_getElem?_getD, h1] using this
  refine ⟨[], rfl, fun f hf => ?_⟩
  obtain ⟨j, hj, hf⟩ := List.mem_flatMap.1 hf
  have hj := List.mem_range.1 hj
  have e : Expr.eval ((tags.map fun t => (W t : P521.F)) ++ [] ++ b ++ []) (.var (tags.length + j)) = (val j : P521.F) := by
    rw [eval_var, hR b hab]; simp [List.getD_eq_getElem?_getD, hj]
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hf)
    exact halfPat_holds (hv j hj k hk ▸ e) hi hm h1 h2
  · cases keep
    · cases hf
    obtain rfl := List.mem_singleton.1 hf
    refine hw.intro rfl rfl fun t h64 (h : (((10 + j : ℕ) : ℤ) : P521.F) = t) => ?_
    have lt : 64 < P521.p := by decide +kernel
    have := congrArg ZMod.val (Int.cast_natCast (R := P521.F) _ ▸ h)
    rw [ZMod.val_natCast_of_lt (by have := (hk rfl j hj).2; omega), ZMod.val_natCast_of_lt (by omega)] at this
    exact e.trans (by rw [← this, (hk rfl j hj).1])

/-- The words of `u` and `w`; then eight copies of each of the sizes of the low digits, the masks of their signs, and the codes
of the signs. -/
def wordVal (u w t : Nat) : Nat :=
  let k := if (t - 10) / 8 % 2 = 0 then u else w
  if t < 5 then u >>> (64 * t) % 2 ^ 64 else if t < 10 then w >>> (64 * (t - 5)) % 2 ^ 64
  else if t < 26 then lowAbs k else if t < 42 then (if k.testBit 8 then 0 else ones) else if k.testBit 8 then 16 else 15

theorem lows_val {u w x j k : Nat} (s1 : x.testBit 8 = u.testBit 8) (s2 : x.testBit 308 = w.testBit 8)
    (hk : lowsNo j = some k) : wordVal u w (10 + j) = halfVal x k := by
  unfold lowsNo at hk
  split_ifs at hk with c c' <;> cases hk
  · have : halfVal x 281 = if parity [true, x.testBit 8] then ones else 0 := rfl
    rw [this, s1, wordVal]
    simp only [show ¬ 10 + j < 5 by omega, show ¬ 10 + j < 10 by omega, show ¬ 10 + j < 26 by omega,
      show 10 + j < 42 by omega, show (10 + j - 10) / 8 % 2 = 0 by omega, ite_true, ite_false]
    cases u.testBit 8 <;> rfl
  · have : halfVal x 282 = if parity [true, x.testBit 308] then ones else 0 := rfl
    rw [this, s2, wordVal]
    simp only [show ¬ 10 + j < 5 by omega, show ¬ 10 + j < 10 by omega, show ¬ 10 + j < 26 by omega,
      show 10 + j < 42 by omega, show ¬ (10 + j - 10) / 8 % 2 = 0 by omega, ite_true, ite_false]
    cases w.testBit 8 <;> rfl

/-! ## The value of the digits -/

theorem five_val (x p : Nat) {A : Type} [AddCommGroup A] (P : List A) (r : Nat) :
    (⟨odd16, [(1, r)], (five p).headD .one, (five p).tail⟩ : Look).val x P =
      (2 * ((x >>> p % 32 : ℕ) : ℤ) - 31) • P.getD r 0 := by
  have e : x >>> p % 32 = (x.testBit p).toNat + 2 * ((x.testBit (p + 1)).toNat + 2 * ((x.testBit (p + 2)).toNat +
      2 * ((x.testBit (p + 3)).toNat + 2 * (x.testBit (p + 4)).toNat))) := by
    simp only [← Nat.testBit_shiftRight, show x.testBit p = (x >>> p).testBit 0 by simp]
    generalize x >>> p = y
    simp only [Nat.toNat_testBit]; omega
  rw [e]
  have k : ∀ a b c d e : Bool, (if e then 1 else -1) * odd16.entry (place e [a, b, c, d]) =
      2 * ((a.toNat + 2 * (b.toNat + 2 * (c.toNat + 2 * (d.toNat + 2 * e.toNat))) : ℕ) : ℤ) - 31 := by decide
  rw [← k, Look.val, ← place_eq, eval_single, one_smul]
  change (if x.testBit (p + 4) then odd16.entry (place (x.testBit (p + 4))
    [x.testBit p, x.testBit (p + 1), x.testBit (p + 2), x.testBit (p + 3)]) • _ else -(odd16.entry (place (x.testBit (p + 4))
    [x.testBit p, x.testBit (p + 1), x.testBit (p + 2), x.testBit (p + 3)]) • _)) = _
  split <;> simp

theorem digits_sum (y : Nat) : ∀ m : Nat, ∑ i ∈ Finset.range m, (32 : ℤ) ^ i * (2 * ((y >>> (5 * i) % 32 : ℕ) : ℤ) - 31) =
    2 * (y % 32 ^ m : ℕ) - (32 ^ m - 1)
  | 0 => by simp [Nat.mod_one]
  | m + 1 => by
    rw [Finset.sum_range_succ, digits_sum y m, Nat.mod_pow_succ, Nat.shiftRight_eq_div_pow, pow_mul]
    push_cast; ring

theorem bits_sum (k : Nat) (h : k < 256) : ∑ j ∈ Finset.range 8, (2 : ℤ) ^ j * (k.testBit j).toNat = k := by
  revert k; decide +kernel

theorem eval_rows {A : Type} [AddCommGroup A] (E : List A) : ∀ m : Nat,
    Sched.Lin.eval E ((List.range m).flatMap fun i => [((256 * 32 ^ i : ℤ), 2 + i), (256 * 32 ^ i, 54 + i)]) =
      ∑ i ∈ Finset.range m, (256 * 32 ^ i : ℤ) • (E.getD (2 + i) 0 + E.getD (54 + i) 0)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.flatMap_append, eval_append, eval_rows E m, Finset.sum_range_succ]
    simp [Sched.Lin.eval]

theorem half_bits {u w : Nat} (hu : Short u) (hw : Short w) :
    lowAbs u < 256 ∧ lowAbs w < 256 ∧ (∀ i < 51, halfX u w >>> (9 + 5 * i) % 32 = ((u + 2 ^ 263) / 512) >>> (5 * i) % 32) ∧
    (∀ i < 51, halfX u w >>> (300 + 9 + 5 * i) % 32 = (w / 512) >>> (5 * i) % 32) ∧
    (halfX u w).testBit 8 = u.testBit 8 ∧ (halfX u w).testBit 308 = w.testBit 8 ∧
    (∀ j < 8, (halfX u w).testBit (600 + j) = (lowAbs u).testBit j) ∧
    ∀ j < 8, (halfX u w).testBit (620 + j) = (lowAbs w).testBit j := by
  have l : ∀ k, Short k → lowAbs k < 256 := fun k h => by
    have := h.2
    unfold lowAbs
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split <;> rename_i e <;> simp only [decide_eq_true_eq] at e <;> omega
  have h1 : u + 2 ^ 263 < 2 ^ 300 := by have := hu.1; omega
  have h2 : w < 2 ^ 300 := by have := hw.1; omega
  have h3 : lowAbs u < 2 ^ 20 := by have := l u hu; omega
  have b : ∀ i, (halfX u w).testBit i = if i < 300 then (u + 2 ^ 263).testBit i else if i - 300 < 300 then w.testBit (i - 300)
      else if i - 300 - 300 < 20 then (lowAbs u).testBit (i - 300 - 300) else (lowAbs w).testBit (i - 300 - 300 - 20) := fun i => by
    rw [halfX, Nat.add_comm _ (2 ^ 300 * _), Nat.testBit_two_pow_mul_add _ h1, Nat.add_comm w,
      Nat.testBit_two_pow_mul_add _ h2, Nat.add_comm (lowAbs u), Nat.testBit_two_pow_mul_add _ h3]
  refine ⟨l u hu, l w hw, fun i hi => ?_, fun i hi => ?_, ?_, by rw [b]; rfl, fun j hj => ?_, fun j hj => ?_⟩
  · refine Nat.eq_of_testBit_eq fun j => ?_
    rw [show 32 = 2 ^ 5 from rfl, show 512 = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
    by_cases h : j < 5
    · rw [b, ite_eq_left (by omega)]; congr 2; omega
    · simp [h]
  · refine Nat.eq_of_testBit_eq fun j => ?_
    rw [show 32 = 2 ^ 5 from rfl, show 512 = 2 ^ 9 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_div_two_pow]
    by_cases h : j < 5
    · rw [b, ite_eq_right (by omega), ite_eq_left (by omega), show 300 + 9 + 5 * i + j - 300 = 5 * i + j + 9 by omega]
    · simp [h]
  · rw [b, ite_eq_left (by omega), Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rw [show (u + 2 ^ 263) / 2 ^ 8 % 2 = u / 2 ^ 8 % 2 by omega]
  · rw [b, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 600 + j - 300 - 300 = j by omega]
  · rw [b, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 620 + j - 300 - 300 - 20 = j by omega]

theorem low_split (k : Nat) : (k : ℤ) = 256 * (2 * (k / 512 : ℕ) + 1) + sg [k.testBit 8] * lowAbs k := by
  unfold lowAbs sg
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : k / 2 ^ 8 % 2 = 1 <;> simp only [h, parity, decide_true, decide_false] <;> simp <;> omega

/-- The points that the steps name add up to `u A + w B`. -/
theorem half_value {u w : Nat} (hu : Short u) (hw : Short w) (A B : P521.Point) :
    let x := halfX u w
    let E := [A, B] ++ halfSpec.looks.map (Look.val x [A, B])
    ∑ j ∈ Finset.range 8, 2 ^ j • extra (E.getD 53 0) (E.getD 105 0) ((lowBits j).map (Sel.eval x)) +
      Sched.Lin.eval E ((256 * 32 ^ 51, 1) :: (List.range 51).flatMap fun i => [(256 * 32 ^ i, 2 + i), (256 * 32 ^ i, 54 + i)]) =
      u • A + w • B := by
  intro x E
  obtain ⟨l1, l2, d1, d2, s1, s2, b1, b2⟩ := half_bits hu hw
  obtain ⟨y, hy⟩ : ∃ y, y = (u + 2 ^ 263) / 512 := ⟨_, rfl⟩
  rw [← hy] at d1
  have hy' : y = u / 512 + 2 ^ 254 := by omega
  have g0 : ∀ i < 52, E.getD (2 + i) 0 = (lookAt 0 i).val x [A, B] := fun i hi => by
    simp [E, halfSpec, List.getD_eq_getElem?_getD, Nat.add_comm 2, List.getElem?_append, hi]
  have g1 : ∀ i < 52, E.getD (54 + i) 0 = (lookAt 1 i).val x [A, B] := fun i hi => by
    simp [E, halfSpec, List.getD_eq_getElem?_getD, show 54 + i = 52 + i + 2 by omega, List.getElem?_append, hi]
  have e0 : E.getD 53 0 = sg [u.testBit 8] • A := by
    rw [g0 51 (by omega), ← s1]; exact (unit_val x [A, B] [(1, 0)] 8).trans (by rw [eval_single, one_smul]; rfl)
  have e1 : E.getD 105 0 = sg [w.testBit 8] • B := by
    rw [g1 51 (by omega), ← s2]; exact (unit_val x [A, B] [(1, 1)] 308).trans (by rw [eval_single, one_smul]; rfl)
  have r : ∀ i ∈ Finset.range 51, (256 * 32 ^ i : ℤ) • (E.getD (2 + i) 0 + E.getD (54 + i) 0) =
      ((256 : ℤ) * ((32 : ℤ) ^ i * ((2 : ℤ) * ((y >>> (5 * i) % 32 : ℕ) : ℤ) - 31))) • A +
      (256 * (32 ^ i * (2 * (((w / 512) >>> (5 * i) % 32 : ℕ) : ℤ) - 31))) • B := fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [g0 i (by omega), g1 i (by omega), ← d1 i hi, ← d2 i hi]
    simp only [lookAt, topAt, teethAt, show i ≠ 51 by omega, ite_false, five_val]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, List.getD_cons_zero, List.getD_cons_succ]
    module
  have q : ∀ j ∈ Finset.range 8, 2 ^ j • extra (E.getD 53 0) (E.getD 105 0) ((lowBits j).map (Sel.eval x)) =
      (sg [u.testBit 8] * (2 ^ j * ((lowAbs u).testBit j).toNat)) • A +
      (sg [w.testBit 8] * (2 ^ j * ((lowAbs w).testBit j).toNat)) • B := fun j hj => by
    have hj := Finset.mem_range.1 hj
    simp only [extra, lowBits, List.map, Sel.eval, List.getD_cons_zero, List.getD_cons_succ, x, b1 j hj, b2 j hj, e0, e1]
    rw [← natCast_zsmul]
    cases (lowAbs u).testBit j <;> cases (lowAbs w).testBit j <;> simp <;> module
  rw [Sched.Lin.eval, eval_rows, Finset.sum_congr rfl r, Finset.sum_congr rfl q]
  simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, digits_sum, bits_sum _ l1, bits_sum _ l2]
  rw [Nat.mod_eq_of_lt (a := y) (by have := hu.1; omega), Nat.mod_eq_of_lt (a := w / 512) (by have := hw.1; omega),
    show E.getD 1 0 = B from rfl, ← natCast_zsmul A u, ← natCast_zsmul B w, low_split u, low_split w, hy']
  push_cast
  module

/-- The relations of the stages; the digits are given for numbers that the method decides. -/
structure HalfStages (s : HalfIds) (code : Code) (R : Nat → List P521.F → List P521.F → Prop) : Prop where
  progs : ∀ e ∈ code.progs, ∀ a b, a.length = e.2.nIn → R e.1 a b → e.2.eval a = b
  pick16 : ∀ a b, R pick16 a b → BitPick 0 4 a b
  pick2 : ∀ a b, R pick2 a b → BitPick 63 1 a b
  comb : ∀ t b, t.val < P521.n → R s.comb [t] b → Lanes (t.val • P521.G) b
  lows : ∀ u w b, R s.lows ([0, 5].map fun t => (wordVal u w t : P521.F)) b →
    b = (List.range 48).map fun j => (wordVal u w (10 + j) : P521.F)
  uses : ∀ u w b, Short u → Short w → R s.uses ((List.range' 10 16).map fun t => (wordVal u w t : P521.F)) b →
    b = (List.range 16).map fun j => (halfVal (halfX u w) (288 + j) : P521.F)
  digits : ∀ u w b, Short u → Short w → R s.digits (digitTags.map fun t => (wordVal u w t : P521.F)) b →
    b = (List.range 280).map fun j => (halfVal (halfX u w) j : P521.F)

def halfEntries (u w t : Nat) (Q₁ Q₂ T : P521.Point) : List (Entry P521) :=
  mulEntries 0 0 ++ [E.word _ (wordVal u w), E.number _ 28 t, E.cond (E.jacN _), E.cond (E.xyzz _),
    E.lanes 8 T, E.join T, E.result T, { E.lanes 8 (t • P521.G) with id := 80 }, E.named 83 Q₁, E.named 84 Q₂,
    E.chosen Q₁ Q₂ 73 (E.jacN _), E.chosen Q₁ Q₂ 74 (E.xyzz _), E.sum Q₁ Q₂, E.plus Q₁ Q₂, E.useWord _, E.whichWord _,
    E.useSel _, E.whichSel _]

theorem halfRules_sound {s : HalfIds} {R : Nat → List P521.F → List P521.F → Prop} {u w t x : Nat} {H Q₁ Q₂ : P521.Point}
    (hu : Short u) (hw : Short w) (hx : x = halfX u w)
    (p16 : ∀ a b, R pick16 a b → BitPick 0 4 a b) (p2 : ∀ a b, R pick2 a b → BitPick 63 1 a b)
    (hc : ∀ b, R s.comb [(t : P521.F)] b → Lanes (t • P521.G) b)
    (h0 : ∀ b, R s.lows ([0, 5].map fun t => (wordVal u w t : P521.F)) b →
      b = (List.range 48).map fun j => (wordVal u w (10 + j) : P521.F))
    (h1 : ∀ b, R s.uses ((List.range' 10 16).map fun t => (wordVal u w t : P521.F)) b →
      b = (List.range 16).map fun j => (halfVal x (288 + j) : P521.F))
    (hd : ∀ b, R s.digits (digitTags.map fun t => (wordVal u w t : P521.F)) b →
      b = (List.range 280).map fun j => (halfVal x j : P521.F))
    (hf : ∀ a b, R s.free a b → a.headD 0 ≠ 0) :
    ∀ r ∈ halfRules s, r.Sound (interp (commonEntries P521 H ++ halfEntries u w t Q₁ Q₂
      (t • P521.G + ∑ j ∈ Finset.range 8, 2 ^ j • extra Q₁ Q₂ ((lowBits j).map (Sel.eval x))))) x R := by
  generalize hT : t • P521.G + ∑ j ∈ Finset.range 8, 2 ^ j • extra Q₁ Q₂ ((lowBits j).map (Sel.eval x)) = T
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, ?_⟩, fun r hr => ?_⟩,
    List.forall_iff_forall_mem.1 ⟨wordSpec_sound h0 (fun j hj k hk => ?_) (fun _ j hj => ⟨rfl, by omega⟩) (by decide),
      wordSpec_sound h1 (fun j _ k hk => by cases hk; rfl) (fun h => by cases h) (by decide)⟩⟩
  · exact List.forall_iff_forall_mem.1 ⟨names_sound _ _ _ _ _, names_sound _ _ _ _ _,
      Spec.Sound.mono (pickAgain_sound (by decide) (by decide +kernel)) p16,
      Spec.Sound.mono (pickIdx_sound (by decide) (by decide +kernel)) p16,
      Spec.Sound.mono (maskAgain_sound (by decide +kernel) (by decide)) p2,
      Spec.Sound.mono (pickMask_sound (by decide +kernel) (by decide)) p2, selSign_sound,
      Specs.jacN_jacW3.sound _ _ _, Specs.dbl_modified_third_4m4s.sound _ _ _, Specs.jacW3_jacN.sound _ _ _,
      Specs.jacN_ord.sound _ _ _, Specs.slope_add.sound _ _ _, Specs.slope_add_sep.sound _ _ _,
      Specs.slope_sub.sound _ _ _, Specs.slope_sub_sep.sound _ _ _, Specs.jacN_opp.sound _ _ _,
      mkTab_sound (e := E.jacN P521), mkTabWith_sound (e := E.jacN P521), pickAs_sound, pickAs_sound, pickAs_sound,
      pickAs_sound, lookBy_sound (e := E.jacN P521), lookBy_sound (e := E.jacN P521), takeSign_sound (jacN_odd _),
      pickRatio_sound, pickRatio_sound, pickRatio_sound, Specs.jacN_diff_signed.sound _ _ _,
      Specs.slope_add_sep_signed.sound _ _ _, Specs.slope_sub_sep_signed.sound _ _ _, windowSign_sound,
      windowSign_sound, Specs.jacN_scale.sound _ _ _, Specs.jacn_as_ready.sound _ _ _,
      Specs.madd_ready_to_ahead_frame.sound _ _ _, Specs.dbl_ahead_squares_frame.sound _ _ _,
      Specs.ahead_squares_as_ready.sound _ _ _, Specs.madd_ready_last_frame.sound _ _ _, names_sound _ _ _ _ _,
      names_sound _ _ _ _ _, names_sound _ _ _ _ _, lastSum_sound, condXyzz_sound, joinStart_sound (B := T),
      joinEnd_sound (B := T), condXyzz_sound, joinStep_sound (B := T), joinStep_sound (B := T), joinStep_sound (B := T),
      joinStep_sound (B := T), joinStep_sound (B := T), joinStep_sound (B := T), joinStep_sound (B := T),
      joinStep_sound (B := T)⟩
  · exact List.forall_iff_forall_mem.1 ⟨combSpec_sound (id := 80) (a := t) hc, wordSpec_sound hd (fun j _ k hk => by cases hk; rfl) (fun h => by cases h) (by decide),
      Spec.Sound.mono assume_sound hf, apartSigned_sound, apartReady_sound, unitSigned_sound,
      Spec.Sound.mono pickWhich_sound p16, chosen_sound (Q₁ := Q₁) (Q₂ := Q₂), chosenXyzz_sound (Q₁ := Q₁) (Q₂ := Q₂),
      laneSum_sound (Q₁ := Q₁) (Q₂ := Q₂), laneUse_sound (Q₁ := Q₁) (Q₂ := Q₂),
      lanesPlus_sound (B := t • P521.G) (Q₁ := Q₁) (Q₂ := Q₂) rfl rfl (hT ▸ rfl)⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    exact Spec.Sound.mono (pickUse_sound (List.mem_range.1 hj)) p16
  · obtain ⟨-, -, -, -, s1, s2, -⟩ := half_bits hu hw
    exact lows_val (hx ▸ s1) (hx ▸ s2) hk

/-- STATUS: P-521, IFMA-512 design, variable time: if the stages meet their relations and the steps pass `halfCheck`, then for
`u, w < 2 ^ 263` that are not multiples of 512, `t < n` and finite points `A, B` the result has `Z = 0` or is `t G + u A + w B` in
Jacobian coordinates.  The inputs are ten words of `u` and `w`, `t`, and `2 y, x` of the points, which have their signs already;
how the method forms `t`, takes the signs and refuses inputs is outside the statement. -/
theorem half_sound {s : HalfIds} {code : Code} {R} (h : halfCheck s code = true) (he : code.extra = [])
    (hS : HalfStages s code R) {u w : Nat} {t xa ya xb yb : P521.F} {b : List P521.F}
    (hab : Rel R code.steps code.res
      ((List.range 10).map (fun i => (wordVal u w i : P521.F)) ++ [t, 2 * ya, xa, 2 * yb, xb]) b) (hu : Short u) (hw : Short w)
    (ht : t.val < P521.n) {A B : P521.Point} (hA : IsAff A xa ya) (hB : IsAff B xb yb) (hz : b.getD 2 0 ≠ 0) :
    Rep.jac (t.val • P521.G + (u • A + w • B)) (b.getD 0 0) (b.getD 1 0) (b.getD 2 0) := by
  simp only [halfCheck, arities, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, h1⟩, h2⟩, h3⟩, h5⟩, h4⟩ := h
  obtain ⟨n1, n2, n5, n6, n3, n4⟩ : s.comb ≠ s.free ∧ s.digits ≠ s.free ∧ s.lows ≠ s.free ∧ s.uses ≠ s.free ∧
      pick16 ≠ s.free ∧ pick2 ≠ s.free := by
    simpa [eq_comm (a := s.free)] using h5
  let R' : Nat → List P521.F → List P521.F → Prop := fun id a b =>
    if id = s.free then a.headD 0 ≠ 0 else R id a b ∧ ∀ e ∈ code.progs, e.1 = id → a.length = e.2.nIn
  have down : ∀ {id a b}, id ≠ s.free → R' id a b → R id a b := fun n r => ((ite_eq_right n).mp r).1
  obtain ⟨v, hv, hs, hb⟩ := hab
  have hlen : b.length = 3 := by rw [hb, List.length_map, h3]
  have rel : Rel R' (halfSteps s code) code.res
      ((List.range 10).map (fun i => (wordVal u w i : P521.F)) ++ [t, 2 * ya, xa, 2 * yb, xb]) b := by
    have : ∀ f ∈ code.steps, f.Holds R' v := fun f hf => (ite_eq_right (h1 f hf)).mpr
      ⟨hs f hf, fun e he hi => by simpa using (hl f hf e he).resolve_left (not_not.2 hi)⟩
    refine ⟨v, hv, List.forall_mem_append.2 ⟨this, List.forall_mem_cons.2 ⟨(ite_eq_left rfl).mpr ?_, this⟩⟩, hb⟩
    obtain ⟨r0, r1, r2, e⟩ := List.length_eq_three.1 h3
    rw [hb, e] at hz
    rw [e]; exact hz
  have val := half_value hu hw A B
  simp only at val
  generalize hE : [A, B] ++ halfSpec.looks.map (Look.val (halfX u w) [A, B]) = E at val
  have snd := Spec.check_sound (x := halfX u w) (R := R') h4 (laws (commonEntries P521 A ++ halfEntries u w t.val
      (E.getD 53 0) (E.getD 105 0) _) rfl rfl rfl) fun y hy => by
    obtain rfl := hy rfl
    refine Code.Sound.cfg ⟨fun e he a b r => hS.progs e he a b (((ite_eq_right (h2 e he)).mp r).2 e he rfl) (down (h2 e he) r),
      by simp [he]⟩ (halfRules_sound hu hw rfl (fun a b r => hS.pick16 a b (down n3 r)) (fun a b r => hS.pick2 a b (down n4 r))
      (fun o r => ?_) (fun o r => hS.lows u w o (down n5 r)) (fun o r => hS.uses u w o hu hw (down n6 r))
      (fun o r => hS.digits u w o hu hw (down n2 r)) fun a b r => (ite_eq_left rfl).mp r) _ _
    rw [ZMod.natCast_zmod_val] at r
    exact hS.comb _ o ht (down n1 r)
  have one : ((1 : ℤ) : P521.F) ≠ 0 := by simp
  have eA : E.getD 0 0 = A := hE ▸ rfl
  have eB : E.getD 1 0 = B := hE ▸ rfl
  obtain ⟨g, hg, q⟩ := snd _ [] b [A, B] _ rfl rfl hlen rfl (fun _ => rfl) rel
    (by
      rw [hE]
      refine List.forall_mem_append.2 ⟨fun f hf => ?_, List.forall_iff_forall_mem.1 ⟨(ZMod.natCast_zmod_val t).symm,
        ⟨_, _, by simpa only [eval_single, one_smul, eB] using hB, one, by simp [Expr.eval], by simp [Expr.eval]⟩,
        ⟨_, _, by simpa only [eval_single, one_smul, eA] using hA, one, by simp [Expr.eval], by simp [Expr.eval]⟩,
        (eval_single ..).trans (one_smul ..), (eval_single ..).trans (one_smul ..)⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
      have hi := List.mem_range.1 hi
      intro j h64 (h : (((i : ℕ) : ℤ) : P521.F) = j)
      have lt : 64 < P521.p := by decide +kernel
      have := congrArg ZMod.val (Int.cast_natCast (R := P521.F) _ ▸ h)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      subst this
      simp [word, Expr.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi])
    (by
      rw [hE]
      exact List.forall_iff_forall_mem.1 ⟨by simpa only [eval_single, one_smul, eA] using hA.ne_zero,
        show Sched.Lin.eval E [(1, 1)] ≠ 0 by simpa only [eval_single, one_smul, eB] using hB.ne_zero⟩)
  obtain rfl := List.length_eq_zero_iff.1 hg
  obtain ⟨b0, b1, b2, rfl⟩ := List.length_eq_three.1 hlen
  rw [hE] at q
  have := q _ (List.mem_singleton_self _) hz
  rw [← val, ← add_assoc]
  exact this

end NistP.Models.Vartime.P521Ifma512
