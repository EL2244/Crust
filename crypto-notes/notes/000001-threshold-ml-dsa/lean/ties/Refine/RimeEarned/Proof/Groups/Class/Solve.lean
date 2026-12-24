import Refine.RimeEarned.Proof.Groups.Class.Easy
/-! # The weights of a class -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
variable {x : groups.class.Class}
abbrev Table := Array (Array I64 3#usize) 9#usize
/-- Entry [z][j] of a table. -/
def entry (w : Table) (z j : ℕ) : ℤ := ((w.val[z]!).val[j]!).val
omit [rime_earned.Ext] in section
theorem choose_le {a b : ℕ} (h : a ≤ 8) : a.choose b ≤ 256 :=
  (Nat.choose_le_two_pow a b).trans ((Nat.pow_le_pow_right (by norm_num) h).trans (by norm_num))
/-- The numbers that the program meets, for n signers. -/
structure Solved (ρ : Row) (n : ℕ) : Prop where
  (unit : 1 ≤ ρ.den * bar ρ ∧ ρ.den * bar ρ ≤ 2 ^ 14)
  (many : ∀ z < 10, ∀ j < 4, 0 ≤ many ρ n z j ∧ many ρ n z j ≤ 2 ^ 31)
  (other : ∀ z < 9, ∀ j < 3, j ≠ 0 → Groups.many ρ n (z + 1) (j + 1) = if z = 1 ∧ j = 1 then Groups.many ρ n 2 2 else
    if z = 2 ∧ j = 1 then Groups.many ρ n 3 2 else if z = 2 ∧ j = 2 then Groups.many ρ n 3 3 else 0)
  (left : ∀ z < 10, ∀ t < 10, n - ρ.T + 1 ≤ t → t ≤ m ρ → z ≤ ρ.N - n + 1 → |left ρ n z t| ≤ 2 ^ 45)
  (exact : ∀ z < 10, 1 ≤ z → z ≤ ρ.N - n + 1 → (Groups.left ρ n (z - 1) (m ρ - z + 1)).tdiv (kappa ρ z) = W ρ n z 1 ∧
    |W ρ n z 1| ≤ 2 ^ 45 ∧ (3 < z → W ρ n z 1 % 2 ^ 24 = 0))
  (zero : ∀ t < 10, n - ρ.T + 1 ≤ t → t ≤ m ρ → Groups.left ρ n (ρ.N - n + 1) t = 0)
set_option synthInstance.maxSize 4096 in
theorem Three.solved (h : Three ρ) {n : ℕ} (hn : n = ρ.T ∨ n = ρ.N) : Solved ρ n := by
  have : ∀ ρ ∈ rows, ρ.kind = .groups → ∀ n ∈ [ρ.T, ρ.N], (1 ≤ ρ.den * bar ρ ∧ ρ.den * bar ρ ≤ 2 ^ 14) ∧
    (∀ z < 10, ∀ j < 4, 0 ≤ many ρ n z j ∧ many ρ n z j ≤ 2 ^ 31) ∧
    (∀ z < 9, ∀ j < 3, j ≠ 0 → many ρ n (z + 1) (j + 1) = if z = 1 ∧ j = 1 then many ρ n 2 2 else
      if z = 2 ∧ j = 1 then many ρ n 3 2 else if z = 2 ∧ j = 2 then many ρ n 3 3 else 0) ∧
    (∀ z < 10, ∀ t < 10, n - ρ.T + 1 ≤ t → t ≤ m ρ → z ≤ ρ.N - n + 1 → |left ρ n z t| ≤ 2 ^ 45) ∧
    (∀ z < 10, 1 ≤ z → z ≤ ρ.N - n + 1 → (left ρ n (z - 1) (m ρ - z + 1)).tdiv (kappa ρ z) = W ρ n z 1 ∧
      |W ρ n z 1| ≤ 2 ^ 45 ∧ (3 < z → W ρ n z 1 % 2 ^ 24 = 0)) ∧
    (∀ t < 10, n - ρ.T + 1 ≤ t → t ≤ m ρ → left ρ n (ρ.N - n + 1) t = 0) := by decide +kernel
  obtain ⟨a, b, c, d, e, f⟩ := this ρ h.mem h.kind n (by simpa using hn)
  exact ⟨a, b, c, d, e, f⟩
theorem low_zero (a b : I64) (hb : b.val = 2 ^ 24 - 1) (ha : a.val % 2 ^ 24 = 0) : a &&& b = 0#i64 := by
  have hm : b.bv.toNat = 2 ^ 24 - 1 := by
    have h' : b.bv.toInt = 2 ^ 24 - 1 := by rw [IScalar.bv_toInt_eq, hb]
    have : b.bv.toNat < 2 ^ 64 := b.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have h1 : (a.bv &&& b.bv).toNat = a.bv.toNat % 2 ^ 24 := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : a.bv.toNat % 2 ^ 24 = 0 := by
    have h' : a.bv.toInt = a.val := IScalar.bv_toInt_eq a
    have : a.bv.toNat < 2 ^ 64 := a.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  refine IScalar.eq_of_val_eq ?_
  show (a.bv &&& b.bv).toInt = 0
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [h1, h2]; norm_num), h1, h2]; rfl
end
theorem entry_read (w : Table) (z j : Usize) (hz : z.val < 9) (hj : j.val < 3) {β : Type} (f : I64 → Result β) {P : β → Prop}
    (h : ∀ u : I64, u.val = entry w z.val j.val → f u ⦃ P ⦄) : (do let a ← Array.index_usize w z; let u ← Array.index_usize a j; f u) ⦃ P ⦄ :=
  spec_bind (array_index w z (by simpa)) fun a ha => spec_bind (array_index a j (by simpa)) fun u hu => h u (by rw [hu, ha]; rfl)
theorem entry_set (w : Table) (z j : Usize) (hz : z.val < 9) (hj : j.val < 3) (u : I64) (a b : ℕ) :
    entry (w.set z ((w.val[z.val]!).set j u)) a b = if a = z.val ∧ b = j.val then u.val else entry w a b := by
  unfold entry
  rw [Array.set_val_eq, get_set _ _ _ _ (by simpa)]
  by_cases c : a = z.val
  · rw [if_pos c, Array.set_val_eq, get_set _ _ _ _ (by simpa), c]
    by_cases d : b = j.val <;> simp [d]
  · simp [c]
/-- One term of the part that sets with several signers cover. -/
def term (ρ : Row) (n t z j : ℕ) : ℤ := many ρ n z j * ((t - 1).choose (j - 1) * (m ρ - t).choose (z - j) : ℕ)
theorem covered_row (h : Pre x ρ) {n} (s : Solved ρ n) (w : Table) (hw : ∀ z < 9, ∀ j < 3, j ≠ 0 → entry w z j = many ρ n (z + 1) (j + 1))
    (t z e : Usize) (ht : 1 ≤ t.val ∧ t.val ≤ m ρ) (hz : 2 ≤ z.val ∧ z.val ≤ 3) (he : e.val = z.val + 1) (sum : I64)
    (hs : |sum.val| ≤ 2 ^ 50 * z.val) : groups.class.Class.covered_loop0_loop0 ⟨2#usize, e⟩ x w t sum z
      ⦃ r => r.val = sum.val + ∑ j ∈ Ico 2 (z.val + 1), term ρ n t.val z.val j ∧ |r.val| ≤ 2 ^ 50 * (z.val + 1 : ℕ) ⦄ := by
  have := h.three.ranges
  have := @usize_big
  unfold groups.class.Class.covered_loop0_loop0
  refine index_loop _ (fun k (r : I64) => 2 ≤ k ∧ r.val = sum.val + ∑ j ∈ Ico 2 k, term ρ n t.val z.val j ∧
    |r.val| ≤ 2 ^ 50 * z.val + 2 ^ 47 * k) _ _ _ _ (by simp; omega) ⟨by simp, by simp, by simp; omega⟩ ?_ ?_
  · rintro j it it' r hj en ⟨h1, h2, h3⟩
    simp only [groups.class.Class.covered_loop0_loop0.body, en, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    refine entry_read w i i1 (by omega) (by omega) _ fun u hu => ?_
    rw [hw _ (by omega) _ (by omega) (by omega), hi, hi1, Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at hu
    step as ⟨i3, h3'⟩
    step as ⟨i4, h4⟩
    refine spec_bind (choose_spec i3 i4 (by omega)) fun c1 e1 => spec_bind h.m fun i6 h6 => ?_
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    refine spec_bind (choose_spec i7 i8 (by omega)) fun c2 e2 => ?_
    have b1 : c1.val ≤ 256 := e1 ▸ choose_le (by omega)
    have b2 : c2.val ≤ 256 := e2 ▸ choose_le (by omega)
    have b3 : c1.val * c2.val ≤ 256 * 256 := Nat.mul_le_mul b1 b2
    step as ⟨i10, h10⟩
    have e11 := to_i64 i10 (by omega)
    have bm := s.many z.val (by omega) j.val (by omega)
    have et : u.val * (UScalar.hcast .I64 i10).val = term ρ n t.val z.val j.val := by
      rw [hu, e11, h10, e1, e2, h3', h4, h7, h8, h6]; rfl
    have bt : 0 ≤ u.val * (UScalar.hcast .I64 i10).val ∧ u.val * (UScalar.hcast .I64 i10).val ≤ 2 ^ 31 * 65536 := by
      rw [hu, e11]
      exact ⟨mul_nonneg bm.1 (by positivity), mul_le_mul bm.2 (by omega) (by positivity) (by positivity)⟩
    rw [abs_le] at h3
    step as ⟨i12, h12⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by omega, by rw [hr, h12, et, h2, sum_Ico_succ_top h1, add_assoc], by rw [abs_le]; push_cast; omega⟩
  · rintro it it' r en ⟨-, h2, h3⟩
    simp only [groups.class.Class.covered_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, he ▸ h2, by rw [he] at h3; push_cast at h3 ⊢; omega⟩
theorem covered_spec (h : Pre x ρ) {n} (s : Solved ρ n) (w : Table) (hw : ∀ z < 9, ∀ j < 3, j ≠ 0 → entry w z j = many ρ n (z + 1) (j + 1))
    (t : Usize) (ht : 1 ≤ t.val ∧ t.val ≤ m ρ) : groups.class.Class.covered x w t
      ⦃ r => r.val = ∑ z ∈ Icc 2 (g₀ ρ), ∑ j ∈ Icc 2 z, term ρ n t.val z j ∧ |r.val| ≤ 2 ^ 52 ⦄ := by
  have := @usize_big
  unfold groups.class.Class.covered
  refine spec_bind h.small fun a ha => ?_
  step as ⟨b, hb⟩
  unfold groups.class.Class.covered_loop0
  refine index_loop _ (fun k (r : I64) => 2 ≤ k ∧ r.val = ∑ z ∈ Ico 2 k, ∑ j ∈ Ico 2 (z + 1), term ρ n t.val z j ∧
    |r.val| ≤ 2 ^ 50 * k) _ _ _ _ (by simp; omega) ⟨by simp, by simp, by simp⟩ ?_ ?_
  · rintro z it it' r hz en ⟨h1, h2, h3⟩
    simp only [groups.class.Class.covered_loop0.body, en, bind_tc_ok]
    step as ⟨e, he⟩
    refine spec_bind (covered_row h s w hw t z e ht (by omega) he r h3) fun r' ⟨a1, a2⟩ => (spec_ok _).2
      ⟨_, rfl, by omega, by rw [a1, h2, sum_Ico_succ_top (b := z.val) h1 fun z => ∑ j ∈ Ico 2 (z + 1), term ρ n t.val z j], a2⟩
  · rintro it it' r en ⟨-, h2, h3⟩
    simp only [groups.class.Class.covered_loop0.body, en, bind_tc_ok]
    rw [hb, ha] at h2 h3
    refine (spec_ok _).2 ⟨_, rfl, ?_, by push_cast at h3; omega⟩
    rw [h2, h.three.nums.2.2.2.2.1]; rfl
theorem lower_spec (h : Pre x ρ) (v : Slice I64) (hv : v.length = m ρ + 1) (a z : Usize) (ha : 1 ≤ a.val ∧ a.val ≤ m ρ) (hz : 1 ≤ z.val)
    (u : I64) (hu : |u.val| ≤ 2 ^ 45) (hb : ∀ t, a.val ≤ t → t ≤ m ρ → |(v.val[t]!).val| ≤ 2 ^ 45) :
    groups.class.Class.lower x v a z u ⦃ r => r.length = m ρ + 1 ∧ ∀ t, a.val ≤ t → t ≤ m ρ →
      (r.val[t]!).val = (v.val[t]!).val - u.val * kappa ρ z.val * (m ρ - t).choose (z.val - 1) ⦄ := by
  have := h.three.ranges
  have hv : v.val.length = m ρ + 1 := hv
  have kr := kappa_range h.three z.val
  unfold groups.class.Class.lower groups.class.Class.lower_loop
  refine spec_mono (fill_list (·.val) _ (fun t (y : I64) => y.val = (v.val[t]!).val - u.val * kappa ρ z.val * (m ρ - t).choose (z.val - 1))
    _ _ v (by simp; omega) (by simp) ?_ ?_) fun r hr => ⟨hr.1.trans hv, fun t h1 h2 => hr.2.1 t h1 (by simp; omega)⟩
  · intro t it it' r h0 ht en hl _ h2
    have ht : t.val ≤ m ρ := by simp at ht; omega
    simp only [groups.class.Class.lower_loop.body, en, bind_tc_ok, lift]
    refine spec_bind (h.kappa z) fun k ek => ?_
    have b1 : |u.val * k.val| ≤ (2 ^ 45 * 5 : ℕ) := Signed.mul_le (by exact_mod_cast hu) (by rw [ek, abs_le]; omega)
    have b1' := abs_le.1 b1
    step as ⟨i1, h1⟩
    refine spec_bind h.m fun i2 h2' => ?_
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (choose_spec i3 i4 (by omega)) fun c ec => ?_
    have bc : c.val ≤ 256 := ec ▸ choose_le (by omega)
    have e6 := to_i64 c (by omega)
    have b2 : |i1.val * (UScalar.hcast .I64 c).val| ≤ (2 ^ 45 * 5 * 256 : ℕ) := Signed.mul_le (h1 ▸ b1) (by rw [e6, abs_le]; omega)
    have b2' := abs_le.1 b2
    step as ⟨i7, h7⟩
    refine spec_bind (slice_index r t (by omega)) fun y hy => ?_
    rw [h2 _ (.inr le_rfl)] at hy
    have b3 := abs_le.1 (hb t.val h0 ht)
    rw [← hy] at b3
    step as ⟨i9, h9⟩
    step as ⟨r', hr⟩
    exact ⟨_, i9, by rw [h9, h7, h1, e6, ec, ek, h3, h4, h2', hy], by rw [hr]; simp, rfl⟩
  · intro it it' r en
    unfold groups.class.Class.lower_loop.body
    simp [en]
end Refine.RimeEarned.Groups
