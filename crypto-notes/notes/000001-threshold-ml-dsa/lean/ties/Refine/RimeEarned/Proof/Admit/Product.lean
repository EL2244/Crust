import Refine.RimeEarned.Proof.Cholesky
/-! # Products with 63 leading bits -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Adm
open Chol
def timesStep (p : ℕ × ℤ) (y : ℕ) : ℕ × ℤ := let s := (p.1 * y).size - 63; ((p.1 * y) >>> s, p.2 + s)
theorem product_eq (l : List ℕ) : product l = l.foldl timesStep (2 ^ 62, -62) := rfl
/-- p holds P, whose first part has 63 bits and whose exponent has size at most b. -/
def IsProduct (p : admit.Product) (P : ℕ × ℤ) (b : ℕ) : Prop :=
  p.v.val = P.1 ∧ p.x.val = P.2 ∧ 2 ^ 62 ≤ P.1 ∧ P.1 < 2 ^ 63 ∧ |P.2| ≤ b
theorem size_log {n : ℕ} (h : n ≠ 0) : n.size = Nat.log 2 n + 1 :=
  le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _)) (Nat.lt_size.2 (Nat.pow_log_le_self 2 h))
theorem leading128 (x : U128) : (core.num.U128.leading_zeros x).val = 128 - x.val.size := by
  have hs : Nat.size x.val ≤ 128 := Nat.size_le.2 x.bv.isLt
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
  · next h =>
    have e := size_log (n := x.val) fun e => h (BitVec.eq_of_toNat_eq e)
    show (128 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
    omega
theorem leading64 (x : U64) : (core.num.U64.leading_zeros x).val = 64 - x.val.size := by
  have hs : Nat.size x.val ≤ 64 := Nat.size_le.2 x.bv.isLt
  show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
  split
  · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
  · next h =>
    have e := size_log (n := x.val) fun e => h (BitVec.eq_of_toNat_eq e)
    show (64 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
    omega
theorem top_bits {w : ℕ} (h : 2 ^ 62 ≤ w) : 2 ^ 62 ≤ w >>> (w.size - 63) ∧ w >>> (w.size - 63) < 2 ^ 63 := by
  have a : 62 < w.size := Nat.lt_size.2 h
  have b : 2 ^ (w.size - 1) ≤ w := Nat.lt_size.1 (by omega)
  have c : w < 2 ^ w.size := Nat.lt_size_self w
  rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← pow_add]
  exact ⟨by rwa [show 62 + (w.size - 63) = w.size - 1 by omega], by rwa [show 63 + (w.size - 63) = w.size by omega]⟩
theorem wide_u64 (x : U64) : lift (core.convert.num.FromU128U64.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
theorem wide_u32 (x : U32) : lift (core.convert.num.FromU128U32.from x) ⦃ y => y.val = x.val ⦄ := by simp [lift]
theorem admit_times_spec {p P b} (h : IsProduct p P b) (hb : b < 2 ^ 40) (y : U64) (hy : 0 < y.val) :
    admit.times p y ⦃ (IsProduct · (timesStep P y.val) (b + 64)) ⦄ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold admit.times
  refine spec_bind (wide_u64 _) fun i hi => ?_
  refine spec_bind (wide_u64 _) fun i1 hi1 => ?_
  have y1 : y.val < 2 ^ 64 := y.hBounds
  have w1 : P.1 * y.val < 2 ^ 63 * 2 ^ 64 := Nat.mul_lt_mul'' h4 y1
  have w0 : 2 ^ 62 ≤ P.1 * y.val := h3.trans (Nat.le_mul_of_pos_right _ hy)
  refine spec_bind (U128.mul_spec (by rw [hi, hi1, h1]; scalar_tac)) fun w hw => ?_
  rw [hi, hi1, h1] at hw
  have s0 : 62 < w.val.size := Nat.lt_size.2 (by omega)
  have s1 : w.val.size ≤ 127 := Nat.size_le.2 (by omega)
  have lz := leading128 w
  have t := top_bits (w := w.val) (by omega)
  have h5' := abs_le.1 h5
  simp only [lift, bind_tc_ok]
  refine spec_bind (U32.sub_spec (by scalar_tac)) fun s hs => ?_
  have es : s.val = w.val.size - 63 := by scalar_tac
  step as ⟨i3, hi3⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  rw [es] at hi3 hi5
  rw [← hi3] at t
  have e4 : (UScalar.cast .U64 i3).val = i3.val := by scalar_tac
  refine ⟨by rw [timesStep, ← hw, ← hi3, ← e4], by rw [timesStep, ← hw, hi6, h2, hi5], ?_⟩
  rw [timesStep, ← hw, ← hi3, abs_le]
  dsimp only
  omega
theorem times_all_spec {p P b} (h : IsProduct p P b) (y : Slice U64) (hb : b + 64 * y.length < 2 ^ 40) (hy : ∀ e ∈ nats y.val, 0 < e) :
    admit.times_all p y ⦃ (IsProduct · ((nats y.val).foldl timesStep P) (b + 64 * y.length)) ⦄ := by
  unfold admit.times_all admit.times_all_loop
  have e : y.len.val = y.val.length := by simp
  refine index_loop _ (fun j s => IsProduct s (((nats y.val).take j).foldl timesStep P) (b + 64 * j)) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' s hi en hs
    rw [e] at hi
    simp only [admit.times_all_loop.body, en, bind_tc_ok]
    step as ⟨u, hu⟩
    have hi' : i.val < (nats y.val).length := by simpa using hi
    have eu : u.val = (nats y.val)[i.val] := by rw [hu]; simp [nats]
    have : y.length = y.val.length := rfl
    refine spec_bind (admit_times_spec hs (by omega) u (eu ▸ hy _ (List.getElem_mem hi'))) fun p1 h1 => ?_
    rw [spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi', List.foldl_append, ← eu]
    exact h1
  · intro it it' s en hs
    simp only [admit.times_all_loop.body, en, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rwa [e, List.take_of_length_le (by simp)] at hs
theorem unit_spec : admit.UNIT ⦃ (IsProduct · (2 ^ 62, -62) 62) ⦄ := by
  unfold admit.UNIT
  step as ⟨i, hi⟩
  rw [shl64 _ (by norm_num)] at hi
  exact ⟨hi, by simp, by norm_num, by norm_num, by norm_num⟩
theorem scaled_le {u v : ℕ} (hu : 2 ^ 62 ≤ u ∧ u < 2 ^ 63) (hv : 2 ^ 62 ≤ v ∧ v < 2 ^ 63) (a b : ℤ) :
    (u : ℚ) * 2 ^ a ≤ v * 2 ^ b ↔ a < b ∨ (b = a ∧ u ≤ v) := by
  have key : ∀ {u v : ℕ} {a b : ℤ}, u < 2 ^ 63 → 2 ^ 62 ≤ v → a < b → (u : ℚ) * 2 ^ a < v * 2 ^ b := by
    intro u v a b hu hv h
    have p : (0 : ℚ) < 2 ^ a := by positivity
    have q : (2 : ℚ) ^ (a + 1) ≤ 2 ^ b := zpow_le_zpow_right₀ (by norm_num) h
    rw [zpow_add_one₀ (by norm_num)] at q
    have hu' : (u : ℚ) < 2 ^ 63 := by exact_mod_cast hu
    have hv' : (2 : ℚ) ^ 62 ≤ v := by exact_mod_cast hv
    calc (u : ℚ) * 2 ^ a < 2 ^ 63 * 2 ^ a := by gcongr
      _ = 2 ^ 62 * (2 ^ a * 2) := by ring
      _ ≤ v * 2 ^ b := by gcongr
  rcases lt_trichotomy a b with c | rfl | c
  · simp [c, (key hu.2 hv.1 c).le]
  · have p : (0 : ℚ) < 2 ^ a := by positivity
    simp [p]
  · simp [c.not_gt, c.ne, (key hv.2 hu.1 c).not_ge]
theorem reaches_spec (v : U64) (x : I64) (fm : U64) (y : I64) (hv : 2 ^ 62 ≤ v.val ∧ v.val < 2 ^ 63) (hf : 0 < fm.val ∧ fm.val < 2 ^ 62)
    (hy : |y.val| < 2 ^ 60) : admit.reaches v x fm y ⦃ r => (r = true ↔ (fm.val : ℚ) * 2 ^ y.val ≤ v.val * 2 ^ x.val) ⦄ := by
  unfold admit.reaches
  have lz := leading64 fm
  have s0 : 0 < fm.val.size := Nat.size_pos.2 hf.1
  have s1 : fm.val.size ≤ 62 := Nat.size_le.2 hf.2
  have a : 2 ^ (fm.val.size - 1) ≤ fm.val := Nat.lt_size.1 (by omega)
  have c : fm.val < 2 ^ fm.val.size := Nat.lt_size_self _
  have hy' := abs_lt.1 hy
  simp only [lift, bind_tc_ok]
  refine spec_bind (U32.sub_spec (by scalar_tac)) fun s hs => ?_
  have es : s.val = 63 - fm.val.size := by scalar_tac
  have r : 2 ^ 62 ≤ fm.val * 2 ^ s.val ∧ fm.val * 2 ^ s.val < 2 ^ 63 :=
    ⟨by rw [show 62 = fm.val.size - 1 + s.val by omega, pow_add]; gcongr, by rw [show 63 = fm.val.size + s.val by omega, pow_add]; gcongr⟩
  step as ⟨i1, h1⟩
  step as ⟨o, ho⟩
  have key : (fm.val : ℚ) * 2 ^ y.val ≤ v.val * 2 ^ x.val ↔ o.val < x.val ∨ (x.val = o.val ∧ fm.val * 2 ^ s.val ≤ v.val) := by
    rw [← scaled_le r hv, ho, h1, zpow_sub₀ (by norm_num), zpow_natCast]
    push_cast
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [key]
  split
  · next d => rw [spec_ok]; exact ⟨fun _ => .inl (by scalar_tac), fun _ => rfl⟩
  · next d =>
    have d : ¬ o.val < x.val := by scalar_tac
    split
    · next e =>
      step as ⟨i2, h2⟩
      have : i2.val = fm.val * 2 ^ s.val := by
        rw [h2, Nat.shiftLeft_eq, U64.size, U64.numBits]; exact Nat.mod_eq_of_lt (r.2.trans (by norm_num))
      simp only [decide_eq_true_eq, e, true_and]
      scalar_tac
    · next e =>
      have e : ¬ x.val = o.val := fun f => e (by scalar_tac)
      simp [d, e]
end Adm
end Refine.RimeEarned
