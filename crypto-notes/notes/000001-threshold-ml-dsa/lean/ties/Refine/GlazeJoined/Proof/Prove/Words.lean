import Refine.GlazeJoined.Proof.Prove.Given
import Refine.Glaze.Proof.Fixed
/-! # Signed words and loops on signed ranges -/
noncomputable section
namespace Refine.GlazeJoined.Prover
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight rounded roundedUp)
open Glaze.Argument (After Fps used eval)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs

theorem step₂ {α β γ δ : Type} {x : Result (α × β)} {f : α × β → Result γ} {s : Option δ} {R : γ → δ → Prop}
    (h : x ⦃ (a : α) (b : β) => Runs (f (a, b)) s R ⦄) : Runs (x >>= f) s R := Runs.step (spec_mono h fun ⟨_, _⟩ h => h)
theorem bmod_id {x : ℤ} {n : ℕ} (h : |x| < 2 ^ n) : x.bmod (2 ^ (n + 1)) = x := by
  have := abs_lt.1 h
  have e : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 * 2 ^ n := by push_cast; ring
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem bmod_id' {x : ℤ} {n : ℕ} (h : -2 ^ n ≤ x ∧ x < 2 ^ n) : x.bmod (2 ^ (n + 1)) = x := by
  have e : ((2 ^ (n + 1) : ℕ) : ℤ) = 2 * 2 ^ n := by push_cast; ring
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact bmod_id h
theorem sub64 (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact bmod_id h
theorem mul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact bmod_id h
theorem add32 (x y : I32) (h : |x.val + y.val| < 2 ^ 31) : (core.num.I32.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I32.wrapping_add_val_eq]; exact bmod_id h
theorem mul32 (x y : I32) (h : |x.val * y.val| < 2 ^ 31) : (core.num.I32.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I32.wrapping_mul_val_eq]; exact bmod_id h
theorem add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I128.wrapping_add_val_eq]; exact bmod_id h
theorem sub128 (x y : I128) (h : |x.val - y.val| < 2 ^ 127) : (core.num.I128.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I128.wrapping_sub_val_eq]; exact bmod_id h
theorem bnd32 (x : I32) : -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 := x.hBounds
theorem bnd16 (x : I16) : -2 ^ 15 ≤ x.val ∧ x.val < 2 ^ 15 := x.hBounds
theorem bnd64 (x : I64) : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := x.hBounds
theorem neg_msb {ty} (x : IScalar ty) : x.val < 0 ↔ x.bv.msb = true := by
  rw [← IScalar.bv_toInt_eq, BitVec.toInt_neg_iff, BitVec.msb_eq_decide]
  have := ty.numBits_nonzero
  have e : 2 ^ ty.numBits = 2 * 2 ^ (ty.numBits - 1) := by rw [← pow_succ']; congr 1; omega
  simp only [decide_eq_true_eq]; omega
theorem or_neg {ty} (x y : IScalar ty) : (x ||| y).val < 0 ↔ x.val < 0 ∨ y.val < 0 := by
  simp only [neg_msb, IScalar.bv_or, BitVec.msb_or, Bool.or_eq_true]
theorem or_zero {ty} (x y : UScalar ty) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  rw [UScalar.val_or, Nat.or_eq_zero_iff]
theorem not_sign {ty} {s : IScalar ty} {c : Prop} [Decidable c] (h : s.val = if c then -1 else 0) : (~~~s).val = if ¬ c then -1 else 0 := by
  have b := Rust.Scalar.bv_of_sign h
  rw [← IScalar.bv_toInt_eq, IScalar.bv_not, b]
  by_cases k : c <;> simp [k, BitVec.toInt_allOnes, Nat.pos_of_ne_zero ty.numBits_nonzero]
theorem hcast_zero (x : I64) : (IScalar.hcast .U64 x).val = 0 ↔ x.val = 0 := by
  have := bnd64 x
  rw [IScalar.hcast_val_eq]
  simp only [UScalarTy.numBits]
  omega
theorem cast64 (x : I32) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact bmod_id' (bnd32 x)
theorem cast64' (x : I16) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact bmod_id' (bnd16 x)
theorem cast32 (x : I16) : (IScalar.cast .I32 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact bmod_id' (bnd16 x)
theorem cast128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact bmod_id' (bnd64 x)
/-- A mask of the k low bits keeps the remainder. -/
theorem and_low' {ty} (x m : IScalar ty) {k : ℕ} (hk : k < ty.numBits) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  obtain ⟨n, hn⟩ : ∃ n, ty.numBits = n + 1 := ⟨ty.numBits - 1, by omega⟩
  have p0 : 0 < 2 ^ k := by positivity
  have p1 : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p2 : 2 ^ ty.numBits = 2 * 2 ^ n := by rw [hn, pow_succ']
  have hm : m.bv.toNat = 2 ^ k - 1 := by
    have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
    have : m.bv.toNat < 2 ^ ty.numBits := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt x.bv.toNat p0
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
  have hd : (2 : ℤ) ^ k ∣ ((2 ^ ty.numBits : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) hk.le
  have e : x.bv.toInt % ((2 ^ ty.numBits : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ ty.numBits : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
  push_cast; rfl
theorem larger_spec (a b : I128) : glaze.fixed.larger a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold glaze.fixed.larger
  step as ⟨m, hm⟩
  have h := hm.val
  simp only [lift, bind_tc_ok, spec_ok]
  have e : (UScalar.hcast .I128 m).bv = m.bv := BitVec.setWidth_eq _
  split at h <;> rename_i c
  · have : m.bv = BitVec.allOnes _ := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_allOnes]; exact h)
    rw [max_eq_right (le_of_lt (by simpa using c))]
    exact congrArg IScalar.val ((IScalar.eq_equiv_bv_eq _ b).2 (by
      simp only [IScalar.bv_or, IScalar.bv_and, IScalar.bv_not, e, this, BitVec.not_allOnes]
      rw [BitVec.and_allOnes (x := b.bv), BitVec.and_zero (x := a.bv), BitVec.zero_or]))
  · have : m.bv = 0#_ := BitVec.eq_of_toNat_eq h
    rw [max_eq_left (by simpa using c)]
    exact congrArg IScalar.val ((IScalar.eq_equiv_bv_eq _ a).2 (by
      simp only [IScalar.bv_or, IScalar.bv_and, IScalar.bv_not, e, this, BitVec.not_zero]
      rw [BitVec.and_allOnes (x := a.bv), BitVec.and_zero (x := b.bv), BitVec.or_zero]))

/-- The instance steps by one on a signed type. -/
def Signed {ty} (inst : core.iter.range.Step (IScalar ty)) : Prop := ∀ it : core.ops.range.Range (IScalar ty),
  core.iter.range.IteratorRange.next inst it ⦃ (o : Option (IScalar ty)) (it' : core.ops.range.Range (IScalar ty)) =>
    (if it.start.val < it.end.val then o = some it.start ∧ it'.start.val = it.start.val + 1 else o = none ∧ it'.start = it.start) ∧ it'.end = it.end ⦄
theorem signed_of {ty} (inst : core.iter.range.Step (IScalar ty)) (e1 : ∀ a b, inst.partialOrdInst.lt a b = ok (decide (a.val < b.val)))
    (e2 : ∀ a, inst.cloneInst.clone a = ok a) (e3 : ∀ a, inst.forward_checked a 1#usize = core.iter.range.IScalarStep.forward_checked a 1#usize) :
    Signed inst := by
  intro it
  unfold core.iter.range.IteratorRange.next
  rw [e1, e2]
  by_cases h : it.start.val < it.end.val
  · have h1 : it.start.val + 1 ≤ IScalar.max ty := by scalar_tac
    simp only [h, decide_true, if_true, bind_tc_ok, e3]
    have key : core.iter.range.IScalarStep.forward_checked it.start 1#usize ⦃ o => ∃ n, o = some n ∧ n.val = it.start.val + 1 ⦄ := by
      unfold core.iter.range.IScalarStep.forward_checked
      rw [dif_pos (by simpa using h1)]
      exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    refine spec_bind key ?_
    rintro _ ⟨n, rfl, hn⟩
    simp [hn]
  · simp [h]
theorem signed32 : Signed core.iter.range.StepI32 := signed_of _ (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl
theorem signed128 : Signed core.iter.range.StepI128 := signed_of _ (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl
theorem signed_loop {ty σ β} {inst : core.iter.range.Step (IScalar ty)} (hi : Signed inst)
    (body : core.ops.range.Range (IScalar ty) × σ → Result (ControlFlow (core.ops.range.Range (IScalar ty) × σ) β)) (I : ℕ → σ → Prop)
    (post : β → Prop) (a b : IScalar ty) (n : ℕ) (ha : a.val = 0) (hb : b.val = n) (s : σ) (h0 : I 0 s)
    (hs : ∀ (i : IScalar ty) (k : ℕ) it it' s, i.val = k → k < n → core.iter.range.IteratorRange.next inst it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next inst it = ok (none, it') → I n s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => ((n : ℤ) - x.1.start.val).toNat) (fun x => x.1.end = b ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ k ≤ n ∧ I k x.2) _ _ _ ?_
    ⟨rfl, 0, ha, Nat.zero_le _, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, h2, h3, h4⟩
  dsimp only at h1 h2 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (hi it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ k it it' s h2 (by omega) e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, k + 1, by dsimp only; omega, by omega, h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show n = k by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

end Refine.GlazeJoined.Prover
