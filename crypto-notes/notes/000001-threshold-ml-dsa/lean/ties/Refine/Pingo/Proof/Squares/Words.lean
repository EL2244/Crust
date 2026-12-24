import Refine.Pingo.Proof.Base
import Refine.Mldsa.Proof.Wipe
/-! # Signed words and loops for the squares -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Rust.Scalar
namespace Sq
section
variable {α : Type} [Inhabited α] {N : Usize}
theorem get_spec (a : Std.Array α N) (i : Usize) (h : i.val < N.val) : Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun _ e => e.trans (getElem!_pos _ _ _).symm
theorem set_get (x : Std.Array α N) (i : Usize) (v : α) (j : ℕ) (hi : i.val < N.val) :
    (x.set i v).val[j]! = if j = i.val then v else x.val[j]! := by
  have hl : i.val < x.val.length := by have := x.property; omega
  simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases e : j = i.val
  · subst e; simp [hi]
  · rw [if_neg (Ne.symm e), if_neg e]
omit [Inhabited α] in
theorem upd_spec (a : Std.Array α N) (i : Usize) (v : α) (h : i.val < N.val) : Array.update a i v ⦃ x => x = a.set i v ⦄ :=
  Array.update_spec a i v (by simpa using h)
theorem rep_get (x : α) (j : ℕ) (hj : j < N.val) : (Array.repeat N x).val[j]! = x := by
  rw [Array.repeat_val, getElem!_pos (List.replicate N.val x) j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
end

section
variable {ty : IScalarTy} {c d : Prop} [Decidable c] [Decidable d]
theorem ieq {x y : IScalar ty} (h : x.bv = y.bv) : x = y := by cases x; cases y; cases h; rfl
theorem sign_not {s : IScalar ty} (h : s.val = if c then -1 else 0) : (~~~s).val = if ¬ c then -1 else 0 := by
  show (~~~s.bv).toInt = _
  have := Nat.pos_of_ne_zero ty.numBits_nonzero
  rw [bv_of_sign h]; by_cases hc : c <;> simp [hc, BitVec.toInt_allOnes, this]
theorem zero_or {x : IScalar ty} (h : x.val = 0) (y : IScalar ty) : (x ||| y).val = y.val ∧ (y ||| x).val = y.val := by
  have e : x.bv = 0 := BitVec.eq_of_toInt_eq (h.trans (by simp))
  show (x.bv ||| y.bv).toInt = _ ∧ (y.bv ||| x.bv).toInt = _
  simp [e]
theorem or_neg (x y : IScalar ty) : (x ||| y).val < 0 ↔ x.val < 0 ∨ y.val < 0 := by
  show (x.bv ||| y.bv).toInt < 0 ↔ x.bv.toInt < 0 ∨ y.bv.toInt < 0
  have := @BitVec.msb_or _ x.bv y.bv
  simp only [BitVec.msb_eq_toInt] at this
  rw [← decide_eq_decide, this, Bool.decide_or]
theorem sign_or {s t : IScalar ty} (h : s.val = if c then -1 else 0) (h' : t.val = if d then -1 else 0) :
    (s ||| t).val = if c ∨ d then -1 else 0 := by
  show (s.bv ||| t.bv).toInt = _
  have := Nat.pos_of_ne_zero ty.numBits_nonzero
  rw [bv_of_sign h, bv_of_sign h']; by_cases hc : c <;> by_cases hd : d <;> simp [hc, hd, BitVec.toInt_allOnes, this]
end

theorem toNat32 (x : I32) (h : 0 ≤ x.val) : (x.bv.toNat : ℤ) = x.val := by
  have h' : x.bv.toInt = x.val := rfl
  have : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h'
  split_ifs at h' <;> omega
/-- A multiple of 2^k takes a lower number by addition. -/
theorem or_add (x y : I32) (k : ℕ) (hx : 0 ≤ x.val) (hd : (2 : ℤ) ^ k ∣ x.val) (hy : 0 ≤ y.val) (hk : y.val < 2 ^ k)
    (hs : x.val + y.val < 2 ^ 31) : (x ||| y).val = x.val + y.val := by
  have ex := toNat32 x hx; have ey := toNat32 y hy
  obtain ⟨a, ha⟩ : 2 ^ k ∣ x.bv.toNat := by rw [← ex] at hd; exact_mod_cast hd
  have hl : y.bv.toNat < 2 ^ k := by rw [← ey] at hk; exact_mod_cast hk
  have e : (x.bv ||| y.bv).toNat = x.bv.toNat + y.bv.toNat := by
    rw [BitVec.toNat_or, ha, ← Nat.two_pow_add_eq_or_of_lt hl]
  show (x.bv ||| y.bv).toInt = _
  rw [BitVec.toInt_eq_toNat_cond, e, if_pos (by show _ < 2 ^ 32; omega)]; push_cast; omega
theorem b32 {x : ℤ} (h : -2 ^ 31 ≤ x) (h' : x < 2 ^ 31) : x.bmod (2 ^ 32) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem b64 {x : ℤ} (h : -2 ^ 63 ≤ x) (h' : x < 2 ^ 63) : x.bmod (2 ^ 64) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem neg32 (x : I32) (h : -2 ^ 31 < x.val) : core.num.I32.wrapping_neg x ⦃ r => r.val = -x.val ⦄ := by
  have := x.hBounds
  simp only [core.num.I32.wrapping_neg, spec_ok]
  show (-x.bv).toInt = _
  rw [BitVec.toInt_neg]; exact b32 (by show -2 ^ 31 ≤ -x.val; simp at this; omega) (by show -x.val < _; omega)
theorem sign32 (x : I32) : x >>> 31#i32 ⦃ r => r.val = if x.val < 0 then -1 else 0 ⦄ :=
  spec_mono (I32.ShiftRight_IScalar_spec x 31#i32 (by simp) (by simp)) fun _ e => e.1.trans (shr_sign x (k := 31) rfl)
theorem sign64 (x : I64) : x >>> 63#i32 ⦃ r => r.val = if x.val < 0 then -1 else 0 ⦄ :=
  spec_mono (I64.ShiftRight_IScalar_spec x 63#i32 (by simp) (by simp)) fun _ e => e.1.trans (shr_sign x (k := 63) rfl)
theorem half32 (x : I32) : x >>> 1#i32 ⦃ r => r.val = x.val / 2 ⦄ :=
  spec_mono (I32.ShiftRight_IScalar_spec x 1#i32 (by simp) (by simp)) fun _ e => e.1.trans (shr_eq x.val 1)
theorem bit32 (b : I32) (k : ℕ) (hb : b.val = k) (hk : k < 13) : 1#i32 <<< b ⦃ r => r.val = 2 ^ k ⦄ := by
  refine spec_mono (I32.ShiftLeft_IScalar_spec 1#i32 b (by omega) (by omega)) fun r e => e.1.trans ?_
  have : IScalar.toNat b = k := by simp [hb]
  have p : (2 : ℤ) ^ k ≤ 2 ^ 12 := pow_le_pow_right₀ (by norm_num) (by omega)
  have q : (0 : ℤ) < 2 ^ k := by positivity
  rw [this, Int.shiftLeft_eq, show I32.size = 2 ^ 32 by simp [I32.size, I32.numBits]]
  simp only [show (1#i32).val = 1 from rfl, one_mul]
  exact b32 (by omega) (by omega)

abbrev Down := core.iter.adapters.rev.Rev (core.ops.range.Range I32)
abbrev down (it : Down) := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) it
/-- A loop from 12 down to 0. I k s holds when k turns are left. -/
theorem down_loop {σ β : Type} (body : Down × σ → Result (ControlFlow (Down × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (s : σ)
    (h0 : I 13 s)
    (hs : ∀ (i : I32) (k : ℕ) it it' s, i.val = k → k < 13 → down it = ok (some i, it') → I (k + 1) s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I k s' ⦄)
    (hd : ∀ it it' s, down it = ok (none, it') → I 0 s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨⟨0#i32, 13#i32⟩⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => s.1.iter.end.val.toNat)
    (fun s => s.1.iter.start.val = 0 ∧ 0 ≤ s.1.iter.end.val ∧ s.1.iter.end.val ≤ 13 ∧ I s.1.iter.end.val.toNat s.2) _ _ _ ?_
    ⟨rfl, by simp, by simp, h0⟩
  rintro ⟨⟨a, b⟩, r⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  by_cases h : a.val < b.val
  · have one : ((1#usize).val : ℤ) ≤ b.val := by simp; omega
    have e : ∃ i : I32, i.val = b.val - 1 ∧ down ⟨⟨a, b⟩⟩ = ok (some i, ⟨⟨a, i⟩⟩) := by
      simp only [down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
        core.iter.range.IScalarStep.backward_checked, core.cmp.impls.PartialOrdI32.lt, bind_tc_ok, h, decide_true, if_true,
        dif_pos one]
      exact ⟨_, by simp, rfl⟩
    obtain ⟨i, e1, e2⟩ := e
    refine spec_mono (hs i i.val.toNat _ _ r (by omega) (by omega) e2 (by rwa [show i.val.toNat + 1 = b.val.toNat by omega])) ?_
    rintro _ ⟨s', rfl, h5⟩
    exact ⟨⟨h1, by show 0 ≤ i.val; omega, by show i.val ≤ 13; omega, h5⟩, by show i.val.toNat < b.val.toNat; omega⟩
  · have e : down ⟨⟨a, b⟩⟩ = ok (none, ⟨⟨a, b⟩⟩) := by
      simp [down, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.IScalarStep,
        core.cmp.impls.PartialOrdI32.lt, h]
    refine spec_mono (hd _ _ r e (by rwa [show b.val.toNat = 0 by omega] at h4)) ?_
    rintro _ ⟨y, rfl, h5⟩
    exact h5

abbrev Steps := core.iter.adapters.step_by.StepBy (core.ops.range.Range Usize)
abbrev range := core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize
theorem skip_spec (n : ℕ) : ∀ a b : Usize, a.val ≤ b.val →
    core.iter.adapters.step_by.skipN range ⟨a, b⟩ n ⦃ r => r.end = b ∧ r.start.val = min (a.val + n) b.val ⦄ := by
  induction n with
  | zero => intro a b h; simp [core.iter.adapters.step_by.skipN, h]
  | succ n ih =>
    intro a b h
    rw [core.iter.adapters.step_by.skipN]
    by_cases c : a.val < b.val
    · obtain ⟨⟨o, it⟩, e, h1, h2, h3⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨a, b⟩ c)
      dsimp only at h1 h2 h3; subst h1
      obtain ⟨a', b'⟩ := it
      dsimp only at h2 h3; subst h3
      simp only [e, bind_tc_ok]
      exact spec_mono (ih a' b' (by omega)) fun r hr => ⟨hr.1, by omega⟩
    · obtain ⟨⟨o, it⟩, e, h1, h2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨a, b⟩ (by simp; omega))
      subst h1 h2
      simp only [e, bind_tc_ok]
      simp; omega
/-- A loop over 0, w, 2 w and so on below b. I k s holds before the turn at k, and k is b after the last turn. -/
theorem step_loop {σ β : Type} (body : Steps × σ → Result (ControlFlow (Steps × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop)
    (a b w : Usize) (s : σ) (hw : 0 < w.val) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < b.val → core.iter.adapters.step_by.IteratorStepBy.next range it = ok (some i, it') →
      I i.val s → body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (min (i.val + w.val) b.val) s' ⦄)
    (hd : ∀ it it' s, core.iter.adapters.step_by.IteratorStepBy.next range it = ok (none, it') → I b.val s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) : loop body (⟨⟨a, b⟩, w⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => b.val - s.1.iter.start.val)
    (fun s => s.1.iter.end = b ∧ s.1.step_by = w ∧ s.1.iter.start.val ≤ b.val ∧ I s.1.iter.start.val s.2) _ _ _ ?_ ⟨rfl, rfl, hab, h0⟩
  rintro ⟨⟨⟨x, y⟩, z⟩, r⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4; subst h1 h2
  by_cases c : x.val < y.val
  · obtain ⟨⟨o, ⟨x', y'⟩⟩, e, h1, h2, h5⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨x, y⟩ c)
    dsimp only at h1 h2 h5; subst h1 h5
    obtain ⟨t, e', t1, t2⟩ := spec_imp_exists (skip_spec (z.val - 1) x' y' (by omega))
    refine spec_mono (hs x _ ⟨t, z⟩ r c (by simp only [core.iter.adapters.step_by.IteratorStepBy.next, e, bind_tc_ok, e']) h4) ?_
    rintro _ ⟨s', rfl, h6⟩
    exact ⟨⟨t1, rfl, by show t.start.val ≤ _; omega, by show I t.start.val s'; rwa [t2, show x'.val + (z.val - 1) = x.val + z.val by omega]⟩,
      by show _ - t.start.val < _ - x.val; omega⟩
  · obtain ⟨⟨o, it⟩, e, h1, h2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨x, y⟩ (by simp; omega))
    subst h1 h2
    refine spec_mono (hd _ ⟨⟨x, y⟩, z⟩ r (by simp only [core.iter.adapters.step_by.IteratorStepBy.next, e, bind_tc_ok])
      (by rwa [show y.val = x.val by omega])) ?_
    rintro _ ⟨v, rfl, h5⟩
    exact h5
end Sq

end Refine.Pingo
