import Refine.RimeWider.Proof.Keygen.Split
/-! # Small tools for the late rounds -/
noncomputable section
namespace Refine.RimeWider.Late
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (word_set word_at get_set slice_index vec_index allRed_of word_lt unpackAt_lt)

theorem whole_array {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok a.to_slice := rfl
theorem slice_ne (a b : Slice U8) : core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b =
    ok (!decide (a.val = b.val)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, slice_eq]
theorem eleven : params.L + params.K ⦃ n => n.val = 11 ⦄ := by rw [L_val, K_val]; step*
theorem zeros_spec (n : Usize) : alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) (Array.repeat 256#usize 0#u32) n
    ⦃ v => v.val.length = n.val ∧ ∀ p < 256 * n.val, word v.val p = 0 ⦄ := by
  refine spec_mono (AllLive.Tie.copies_spec core.clone.CloneU32 (fun _ => rfl) _ n) fun v hv => ⟨by rw [hv]; simp, fun p hp => ?_⟩
  rw [word, hv, AllLive.Tie.replicate_get _ _ _ (by omega)]
  have : (Array.repeat 256#usize 0#u32).val = List.replicate (256#usize).val 0#u32 := Array.repeat_val _ _
  rw [this, AllLive.Tie.replicate_get _ _ _ (show p % 256 < (256#usize).val by simp; omega)]; rfl
theorem shift_grid (grid : U32) (h : grid.val ≤ 10) : 1#u32 <<< grid ⦃ v => v.val = 2 ^ grid.val ⦄ := by
  step as ⟨a, ha, _⟩
  have : 2 ^ grid.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) h
  rw [ha, Nat.shiftLeft_eq]; simp only [U32.size, U32.numBits, UScalarTy.numBits]; simp; omega
/-- The code's inverse of 2^grid mod q. -/
theorem inverse_spec {β : Type} {k : U32 → Result β} {P : β → Prop} (grid : U32) (h : grid.val ≤ 10)
    (hk : ∀ y : U32, y.val < q → (y.val : Fq) = (2 ^ grid.val : Fq)⁻¹ → k y ⦃ P ⦄) :
    (do let i ← 1#u32 <<< grid; let i1 ← mldsa.ring.Q - 2#u32; let y ← group.power i i1; k y) ⦃ P ⦄ := by
  have hq := Refine.Mldsa.Q_val
  have : 2 ^ grid.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) h
  refine spec_bind (shift_grid grid h) fun i hi => ?_
  step as ⟨e, he⟩
  refine spec_bind (power_spec i e (by rw [hi]; unfold q; omega)) fun y ⟨y1, y2⟩ => hk y y1 ?_
  rw [y2, hi, show e.val = q - 2 by unfold q; omega, pow_inv]; push_cast; rfl
/-- The low bits of a signed word. -/
theorem low_bits (x m : I64) {k : ℕ} (hk : k ≤ 10) (h : m.val = 2 ^ k - 1) :
    ((IScalar.hcast .U32 (x &&& m)).val : ℤ) = x.val % 2 ^ k := by
  have e : (x &&& m).val = x.val % 2 ^ k := by
    have p0 : 0 < 2 ^ k := by positivity
    have p1 : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hk
    have hm : m.bv.toNat = 2 ^ k - 1 := by
      have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
      have : m.bv.toNat < 2 ^ 64 := m.bv.isLt
      rw [BitVec.toInt_eq_toNat_cond] at h'
      split_ifs at h' <;> omega
    have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    have hl := Nat.mod_lt x.bv.toNat p0
    show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
    have hd : (2 : ℤ) ^ k ∣ ((2 ^ 64 : ℕ) : ℤ) := by
      rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) (by omega)
    have e : x.bv.toInt % ((2 ^ 64 : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ 64 : ℕ) : ℤ) := by
      rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
    push_cast; rfl
  have p : (0 : ℤ) < 2 ^ k := by positivity
  have b : (2 : ℤ) ^ k ≤ 2 ^ 10 := pow_le_pow_right₀ (by norm_num) hk
  have := Int.emod_nonneg x.val p.ne'
  have := Int.emod_lt_of_pos x.val p
  rw [IScalar.hcast_val_eq, e]
  simp only [UScalarTy.numBits]
  omega
/-- A loop that keeps the first party from 1 to n that fails a test. -/
theorem first_loop (body : Stretch .U16 × U16 → Result (ControlFlow (Stretch .U16 × U16) U16)) (P : ℕ → Prop) (n : ℕ) (b : U16)
    (hb : b.val = n + 1)
    (hs : ∀ (j : U16) it it' (f : U16), 1 ≤ j.val → j.val ≤ n → core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (some j, it') →
      body (it, f) ⦃ r => r = cont (it', if f.val = 0 ∧ ¬ P j.val then j else f) ⦄)
    (hd : ∀ it it' f, core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (none, it') → body (it, f) ⦃ r => r = done f ⦄) :
    loop body (⟨1#u16, b⟩, 0#u16) ⦃ j => j.val = ((List.range' 1 n).find? (¬ P ·)).getD 0 ⦄ := by
  refine span_loop steps16 body (fun k f => f.val = ((List.range' 1 (k - 1)).find? (¬ P ·)).getD 0) _ _ _ _ (by simp) ?_ ?_
  · intro j it it' f h1 h2 e hf
    have h1 : 1 ≤ j.val := by simpa using h1
    refine spec_mono (hs j it it' f h1 (by omega) e) fun r hr => .inl ⟨_, hr, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := ⟨j.val - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel] at hf
    rw [hm, Nat.add_sub_cancel, first_succ, ← hf]
    dsimp only
    split_ifs <;> omega
  · intro it it' f e hf
    refine spec_mono (hd it it' f e) fun r hr => ⟨f, hr, ?_⟩
    rw [hf, hb]; simp
/-- A loop that joins the polynomials of y into those of t, one by one. -/
theorem polys_loop {σ : Type} (v : σ → List Poly) {β : Type} (out : σ → β) (body : Span × σ → Result (ControlFlow (Span × σ) β))
    (J : σ → Prop) (op : Fq → Fq → Fq) (y : List Poly) (s : σ) (hs : (v s).length = 6 ∧ AllRed (v s) 6) (h0 : J s)
    (step : ∀ (l : Usize) it it' x, l.val < 6 → nextOf it = ok (some l, it') → J x → (v x).length = 6 → Red (v x)[l.val]! →
      body (it, x) ⦃ r => ∃ x' a, r = cont (it', x') ∧ J x' ∧ v x' = (v x).set l.val a ∧ Red a ∧
        Refine.Mldsa.rq a = Vector.zipWith op (Refine.Mldsa.rq (v x)[l.val]!) (Refine.Mldsa.rq y[l.val]!) ⦄)
    (last : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done (out x) ⦄) :
    loop body (⟨0#usize, params.K⟩, s) ⦃ r => ∃ x, r = out x ∧ (v x).length = 6 ∧ AllRed (v x) 6 ∧
      fqs 6 (v x) = fun p => op (fqs 6 (v s) p) (fqs 6 y p) ⦄ := by
  rw [K_val]
  refine index_loop body (fun k x => J x ∧ (v x).length = 6 ∧ AllRed (v x) 6 ∧ ∀ l < 6, ∀ j < 256, (((v x)[l]!.val[j]!).val : Fq) =
    if l < k then op ((v s)[l]!.val[j]!).val (y[l]!.val[j]!).val else ((v s)[l]!.val[j]!).val) _ _ _ _ (by simp)
    ⟨h0, hs.1, hs.2, by simp⟩ ?_ ?_
  · rintro l it it' x hl e ⟨hJ, len, red, val⟩
    have hl : l.val < 6 := by simpa using hl
    refine spec_mono (step l it it' x hl e hJ len (red.2 _ hl)) ?_
    rintro _ ⟨x', a, rfl, hJ', ev, ra, ea⟩
    refine ⟨_, rfl, hJ', by rw [ev]; simp [len], ⟨by rw [ev]; simp [len], fun m hm => ?_⟩, fun m hm j hj => ?_⟩
    · rw [ev, get_set _ _ _ _ (by omega)]; split; exacts [ra, red.2 m hm]
    · rw [ev, get_set _ _ _ _ (by omega)]
      by_cases c : m = l.val
      · have k := congrArg (·[j]) ea
        simp only [Refine.Mldsa.rq, Vector.getElem_zipWith, Vector.getElem_ofFn] at k
        rw [if_pos c, k, c, val _ hl j hj, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self _)]
      · rw [if_neg c, val m hm j hj]; simp only [show m < l.val + 1 ↔ m < l.val by omega]
  · rintro it it' x e ⟨-, len, red, val⟩
    refine spec_mono (last it it' x e) fun r hr => ⟨_, hr, x, rfl, len, red, funext fun p => ?_⟩
    have hp := p.isLt
    simp only [fqs, word]
    rw [val _ (by omega) _ (by omega), if_pos (by simp; omega)]
end Refine.RimeWider.Late
