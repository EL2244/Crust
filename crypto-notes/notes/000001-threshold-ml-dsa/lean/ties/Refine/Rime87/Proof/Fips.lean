import Refine.Rime87.Proof.Frame
import Refine.Rime87.Proof.Transform
import Refine.Gauss.Proof.Base
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Round
import Common.Tools.Challenge
/-! # fips.rs: reduction mod q, the matrix and its product, SampleInBall and Power2Round -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Rust.Scalar
open Common hiding fixed
open Refine.Mldsa (rq AllRed IsMatrix)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

/-- The number of nonzero coefficients. -/
def terms (c : Fin 256 → ℤ) : ℕ := (Finset.univ.filter fun k => c k ≠ 0).card
/-- A challenge: coefficients -1, 0 and 1, at most w of them nonzero. -/
def Chal (w : ℕ) (c : Poly) : Prop := (∀ k, |pz c k| ≤ 1) ∧ terms (pz c) ≤ w
/-- The matrix of the code is the model's A, in the transform. -/
def IsMat (a : mldsa.ring.Matrix) (A : Mat) : Prop :=
  Refine.Mldsa.IsMatrix a (Vector.ofFn fun r : Fin 8 => Vector.ofFn fun s : Fin 7 => Fips204.ntt (Vector.ofFn fun k => A r s k))
/-- The matrix in the transform. -/
abbrev hat (A : Mat) : Vector (Vector Fips204.Rq 7) 8 :=
  Vector.ofFn fun r : Fin 8 => Vector.ofFn fun s : Fin 7 => Fips204.ntt (Vector.ofFn fun k => A r s k)

theorem q_int : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]
theorem fips_q : fips.Q.val = 8380417 := by unfold fips.Q; rfl
theorem wrap32 {x : ℤ} (h : |x| < 2 ^ 31) : x.bmod (2 ^ 32) = x := by
  rw [abs_lt] at h; exact Int.bmod_eq_of_le (by omega) (by omega)
@[step] theorem freeze_spec (a : I32) : fips.freeze a ⦃ r => r.val = a.val % q ⦄ := by
  unfold fips.freeze
  have b : -2 ^ 31 ≤ a.val ∧ a.val < 2 ^ 31 := by scalar_tac
  step as ⟨i, hi, _⟩
  step as ⟨i1, h1, _⟩
  simp only [lift, bind_tc_ok]
  step as ⟨t, ht, _⟩
  step as ⟨s, hs, _⟩
  have h1 : i1.val = 2 ^ 21 := by rw [h1]; simp [I32.size, I32.numBits]; rfl
  rw [shr_eq] at hi ht
  rw [core.num.I32.wrapping_add_val_eq, wrap32 (by rw [abs_lt]; omega)] at ht
  have e : (core.num.I32.wrapping_sub a (core.num.I32.wrapping_mul t fips.Q)).val = a.val - t.val * 8380417 := by
    rw [core.num.I32.wrapping_sub_val_eq, core.num.I32.wrapping_mul_val_eq, fips_q, wrap32 (x := t.val * _) (by rw [abs_lt]; omega),
      wrap32 (by rw [abs_lt]; omega)]
  rw [shr_sign _ (by rfl), e] at hs
  rw [core.num.I32.wrapping_add_val_eq, (sign_and hs _).1, e, fips_q, q_int, wrap32 (by rw [abs_lt]; split_ifs <;> omega)]
  split_ifs <;> omega
theorem freeze_lt (x : ℤ) : 0 ≤ x % (q : ℕ) ∧ x % (q : ℕ) < (q : ℕ) := by rw [q_int]; omega
theorem cast_mod (x : ℤ) : ((x % (q : ℕ) : ℤ) : Fq) = x := ZMod.intCast_mod x q
@[step] theorem inverse_spec (d : U64) (h : d.val ∈ [1, 2, 6, 12, 60]) :
    fips.inverse d ⦃ r => 0 ≤ r.val ∧ r.val < q ∧ (r.val : Fq) = (d.val : Fq)⁻¹ ⦄ := by
  have key (x : ℤ) (n : ℕ) (e : (x : Fq) * (n : Fq) = 1) : (x : Fq) = (n : Fq)⁻¹ := eq_inv_of_mul_eq_one_left e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · obtain rfl : d = 1#u64 := UScalar.eq_of_val_eq h
    exact (spec_ok _).2 ⟨by decide, by decide, key _ _ (by decide +kernel)⟩
  · obtain rfl : d = 2#u64 := UScalar.eq_of_val_eq h
    exact (spec_ok _).2 ⟨by decide, by decide, key _ _ (by decide +kernel)⟩
  · obtain rfl : d = 6#u64 := UScalar.eq_of_val_eq h
    exact (spec_ok _).2 ⟨by decide, by decide, key _ _ (by decide +kernel)⟩
  · obtain rfl : d = 12#u64 := UScalar.eq_of_val_eq h
    exact (spec_ok _).2 ⟨by decide, by decide, key _ _ (by decide +kernel)⟩
  · obtain rfl : d = 60#u64 := UScalar.eq_of_val_eq h
    exact (spec_ok _).2 ⟨by decide, by decide, key _ _ (by decide +kernel)⟩
@[step] theorem power2round_spec (r : I32) (h : 0 ≤ r.val ∧ r.val < q) : fips.power2round r ⦃ x =>
    x.1.val = (high (fun _ : Fin (8 * 256) => (r.val : Fq)) 0).val ∧ x.2.val = low (fun _ : Fin (8 * 256) => (r.val : Fq)) 0 ⦄ := by
  unfold fips.power2round
  rw [q_int] at h
  refine spec_bind (IScalar.hcast_inBounds_spec .U32 r (by scalar_tac)) fun i hi => ?_
  refine spec_bind (Refine.Mldsa.power2round_spec i (by simp only [q]; omega)) ?_
  rintro ⟨a, b⟩ e
  simp only [Fips204.power2Round, Prod.mk.injEq, Fips204.d] at e
  have v : ((r.val : Fq).val : ℤ) = r.val := by rw [ZMod.val_intCast, q_int, Int.emod_eq_of_lt h.1 h.2]
  rw [show ((i.val : ℕ) : Fq) = (r.val : Fq) by rw [← hi]; simp, v] at e
  replace e : (a.val : ℤ) = (r.val - modpm r.val 8192) / 8192 ∧ b.val = modpm r.val 8192 := e
  have m : -4096 < modpm r.val 8192 ∧ modpm r.val 8192 ≤ 4096 := by unfold modpm; split_ifs <;> omega
  refine spec_bind (UScalar.hcast_inBounds_spec .I32 a (by scalar_tac)) fun c hc => (spec_ok _).2 ⟨?_, ?_⟩
  · simp only [high_form, v, Fin.val_ofNat, hc, e.1]; omega
  · simp only [low_form, v, e.2]

/-! ## Between signed words and residues -/
theorem signed_spec (a : Array U32 256#usize) (h : Refine.Mldsa.Red a) : fips.signed a ⦃ p => ∀ k < 256, co1 p k = (a.val[k]!).val ⦄ := by
  unfold fips.signed fips.signed_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = (a.val[k]!).val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' x _ hi e _ _
    unfold fips.signed_loop.body
    simp only [e, bind_tc_ok]
    have := h i.val hi
    refine spec_bind (array_index a i (by simpa using hi)) fun y hy => spec_bind (UScalar.hcast_inBounds_spec .I32 y
      (by rw [hy]; simp only [q] at this; scalar_tac)) fun z hz => ?_
    step as ⟨r, hr⟩
    exact ⟨z, by rw [hz, hy], by rw [hr]⟩
  · intro it it' x e
    unfold fips.signed_loop.body
    simp [e]
theorem residues_spec (p : Poly) : fips.residues p ⦃ a => ∀ k < 256, ((a.val[k]!).val : ℤ) = co1 p k % q ⦄ := by
  unfold fips.residues fips.residues_loop
  refine spec_mono (fill_loop _ (fun k (u : U32) => (u.val : ℤ) = co1 p k % q) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' x _ hi e _ _
    unfold fips.residues_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index p i (by simpa using hi)) fun y hy => spec_bind (freeze_spec y) fun z hz =>
      spec_bind (IScalar.hcast_inBounds_spec .U32 z (by rw [q_int] at hz; scalar_tac)) fun w hw => ?_
    step as ⟨r, hr⟩
    exact ⟨w, by rw [hw, hz, hy, co1], by rw [hr]⟩
  · intro it it' x e
    unfold fips.residues_loop.body
    simp [e]
theorem all_residues_spec (v : Slice Poly) (n : Usize) (out : Array (Array U32 256#usize) 7#usize) (hn : n.val ≤ 7)
    (hv : n.val ≤ v.val.length) : fips.all_residues v n out
    ⦃ r => ∀ s < n.val, ∀ k < 256, (((r.val[s]!).val[k]!).val : ℤ) = co1 v.val[s]! k % q ⦄ := by
  unfold fips.all_residues fips.all_residues_loop
  refine spec_mono (fill_loop _ (fun s (u : Array U32 256#usize) => ∀ k < 256, ((u.val[k]!).val : ℤ) = co1 v.val[s]! k % q) _ _ _
    (by simp) (by simpa using hn) ?_ ?_) fun r hr s hs => hr.1 s (Nat.zero_le _) hs
  · intro i it it' x _ hi e _ _
    unfold fips.all_residues_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v i (by omega)) fun y hy => spec_bind (residues_spec y) fun z hz => ?_
    step as ⟨r, hr⟩
    exact ⟨z, hy ▸ hz, by rw [hr]⟩
  · intro it it' x e
    unfold fips.all_residues_loop.body
    simp [e]
theorem all_signed_spec (w : Array (Array U32 256#usize) 8#usize) (n : Usize) (out : Slice Poly) (hn : n.val ≤ 8)
    (ho : n.val ≤ out.val.length) (hw : AllRed w.val n.val) : fips.all_signed w n out
    ⦃ r => r.val.length = out.val.length ∧ ∀ s < n.val, ∀ k < 256, co1 r.val[s]! k = ((w.val[s]!).val[k]!).val ⦄ := by
  unfold fips.all_signed fips.all_signed_loop
  refine spec_mono (fill_list (·.val) _ (fun s (u : Poly) => ∀ k < 256, co1 u k = ((w.val[s]!).val[k]!).val) _ _ out
    (by simp) ho ?_ ?_) fun r hr => ⟨hr.1, fun s hs => hr.2.1 s (Nat.zero_le _) hs⟩
  · intro i it it' x _ hi e h1 _ _
    unfold fips.all_signed_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index w i (by simp; omega)) fun y hy => spec_bind (signed_spec y (hy ▸ hw.2 i hi)) fun z hz => ?_
    step as ⟨r, hr⟩
    exact ⟨_, z, hy ▸ hz, by simp [hr], rfl⟩
  · intro it it' x e
    unfold fips.all_signed_loop.body
    simp [e]
theorem wipe_rows {N : Usize} (a : Array (Array U32 256#usize) N) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
    256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ :=
  Refine.Gauss.wipe_array _ (fun x => Refine.Gauss.wipe_array _ (fun _ => (spec_ok _).2 trivial) x) a

@[step] theorem mat_vec_spec (a : mldsa.ring.Matrix) {A : Mat} (ha : IsMat a A) (v out : Slice Poly) (hv : v.length = 7)
    (ho : out.length = 8) : fips.mat_vec a v out ⦃ r => IsVq 8 r.val (A.app (vq 7 v.val)) ⦄ := by
  unfold fips.mat_vec
  have ⟨hk, hl, _⟩ := ha
  refine spec_bind (all_residues_spec v a.l _ (by omega) (by scalar_tac)) fun hat h1 => ?_
  rw [hl] at h1
  step as ⟨s, back, s0, b0⟩
  have red : AllRed s.val 7 := ⟨by simp [s0], fun j hj k hk => by
    have := h1 j hj k hk; have := freeze_lt (co1 v.val[j]! k); rw [s0]; omega⟩
  refine spec_bind (Refine.Mldsa.vector_ntt_spec s a.l (hl ▸ red)) fun s1 ⟨r1, e1, l1, _⟩ => ?_
  rw [hl] at r1 e1
  have f1 : (back s1).to_slice.val = s1.val := by rw [b0, Array.val_to_slice, Array.from_slice_val _ _ (by simp [l1, s0])]
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  refine spec_bind (Refine.Mldsa.times_ntt_spec a _ _ _ ha (f1 ▸ r1) (by simp)) fun s4 ⟨r4, e4, l4, _⟩ => ?_
  have f4 (z : Array (Array U32 256#usize) 8#usize) : (z.from_slice s4).to_slice.val = s4.val := by
    rw [Array.val_to_slice, Array.from_slice_val _ _ (by simp [l4])]
  refine spec_bind (Refine.Mldsa.vector_intt_spec _ a.k (by rw [hk, f4]; exact r4)) fun s6 ⟨r6, e6, l6, _⟩ => ?_
  rw [hk] at r6 e6
  have f6 (z : Array (Array U32 256#usize) 8#usize) : (z.from_slice s6).val = s6.val := Array.from_slice_val _ _ (by simp [l6])
  refine spec_bind (all_signed_spec _ a.k out (by omega) (by scalar_tac) (by rw [hk, f6]; exact r6)) fun r ⟨lr, er⟩ => ?_
  rw [hk, f6] at er
  refine spec_bind (wipe_rows _) fun _ _ => spec_bind (wipe_rows _) fun _ _ => (spec_ok _).2 ⟨lr.trans ho, in_iff.2 ?_, ?_⟩
  · rw [lr.trans ho, coef_all (P := fun _ x => 0 ≤ x ∧ x < (q : ℕ))]
    intro l hl k hk
    rw [er l hl k hk]
    exact ⟨by positivity, by exact_mod_cast r6.2 l hl k hk⟩
  · rw [f4, e4, f1, e1] at e6
    have ap := Fips204.applied (Vector.ofFn fun r : Fin 8 => Vector.ofFn fun s : Fin 7 => Fips204.ntt (Vector.ofFn fun k => A r s k))
      (Refine.Mldsa.vq s.val 7)
    rw [← e6] at ap
    have fv : Fips204.flat (Refine.Mldsa.vq s.val 7) = vq 7 v.val := funext fun i => by
      have := h1 i.divNat i.divNat.isLt i.modNat i.modNat.isLt
      simp only [Fips204.flat, Refine.Mldsa.vq, rq, Fin.getElem_fin, Vector.getElem_ofFn, s0, vq, coef]
      rw [← Int.cast_natCast, this, cast_mod]; rfl
    funext i
    have := congrFun ap i
    simp only [fv, Fin.getElem_fin, Vector.getElem_ofFn, Fips204.ntt_get, Fips204.Ntt.intt_ntt] at this
    simp only [Fips204.flat, Refine.Mldsa.vq, rq, Fin.getElem_fin, Vector.getElem_ofFn] at this
    rw [vq, coef, er (i.val / 256) i.divNat.isLt (i.val % 256) i.modNat.isLt, Int.cast_natCast]
    refine this.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [show ∀ w : Fin 256 → Fq, (Vector.ofFn w).get = w from fun w => funext fun k => Vector.getElem_ofFn ..]
@[step] theorem entry_spec (a : mldsa.ring.Matrix) {A : Mat} (ha : IsMat a A) (r s : Usize) (hr : r.val < 8) (hs : s.val < 7) :
    fips.entry a r s ⦃ x => In1 0 q x ∧ ∀ k : Fin 256, (co1 x k : Fq) = A ⟨r.val, hr⟩ ⟨s.val, hs⟩ k ⦄ := by
  unfold fips.entry
  obtain ⟨red, e⟩ := ha.2.2.2.2 ⟨r.val, hr⟩
  refine spec_bind (array_index _ r (by simp; omega)) fun row h1 => spec_bind (array_index _ s (by simp; omega)) fun x h2 => ?_
  rw [h1] at h2
  refine spec_bind (Refine.Mldsa.intt_spec x (h2 ▸ red.2 s hs)) fun y ⟨ry, ey⟩ => spec_mono (signed_spec y ry) fun z hz =>
    ⟨fun k hk => ?_, fun k => ?_⟩
  · rw [hz k hk]; exact ⟨by positivity, by exact_mod_cast ry k hk⟩
  · have := congrArg (·[s.val]'hs) e
    simp only [Refine.Mldsa.vq, Fin.getElem_fin, Vector.getElem_ofFn, ← h2] at this
    rw [this, Fips204.intt_ntt] at ey
    have := congrArg (·[k.val]'k.isLt) ey
    simp only [rq, Vector.getElem_ofFn] at this
    rw [hz k k.isLt, Int.cast_natCast, this]
end Rime.Mldsa87.MaskedForm.Tie
