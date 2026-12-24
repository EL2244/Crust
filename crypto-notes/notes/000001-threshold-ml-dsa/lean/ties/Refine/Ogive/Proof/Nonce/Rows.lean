import Refine.Ogive.Proof.Nonce.Piece
import Refine.Ogive.Proof.Nonce.Round
/-! # The first part of a nonce, and the rounding of one row -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive Finset ControlFlow
open Common hiding fixed
open Fips204 (part)
set_option linter.unusedSectionVars false
open Rime.Tie (coef vec_index slice_index array_index)
open Refine.Mldsa (Poly SignedPoly Red)
open Rime.Lemmas.Sampler (bound)
open Fx
variable [X : ogive.Ext]

theorem nonce_first_spec {s : gauss.Planes} {v l : ℕ} (hp : Gauss.IsPlanes s (v, 1) l) (b : Slice U8) (hb : 8 * Gauss.words (v, 1) l ≤ b.length)
    (y : Slice SignedPoly) (hy : y.val.length = l) : nonce.first s b y ⦃ good y' => y'.val.length = l ∧ ∃ Y : ℕ → ℤ,
      (∀ p < 256 * l, coef y'.val p = Y p ∧ |Y p| ≤ bound v 1) ∧ planes v l (bytes b.val) = if good then some Y else none ⦄ := by
  have lb : b.length ≤ Usize.max := b.property
  unfold nonce.first
  refine spec_bind (Gauss.planes_words_spec hp) fun i ei => ?_
  step as ⟨w, _, lw⟩
  rw [wiped_new, bind_tc_ok]
  replace lw : w.val.length = Gauss.words (v, 1) l := ei ▸ lw
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec U64 => o.val.length = w.val.length ∧
    ∀ i < w.val.length, (o.val[i]!).val = num (bytes b.val) (8 * i) 8) ?_ fun o ⟨l2, e3⟩ => ?_
  · unfold nonce.first_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec U64) => o.val.length = w.val.length ∧
      ∀ i < k, (o.val[i]!).val = num (bytes b.val) (8 * i) 8) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' o hi e ⟨a1, a2⟩
      have hi : i.val < w.val.length := by simpa using hi
      simp only [nonce.first_loop.body, e, bind_tc_ok]
      step as ⟨s, back, b1, b2⟩
      step as ⟨i0, e0⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨s1, g1, g2⟩
      have l8 : s1.val.length = 8 := by have : s1.length = i2.val - i0.val := g2; simp only [Slice.length] at this; omega
      step as ⟨s2, g3⟩
      simp only [lift, bind_tc_ok]
      rw [← alloc.vec.Vec.index_mut_slice_index]
      refine spec_bind (vec_write o i (by omega)) ?_
      rintro ⟨a, bk⟩ ⟨-, hb⟩
      refine (spec_ok _).2 ⟨_, rfl, by simp [hb, a1], fun k hk => ?_⟩
      rw [hb, list_set _ _ _ _ (by omega)]
      split_ifs with c
      · rw [u64_from_le, b2, Array.from_slice_val _ _ (by rw [g3, l8]; rfl), g3, g1, c, num, Fips204.part, ← bytes_drop, ← bytes_take, e0, e2, e1]
        simp [List.slice]
      · exact a2 k (by omega)
    · rintro it it' o e ⟨a1, a2⟩
      simp only [nonce.first_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, by simpa using a2⟩
  rw [lw] at l2 e3
  refine spec_bind (Gauss.planes_sample_spec hp _ y (by rw [deref_val]; exact l2.ge) hy) ?_
  rintro ⟨g, y1⟩ ⟨a1, a2, a3⟩
  dsimp only at a1 a2 a3
  rw [deref_val] at a2 a3
  have e : Gauss.column (Gauss.words (v, 1) l) o.val = fun i p => decide (p < Gauss.words (v, 1) l) &&
      (num (bytes b.val) (8 * p) 8).testBit i := by
    funext i p
    unfold Gauss.column
    by_cases c : p < Gauss.words (v, 1) l
    · rw [e3 p c]
    · simp [c]
  rw [e] at a2 a3
  simp only [Std.uncurry_apply_pair, ct.open, bind_tc_ok, spec_ok]
  refine ⟨a1, _, fun p hp => ⟨(a3 _ (by omega) _ (by omega)).1, ?_⟩, ?_⟩
  · obtain ⟨c1, c2⟩ := a3 (p / 256) (by omega) (p % 256) (by omega)
    rw [c1] at c2
    exact c2
  · rw [a2, planes]
    generalize Gauss.fails _ _ _ _ _ = f
    cases f <;> rfl
omit X in
/-- A point and its noise stay in range. -/
theorem point_range {ρ : Row} (hρ : ρ ∈ rows) (hL : ρ.L ≠ 0) {u U : ℕ} {k : ℤ} (hu : u < 8380417) (h : ρ.round u U = some k) :
    (-(ρ.m : ℤ) ≤ k ∧ k < 2 * ρ.m) ∧ |ρ.point k - u| ≤ 2 ^ 21 := by
  have := round_range _ h
  have s : ρ.side ≤ 9 := by unfold Row.side; split <;> omega
  rw [abs_le]
  rcases (tame hρ).L with e | e | e | e
  · exact absurd e hL
  all_goals
    simp only [Row.point, Row.D, Row.m, e, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub, Nat.cast_ofNat, OfNat.ofNat_ne_zero,
      if_false] at this ⊢
    omega
omit X in
theorem nonce_or_zero (a b : U64) : (a ||| b).val = 0 ↔ a.val = 0 ∧ b.val = 0 := by rw [UScalar.val_or, Nat.or_eq_zero_iff]
theorem round_row_spec {y : round.Grid} {ρ : Row} (hρ : ρ ∈ rows) (hL : ρ.L ≠ 0) (hy : IsGrid y ρ) (u : Poly) (hu : Red u) (b : Slice U8)
    (hb : b.length = 3584) (k n) :
    nonce.round_row y u b k n ⦃ r => let f (i : ℕ) := ρ.round (u.val[i]!).val (num (bytes b.val) (14 * i) 14)
      (r.1 = true ↔ ∀ i < 256, (f i).isSome) ∧
      ∀ i < 256, ∀ v ∈ f i, (r.2.1.val[i]!).val = (v % ρ.m).toNat ∧ (r.2.2.val[i]!).val = ρ.point v - (u.val[i]!).val ⦄ := by
  have ok := (grids_ok ρ hρ hL).1
  have eC : nonce.COIN.val = 14 := by unfold nonce.COIN; rfl
  have := usize_big
  unfold nonce.round_row nonce.round_row_loop
  refine spec_bind (Pₘ := fun r : Array U32 256#usize × Array I32 256#usize × U64 =>
    let f (i : ℕ) := ρ.round (u.val[i]!).val (num (bytes b.val) (14 * i) 14)
    (r.2.2.val = 0 ↔ ∀ i < 256, (f i).isSome) ∧
      ∀ i < 256, ∀ v ∈ f i, (r.1.val[i]!).val = (v % ρ.m).toNat ∧ (r.2.1.val[i]!).val = ρ.point v - (u.val[i]!).val) ?_ ?_
  · refine index_loop _ (fun m (r : Array U32 256#usize × Array I32 256#usize × U64) =>
      let f (i : ℕ) := ρ.round (u.val[i]!).val (num (bytes b.val) (14 * i) 14)
      (r.2.2.val = 0 ↔ ∀ i < m, (f i).isSome) ∧
        ∀ i < m, ∀ v ∈ f i, (r.1.val[i]!).val = (v % ρ.m).toNat ∧ (r.2.1.val[i]!).val = ρ.point v - (u.val[i]!).val) _ _ _ _
      (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨k, n, failed⟩ hi e ⟨a1, a2⟩
      have hi : i.val < 256 := hi
      dsimp only at a1 a2
      simp only [nonce.round_row_loop.body, e, bind_tc_ok, lift]
      refine spec_bind (Mldsa.read_spec u i hi) fun w ew => ?_
      have lw : w.val < 8380417 := ew ▸ hu _ hi
      refine spec_bind (Usize.mul_spec (by rw [eC]; omega)) fun i3 e3 => ?_
      rw [eC] at e3
      refine spec_bind (coin_spec b i3 (by omega)) fun U ⟨eU, lU⟩ => ?_
      have e2 : (core.convert.num.FromU64U32.from w).val = w.val := by simp
      refine spec_bind (round_spec hy ok _ U (by rw [e2]; exact lw) lU) ?_
      rintro ⟨p, fail1⟩ hr
      simp only [Std.uncurry_apply_pair] at hr ⊢
      rw [e2, eU, e3, ew] at hr
      refine spec_bind (point_spec y p ⟨hy.points, ok.1.1, ok.1.2.1⟩ ⟨hy.step, ok.1.2.2.2.1⟩) ?_
      rintro ⟨pt, ix⟩ e6
      simp only [Std.uncurry_apply_pair] at e6 ⊢
      step as ⟨a, ea⟩
      refine spec_bind (Mldsa.read_spec u i hi) fun w' ew' => ?_
      step as ⟨a', ea'⟩
      refine ⟨_, rfl, ?_, fun m hm v hv => ?_⟩
      · dsimp only
        rw [nonce_or_zero, a1, Nat.forall_lt_succ_right]
        refine and_congr_right fun _ => ?_
        split at hr <;> simp_all
      · dsimp only
        rw [ea, ea', Mldsa.set_get _ _ _ _ hi, Mldsa.set_get _ _ _ _ hi]
        split_ifs with c
        · subst c
          have hv : _ = some v := hv
          obtain ⟨⟨r1, r2⟩, r3⟩ := point_range hρ hL (ew ▸ lw) hv
          rw [hv] at hr
          obtain ⟨-, hp⟩ := hr
          obtain ⟨e6, e7⟩ := e6 (by omega) (by omega)
          rw [hp] at e6 e7
          replace e6 : pt.val = ρ.point v := e6
          have e8 : (UScalar.hcast .I32 w').val = (u.val[i.val]!).val := by
            rw [UScalar.hcast_val_eq, ew']; exact bmod32 rfl (by rw [← ew]; omega)
          have r3 := abs_le.1 r3
          refine ⟨by rw [← e7]; rfl, ?_⟩
          rw [core.num.I32.wrapping_sub_val_eq, e6, e8]; exact bmod32 rfl (by omega)
        · exact a2 m (by omega) v hv
    · rintro it it' ⟨k, n, failed⟩ e hI
      simp only [nonce.round_row_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hI⟩
  · rintro ⟨k1, n1, failed⟩ ⟨a1, a2⟩
    simp only [Std.uncurry_apply_pair, ct.open, bind_tc_ok, spec_ok, decide_eq_true_eq]
    exact ⟨(by rw [← a1]; exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩), a2⟩
end Refine.Ogive
