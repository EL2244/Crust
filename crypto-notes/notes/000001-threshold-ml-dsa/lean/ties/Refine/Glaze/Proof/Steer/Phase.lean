import Refine.Glaze.Proof.Steer.Base
/-! # Phases, and loops on rows -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)
namespace Tab

theorem slice_get {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem widen32 (x : U32) : (UScalar.hcast IScalarTy.I64 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits, UScalarTy.numBits] at *; omega)
theorem phase_range (v : ℤ) : 0 ≤ phase v ∧ phase v < 2 ^ 16 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
theorem coarse_range (v : ℤ) : 0 ≤ coarse v ∧ coarse v < 256 := ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
theorem coarse_congr {v w : ℤ} (h : v % 2 ^ 16 = w % 2 ^ 16) : coarse v = coarse w := by unfold coarse; omega
theorem phase_spec (x : I64) (h0 : 0 ≤ x.val) (h : x.val < q) : steer.phase x ⦃ r => (r.val : ℤ) = phase x.val ⦄ := by
  have hQ := Q_val
  rw [q_eq] at h
  unfold steer.phase
  step as ⟨i, ei⟩
  have ei' : i.val = x.val * 2 ^ 16 := by
    rw [ei, Int.shiftLeft_eq]
    exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
  step as ⟨i1, e1⟩
  have e1' : i1.val = 4190208 := by rw [e1, hQ]; decide
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have e3' : i3.val = i2.val / 8380417 := by rw [e3, hQ]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [IScalar.hcast_val_eq, phase, q_eq, e3', e2, ei', e1']
  show ((((x.val * 2 ^ 16 + 4190208) / 8380417 % 2 ^ 16).toNat : ℕ) : ℤ) = (x.val * 2 ^ 16 + 4190208) / 8380417 % 2 ^ 16
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
theorem coarse_word (v : U16) : steer.coarse v ⦃ r => (r.val : ℤ) = coarse v.val ⦄ := by
  unfold steer.coarse
  simp only [lift, bind_tc_ok]
  step as ⟨i1, e1⟩
  rw [UScalar.cast_val_eq, e1, core.num.U16.wrapping_add_val_eq, Nat.shiftRight_eq_div_pow, coarse]
  simp only [UScalar.size, UScalarTy.numBits]
  show ((((v.val + 8) % 2 ^ 16 / 2 ^ 4 % 2 ^ 8 : ℕ)) : ℤ) = _
  omega
theorem add16 (x y : U16) : ((core.num.U16.wrapping_add x y).val : ℤ) = (x.val + y.val) % 2 ^ 16 := by
  rw [core.num.U16.wrapping_add_val_eq]; simp only [UScalar.size, UScalarTy.numBits]; omega
theorem neg16 (y : U16) : ((core.num.U16.wrapping_sub 0#u16 y).val : ℤ) = (-(y.val : ℤ)) % 2 ^ 16 := by
  have := y.hBounds
  rw [core.num.U16.wrapping_sub_val_eq]; simp only [UScalar.size, UScalarTy.numBits] at *
  show (((0 + (2 ^ 16 - y.val)) % 2 ^ 16 : ℕ) : ℤ) = _
  omega
/-- The part of a laid-out row from place 256 - e on is the product with X^e. -/
theorem lay_turn (f : ℕ → ℤ) (e i : ℕ) (he : e < 256) (hi : i < 256) : lay f (256 - e + i) = turn f e i := by
  unfold lay turn
  by_cases c : e ≤ i
  · rw [if_neg (by omega), if_pos (by omega), if_pos c, show 256 - e + i - 256 = i - e by omega]
  · rw [if_pos (by omega), if_neg c, show 256 - e + i = i + 256 - e by omega]
theorem from_spec {T : Type} [Inhabited T] (a : Std.Array T 768#usize) (i : Usize) (h : i.val ≤ 256) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨i⟩ a.to_slice ⦃ s =>
      256 ≤ s.val.length ∧ ∀ j < 256, s.val[j]! = a.val[i.val + j]! ⦄ := by
  have la : a.val.length = 768 := a.property
  refine spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec _ _ (by simp; omega)) ?_
  rintro s ⟨es, -⟩
  have es : s.val = a.val.drop i.val := by simpa using es
  refine ⟨by rw [es, List.length_drop]; omega, fun j hj => ?_⟩
  rw [es, getElem!_pos _ j (by rw [List.length_drop]; omega), getElem!_pos a.val _ (by omega), List.getElem_drop]

/-- An inner loop that fills row k of v with words of values f, and leaves the other rows. -/
theorem fill_row {ty : Type} [Inhabited ty] (val : ty → ℤ) (f : ℕ → ℤ) (k : ℕ) (v : Vec (Std.Array ty 256#usize))
    (body : Span × Vec (Std.Array ty 256#usize) → Result (ControlFlow (Span × Vec (Std.Array ty 256#usize)) (Vec (Std.Array ty 256#usize))))
    (hk : k < v.val.length)
    (hs : ∀ (i : Usize) it it' (u : Vec (Std.Array ty 256#usize)) (hu : k < u.val.length), i.val < 256 → nextOf it = ok (some i, it') →
      body (it, u) ⦃ r => ∃ (u' : Vec _) (x : ty), r = cont (it', u') ∧ u'.val = u.val.set k (u.val[k].set i x) ∧ val x = f i.val ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (done u)) :
    loop body (⟨0#usize, 256#usize⟩, v) ⦃ u => u.val.length = v.val.length ∧
      (∀ i < 256, val (u.val[k]!).val[i]! = f i) ∧ ∀ k' ≠ k, ∀ i : ℕ, (u.val[k']!).val[i]! = (v.val[k']!).val[i]! ⦄ := by
  refine index_loop _ (fun n (u : Vec _) => u.val.length = v.val.length ∧ (∀ i < n, val (u.val[k]!).val[i]! = f i) ∧
    ∀ k' ≠ k, ∀ i : ℕ, (u.val[k']!).val[i]! = (v.val[k']!).val[i]!) _ _ _ _ (by simp) ⟨rfl, nofun, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro i it it' u hi e ⟨a1, a2, a3⟩
    have hi : i.val < 256 := hi
    refine spec_mono (hs i it it' u (a1 ▸ hk) hi e) ?_
    rintro _ ⟨u', x, rfl, eu, ex⟩
    refine ⟨_, rfl, by rw [eu, List.length_set, a1], fun j hj => ?_, fun k' c j => ?_⟩
    · rw [eu, row_set _ _ _ _ hi]
      by_cases c : j = i.val
      · rw [if_pos ⟨rfl, c⟩, ex, c]
      · rw [if_neg (fun h => c h.2)]; exact a2 j (by omega)
    · rw [eu, row_set _ _ _ _ hi, if_neg (fun h => c h.1)]; exact a3 k' c j
  · rintro it it' u e ⟨a1, a2, a3⟩
    rw [hd it it' u e]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, a3⟩

end Tab
end Refine.Glaze.Steer
