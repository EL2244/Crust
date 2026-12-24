import Refine.RimeWider.Proof.Share.Base
/-! # Loops that write a run of words -/
noncomputable section
namespace Refine.RimeWider.Share
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open Finset (range)
open AllLive.Tie (get_set slice_index vec_index slice_range)

/-- A loop whose turn c writes place a + c of a list with a value that meets P c, in any holder of lists. -/
theorem write_run {T σ β : Type} [Inhabited T] (v : σ → List T) (J : σ → Prop) (out : β → List T)
    (body : Span × σ → Result (ControlFlow (Span × σ) β)) (P : ℕ → T → Prop) (a : ℕ) (b : Usize) (s : σ)
    (hb : a + b.val ≤ (v s).length) (h0 : J s)
    (hs : ∀ (i : Usize) it it' (x : σ), i.val < b.val → nextOf it = ok (some i, it') → J x → (v x).length = (v s).length →
      (v x)[a + i.val]! = (v s)[a + i.val]! →
      body (it, x) ⦃ r => ∃ y u, P i.val u ∧ v y = (v x).set (a + i.val) u ∧ J y ∧ r = cont (it', y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => ∃ y, r = done y ∧ out y = v x ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => (out r).length = (v s).length ∧ (∀ c < b.val, P c (out r)[a + c]!) ∧
      ∀ j, j < a ∨ a + b.val ≤ j → (out r)[j]! = (v s)[j]! ⦄ := by
  refine index_loop body (fun k x => J x ∧ (v x).length = (v s).length ∧ (∀ c < k, P c (v x)[a + c]!) ∧
    ∀ j, j < a ∨ a + k ≤ j → (v x)[j]! = (v s)[j]!) _ _ b s (by simp) ⟨h0, rfl, fun c h => by simp at h, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨hj, hl, h1, h2⟩
    refine spec_mono (hs i it it' x hi e hj hl (h2 _ (Or.inr le_rfl))) ?_
    rintro _ ⟨y, u, hu, hy, jy, rfl⟩
    refine ⟨_, rfl, jy, by rw [hy, List.length_set, hl], fun c hc => ?_, fun j hj => ?_⟩
    · rw [hy, get_set _ _ _ _ (by omega)]
      split_ifs with c'
      · obtain rfl : c = i.val := by omega
        exact hu
      · exact h1 c (by omega)
    · rw [hy, get_set _ _ _ _ (by omega), if_neg (by omega), h2 j (by omega)]
  · rintro it it' x e ⟨-, hl, h1, h2⟩
    refine spec_mono (hd it it' x e) ?_
    rintro _ ⟨y, rfl, hy⟩
    exact ⟨y, rfl, by rw [hy]; exact hl, by rw [hy]; exact h1, by rw [hy]; exact h2⟩

theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem from64 (x : I64) : (core.convert.num.FromI128I64.from x).val = x.val := by simp
theorem from32 (x : I32) : (core.convert.num.FromI64I32.from x).val = x.val := by simp
theorem mul128 (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : x * y ⦃ z => z.val = x.val * y.val ⦄ := by
  have := abs_lt.1 h
  exact IScalar.mul_spec (by scalar_tac) (by scalar_tac)
theorem add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : x + y ⦃ z => z.val = x.val + y.val ⦄ := by
  have := abs_lt.1 h
  exact IScalar.add_spec (by scalar_tac) (by scalar_tac)
theorem plus64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : x + y ⦃ z => z.val = x.val + y.val ⦄ := by
  have := abs_lt.1 h
  exact IScalar.add_spec (by scalar_tac) (by scalar_tac)
theorem down64 (x : I128) : (IScalar.cast .I64 x).val = x.val.bmod (2 ^ 64) := by
  rw [IScalar.cast_val_eq]; rfl
theorem wd_part {ty : IScalarTy} (l : List (IScalar ty)) (a n c : ℕ) (h : c < n) : wd ((l.drop a).take n) c = wd l (a + c) := by
  rw [wd, AllLive.Tie.range_get _ _ _ _ h]; rfl
theorem abs32 (x : I32) : |x.val| ≤ 2 ^ 31 := by
  have : -2 ^ 31 ≤ x.val ∧ x.val < 2 ^ 31 := x.hBounds
  rw [abs_le]; omega
theorem abs64 (x : I64) : |x.val| ≤ 2 ^ 63 := by
  have : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := x.hBounds
  rw [abs_le]; omega
/-- A vector of n zero words. -/
theorem zeros_spec {ty : IScalarTy} (inst : core.clone.Clone (IScalar ty)) (hc : ∀ x, inst.clone x = ok x) (z : IScalar ty)
    (hz : z.val = 0) (n : Usize) : alloc.vec.from_elem inst z n ⦃ v => v.val.length = n.val ∧ ∀ c < n.val, wd v.val c = 0 ⦄ := by
  refine spec_mono (alloc.vec.from_elem_spec _ _ n (hc z)) fun v h => ⟨by rw [h.1, List.length_replicate], fun c c' => ?_⟩
  rw [wd, h.1, AllLive.Tie.replicate_get _ _ _ c', hz]
end Refine.RimeWider.Share
