import Refine.RimeWider.Proof.Share.Base
/-! # Loops on the coefficients of large vectors -/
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
open AllLive.Tie (get_set slice_index vec_index add64 mul64 exact64)
open Refine.Mldsa (set_get)

theorem co_at {ty : IScalarTy} (v : List (Array (IScalar ty) 256#usize)) (l j : ℕ) (hj : j < 256) :
    co v (256 * l + j) = ((v[l]!).val[j]!).val := by
  rw [co, show (256 * l + j) / 256 = l by omega, show (256 * l + j) % 256 = j by omega]
theorem co_set (v : List Long) (l : ℕ) (i : Usize) (x : I64) (hl : l < v.length) (hi : i.val < 256) (p : ℕ) :
    co (v.set l ((v[l]!).set i x)) p = if p = 256 * l + i.val then x.val else co v p := by
  unfold co
  rw [get_set _ _ _ _ hl]
  by_cases c : p / 256 = l
  · rw [if_pos c, set_get _ _ _ _ (by simpa using hi), c]
    split_ifs <;> first | rfl | omega
  · rw [if_neg c, if_neg (by omega)]
/-- y differs from x in polynomial l alone, whose coefficients meet P. -/
def RowDone (P : ℕ → ℤ → Prop) (l : ℕ) (x y : List Long) : Prop :=
  y.length = 11 ∧ (∀ p, p / 256 = l → P p (co y p)) ∧ ∀ p, p / 256 ≠ l → co y p = co x p
section
variable {σ β : Type} (v : σ → List Long) (J : σ → Prop) (P : ℕ → ℤ → Prop)
/-- A loop that writes the coefficients of polynomial l in turn. -/
theorem row_loop (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (l : ℕ) (hl : l < 11) (s : σ) (h0 : J s)
    (h11 : (v s).length = 11)
    (hs : ∀ (j : Usize) it it' (x : σ), j.val < 256 → nextOf it = ok (some j, it') → J x → (v x).length = 11 →
      co (v x) (256 * l + j.val) = co (v s) (256 * l + j.val) → body (it, x) ⦃ r => ∃ y u, r = cont (it', y) ∧ J y ∧
        v y = (v x).set l (((v x)[l]!).set j u) ∧ P (256 * l + j.val) u.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, 256#usize⟩, s) ⦃ r => J r ∧ RowDone P l (v s) (v r) ⦄ := by
  refine index_loop body (fun k x => J x ∧ (v x).length = 11 ∧ (∀ j < k, P (256 * l + j) (co (v x) (256 * l + j))) ∧
    ∀ p, p < 256 * l ∨ 256 * l + k ≤ p → co (v x) p = co (v s) p) _ _ _ s (by simp) ⟨h0, h11, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro j it it' x hj e ⟨hJ, hx, h1, h2⟩
    have hj : j.val < 256 := by simpa using hj
    refine spec_mono (hs j it it' x hj e hJ hx (h2 _ (.inr le_rfl))) ?_
    rintro _ ⟨y, u, rfl, hJ', hy, hu⟩
    refine ⟨_, rfl, hJ', by rw [hy, List.length_set, hx], fun i hi => ?_, fun p hp => ?_⟩
    · rw [hy, co_set _ _ _ _ (by omega) hj]
      split_ifs with c
      · rw [c]; exact hu
      · exact h1 i (by omega)
    · rw [hy, co_set _ _ _ _ (by omega) hj, if_neg (by omega), h2 p (by omega)]
  · rintro it it' x e ⟨hJ, hx, h1, h2⟩
    refine spec_mono (hd it it' x e) fun _ h => ⟨x, h, hJ, hx, fun p hp => ?_, fun p hp => h2 p ?_⟩
    · have := h1 (p % 256) (by simp; omega)
      rwa [show 256 * l + p % 256 = p by omega] at this
    · simp; omega
/-- A loop that writes the eleven polynomials in turn. -/
theorem grid_loop (out : σ → β) (body : Span × σ → Result (ControlFlow (Span × σ) β)) (n : Usize) (hn : n.val = 11) (s : σ)
    (h0 : J s) (h11 : (v s).length = 11)
    (hs : ∀ (l : Usize) it it' (x : σ), l.val < 11 → nextOf it = ok (some l, it') → J x → (v x).length = 11 →
      (∀ p, p / 256 = l.val → co (v x) p = co (v s) p) →
      body (it, x) ⦃ r => ∃ y, r = cont (it', y) ∧ J y ∧ RowDone P l.val (v x) (v y) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done (out x) ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ y, r = out y ∧ J y ∧ (v y).length = 11 ∧ ∀ p < 2816, P p (co (v y) p) ⦄ := by
  refine index_loop body (fun k x => J x ∧ (v x).length = 11 ∧ (∀ p < 256 * k, P p (co (v x) p)) ∧
    ∀ p, 256 * k ≤ p → co (v x) p = co (v s) p) _ _ _ s (by simp) ⟨h0, h11, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro l it it' x hl e ⟨hJ, hx, h1, h2⟩
    refine spec_mono (hs l it it' x (by omega) e hJ hx fun p hp => h2 p (by omega)) ?_
    rintro _ ⟨y, rfl, hJ', hy, h3, h4⟩
    refine ⟨_, rfl, hJ', hy, fun p hp => ?_, fun p hp => ?_⟩
    · by_cases c : p / 256 = l.val
      · exact h3 p c
      · rw [h4 p c]; exact h1 p (by omega)
    · rw [h4 p (by omega), h2 p (by omega)]
  · rintro it it' x e ⟨hJ, hx, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, x, rfl, hJ, hx, fun p hp => h1 p (by omega)⟩
end
theorem eleven : params.L + params.K ⦃ n => n.val = 11 ⦄ := by rw [L_val, K_val]; step*

theorem add_class_spec (x : Slice Long) (w : I64) (v : Slice I64) (a : Usize) (hx : x.val.length = 11)
    (hv : a.val + 2816 ≤ v.val.length) : share.add_class x w v a ⦃ y => y.val.length = 11 ∧
      ∀ p < 2816, co y.val p ≡ co x.val p + w.val * wd v.val (a.val + p) [ZMOD 2 ^ 64] ⦄ := by
  have big : v.val.length ≤ Usize.max := v.property
  unfold share.add_class share.add_class_loop0
  refine spec_bind SIZE_spec fun n hn => ?_
  step as ⟨b, hb⟩
  refine spec_bind (AllLive.Tie.slice_range v a b (by omega) (by omega)) fun c hc => spec_bind eleven fun m hm => ?_
  have cl : c.val.length = 2816 := by rw [hc, List.length_take, List.length_drop]; omega
  have cv : ∀ p < 2816, wd c.val p = wd v.val (a.val + p) := fun p hp => by
    rw [wd, hc, AllLive.Tie.range_get _ _ _ _ (by omega), wd]
  refine spec_mono (grid_loop (·.val) (fun _ => True) (fun p u => u ≡ co x.val p + w.val * wd c.val p [ZMOD 2 ^ 64]) id _ m hm x
    trivial hx ?_ ?_) ?_
  · intro l it it' y hl e _ hy same
    simp only [share.add_class_loop0.body, e, bind_tc_ok, share.add_class_loop0_loop0]
    refine spec_bind (row_loop (·.val) (fun _ => True) (fun p u => u ≡ co x.val p + w.val * wd c.val p [ZMOD 2 ^ 64]) _ l.val hl y
      trivial hy ?_ ?_) fun z hz => (spec_ok _).2 ⟨z, rfl, trivial, hz.2⟩
    · intro j it it' z hj e _ hz old
      simp only [share.add_class_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_index z l (by omega)) fun r hr => ?_
      step with Refine.Mldsa.read_spec as ⟨i, hi⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      refine spec_bind (slice_index c i2 (by omega)) fun i3 h3 => ?_
      step as ⟨r1, back, e1, e2⟩
      step as ⟨r2, e3⟩
      refine ⟨_, _, rfl, by rw [e2, e3, e1, Slice.set_val_eq, getElem!_pos z.val l.val (by omega)], ?_⟩
      refine (add64 _ _).trans (Int.ModEq.add ?_ ((mul64 _ _).trans ?_))
      · rw [hi, hr, ← co_at _ _ _ hj, old, same _ (by omega)]
      · rw [h3, h2, h1, wd]
    · intro it it' z e
      simp [share.add_class_loop0_loop0.body, e]
  · intro it it' y e
    simp [share.add_class_loop0.body, e]
  · rintro _ ⟨y, rfl, -, hy, h⟩
    exact ⟨hy, fun p hp => cv p hp ▸ h p hp⟩
theorem add_noise_spec (x : Slice Long) (w : I64) (v : Slice SignedPoly) (hx : x.val.length = 11) (hv : v.val.length = 11) :
    share.add_noise x w v ⦃ y => y.val.length = 11 ∧ ∀ p < 2816, co y.val p ≡ co x.val p + w.val * co v.val p [ZMOD 2 ^ 64] ⦄ := by
  unfold share.add_noise share.add_noise_loop0
  refine spec_bind eleven fun m hm => ?_
  refine spec_mono (grid_loop (·.val) (fun _ => True) (fun p u => u ≡ co x.val p + w.val * co v.val p [ZMOD 2 ^ 64]) id _ m hm x
    trivial hx ?_ ?_) ?_
  · intro l it it' y hl e _ hy same
    simp only [share.add_noise_loop0.body, e, bind_tc_ok, share.add_noise_loop0_loop0]
    refine spec_bind (row_loop (·.val) (fun _ => True) (fun p u => u ≡ co x.val p + w.val * co v.val p [ZMOD 2 ^ 64]) _ l.val hl y
      trivial hy ?_ ?_) fun z hz => (spec_ok _).2 ⟨z, rfl, trivial, hz.2⟩
    · intro j it it' z hj e _ hz old
      simp only [share.add_noise_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (slice_index z l (by omega)) fun r hr => ?_
      step with Refine.Mldsa.read_spec as ⟨i, hi⟩
      refine spec_bind (slice_index v l (by omega)) fun r' hr' => ?_
      step with Refine.Mldsa.read_spec as ⟨i1, h1⟩
      step as ⟨r1, back, e1, e2⟩
      step as ⟨r2, e3⟩
      refine ⟨_, _, rfl, by rw [e2, e3, e1, Slice.set_val_eq, getElem!_pos z.val l.val (by omega)], ?_⟩
      refine (add64 _ _).trans (Int.ModEq.add ?_ ((mul64 _ _).trans ?_))
      · rw [hi, hr, ← co_at _ _ _ hj, old, same _ (by omega)]
      · rw [co_at _ _ _ hj, ← hr', ← h1]; simp
    · intro it it' z e
      simp [share.add_noise_loop0_loop0.body, e]
  · intro it it' y e
    simp [share.add_noise_loop0.body, e]
  · rintro _ ⟨y, rfl, -, hy, h⟩
    exact ⟨hy, h⟩
end Refine.RimeWider.Share
