import Refine.Glaze.Proof.Nonce.Mass
/-! # The products of ring.rs -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

abbrev Wide := Std.Array I128 256#usize
theorem wide_val (a : Wide) (j : ℕ) (hj : j < 256) : (wideOf a)[j]! = (a.val[j]!).val := by rw [wideOf, ofFn_get _ j hj]
theorem wide_ext {a : Wide} {w : R} (h : ∀ j < 256, (a.val[j]!).val = w[j]!) : wideOf a = w :=
  Vector.ext fun j hj => by rw [← getElem!_pos _ j hj, ← getElem!_pos w j hj, wide_val a j hj, h j hj]
theorem fits128 {x : ℤ} (h : |x| < 2 ^ 127) : I128.min ≤ x ∧ x ≤ I128.max := by
  rw [abs_lt] at h; constructor <;> simp [I128.min, I128.max, I128.numBits] <;> omega

/-- A loop whose turn j adds U at place (i + j) mod 256. -/
theorem turn_loop (body : Span × Wide → Result (ControlFlow (Span × Wide) Wide)) (U : ℕ → ℤ) (i : ℕ) (s : Wide) (hi : i < 256)
    (hs : ∀ (j : Usize) it it' (x : Wide), j.val < 256 → nextOf it = ok (some j, it') →
      (x.val[(i + j.val) % 256]!).val = (s.val[(i + j.val) % 256]!).val →
      body (it, x) ⦃ r => ∃ (p : Usize) (v : I128), p.val = (i + j.val) % 256 ∧ v.val = (x.val[p.val]!).val + U p.val ∧
        r = .cont (it', x.set p v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, ring.N⟩, s) ⦃ r => ∀ k < 256, (r.val[k]!).val = (s.val[k]!).val + U k ⦄ := by
  have hN := N_val
  refine index_loop body (fun j x => ∀ k < 256, (x.val[k]!).val =
    (s.val[k]!).val + if (k + 256 - i) % 256 < j then U k else 0) _ _ _ s (by simp) (fun k _ => by simp) ?_ ?_
  · rintro j it it' x hj e hx
    have hj : j.val < 256 := hN ▸ hj
    have h0 := hx ((i + j.val) % 256) (by omega)
    rw [if_neg (by omega), add_zero] at h0
    refine spec_mono (hs j it it' x hj e h0) ?_
    rintro _ ⟨p, v, hp, hv, rfl⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [set_get x p v k (by simp; omega)]
    by_cases c : k = p.val
    · rw [if_pos c, if_pos (by omega), hv, c, hp, h0]
    · rw [if_neg c, hx k hk]
      split_ifs <;> first | rfl | omega
  · rintro it it' x e hx
    refine spec_mono (hd it it' x e) fun _ h => ⟨x, h, fun k hk => ?_⟩
    rw [hx k hk, if_pos (by omega)]
/-- A loop whose turn e adds U e to all places. The sums fit if the sizes of the terms do. -/
theorem conv_loop (body : Span × Wide → Result (ControlFlow (Span × Wide) Wide)) (U : ℕ → ℕ → ℤ)
    (hU : ∀ k < 256, ∑ e ∈ range 256, |U e k| < 2 ^ 127)
    (hs : ∀ (i : Usize) it it' (x : Wide), i.val < 256 → nextOf it = ok (some i, it') →
      (∀ k < 256, |U i.val k| < 2 ^ 127 ∧ |(x.val[k]!).val + U i.val k| < 2 ^ 127) →
      body (it, x) ⦃ r => ∃ x' : Wide, r = .cont (it', x') ∧ ∀ k < 256, (x'.val[k]!).val = (x.val[k]!).val + U i.val k ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, ring.N⟩, Array.repeat 256#usize 0#i128) ⦃ r => ∀ k < 256, (r.val[k]!).val = ∑ e ∈ range 256, U e k ⦄ := by
  have hN := N_val
  refine index_loop body (fun t x => ∀ k < 256, (x.val[k]!).val = ∑ e ∈ range t, U e k) _ _ _ _ (by simp)
    (fun k hk => by rw [repeat_get _ _ _ (by simpa using hk)]; simp) ?_ ?_
  · rintro i it it' x hi e hx
    have hi : i.val < 256 := hN ▸ hi
    refine spec_mono (hs i it it' x hi e fun k hk => ⟨?_, ?_⟩) ?_
    · exact (single_le_sum (f := fun e => |U e k|) (fun _ _ => abs_nonneg _) (mem_range.2 hi)).trans_lt (hU k hk)
    · rw [hx k hk, ← sum_range_succ (fun e => U e k)]
      refine (abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ (hU k hk))
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hi) fun _ _ _ => abs_nonneg _
    · rintro _ ⟨x', rfl, h⟩
      exact ⟨x', rfl, fun k hk => by rw [h k hk, hx k hk, sum_range_succ]⟩
  · rintro it it' x e hx
    rw [hN] at hx
    exact spec_mono (hd it it' x e) fun _ h => ⟨x, h, hx⟩
theorem shifted_low (b : R) {i j : ℕ} : shifted b i (i + j) = b[j]! := by
  rw [shifted, if_pos (by omega), Nat.add_sub_cancel_left]
theorem shifted_high (b : R) {i j : ℕ} (hj : j < 256) (h : 256 ≤ i + j) : shifted b i (i + j - 256) = -b[j]! := by
  rw [shifted, if_neg (by omega), show i + j - 256 + 256 - i = j by omega]

theorem mul_int_spec (x : Ints) (h : Wide) (hm : ∀ k < 256, mass (ip x) (wideOf h) k < 2 ^ 127) :
    ring.mul_int x h ⦃ r => wideOf r = intProduct (wideOf h) (ip x) ⦄ := by
  have hN := N_val
  unfold ring.mul_int ring.mul_int_loop0
  refine spec_mono (conv_loop _ (fun e k => shifted (wideOf h) e k * (ip x)[e]!) hm ?_ ?_) fun r hr =>
    wide_ext fun k hk => by rw [hr k hk, product_get _ _ k hk]
  · intro i it it' y hi e hy
    simp only [ring.mul_int_loop0.body, e, bind_tc_ok]
    step with read_spec x i (by simpa using hi) as ⟨u, eu⟩
    step as ⟨xi, ex⟩
    have ex : xi.val = (ip x)[i.val]! := by rw [ip_get! x _ hi, ← eu, ex]; simp
    have inner : ring.mul_int_loop0_loop0 ⟨0#usize, ring.N⟩ h y i xi ⦃ r => ∀ k < 256,
        (r.val[k]!).val = (y.val[k]!).val + shifted (wideOf h) i.val k * (ip x)[i.val]! ⦄ := by
      unfold ring.mul_int_loop0_loop0
      refine turn_loop _ _ i.val y hi ?_ fun it it' z e => by simp [ring.mul_int_loop0_loop0.body, e]
      intro j it it' z hj e hz
      simp only [ring.mul_int_loop0_loop0.body, e, bind_tc_ok]
      step with read_spec h j (by simpa using hj) as ⟨w, ew⟩
      have ew : w.val = (wideOf h)[j.val]! := by rw [wide_val h _ hj, ew]
      have hy := hy ((i.val + j.val) % 256) (by omega)
      rw [← hz, ← ex] at hy
      by_cases c : i.val + j.val < 256
      · rw [Nat.mod_eq_of_lt c] at hy ⊢
        rw [shifted_low, ← ew, mul_comm] at hy
        step with times_spec xi w hy.1 as ⟨p, ep⟩
        step as ⟨n, en⟩
        rw [if_pos (by scalar_tac)]
        step as ⟨m, em⟩
        step with read_spec z m (by simp; omega) as ⟨o, eo⟩
        have := fits128 hy.2
        rw [← em, ← eo, ← ep] at this
        step as ⟨v, ev⟩
        step as ⟨a, ea⟩
        exact ⟨m, v, em, by rw [ev, eo, ep, em, shifted_low, ← ew, ← ex, mul_comm], by rw [ea]⟩
      · rw [show (i.val + j.val) % 256 = i.val + j.val - 256 by omega] at hy ⊢
        rw [shifted_high _ hj (by omega), ← ew, neg_mul, abs_neg, mul_comm, ← sub_eq_add_neg] at hy
        step with times_spec xi w hy.1 as ⟨p, ep⟩
        step as ⟨n, en⟩
        rw [if_neg (by scalar_tac)]
        step as ⟨m', em'⟩
        step as ⟨m, em, _⟩
        have em : m.val = i.val + j.val - 256 := by omega
        step with read_spec z m (by simp; omega) as ⟨o, eo⟩
        have := fits128 hy.2
        rw [← em, ← eo, ← ep] at this
        step as ⟨v, ev⟩
        step as ⟨a, ea⟩
        exact ⟨m, v, em, by rw [ev, eo, ep, em, shifted_high _ hj (by omega), ← ew, ← ex]; ring, by rw [ea]⟩
    step with inner as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'⟩
  · intro it it' y e; simp [ring.mul_int_loop0.body, e]

theorem mul_ints_spec (x h : Ints) (hm : ∀ k < 256, mass (ip x) (ip h) k < 2 ^ 127) :
    ring.mul_ints x h ⦃ r => wideOf r = intProduct (ip h) (ip x) ⦄ := by
  have hN := N_val
  unfold ring.mul_ints ring.mul_ints_loop0
  refine spec_mono (conv_loop _ (fun e k => shifted (ip h) e k * (ip x)[e]!) hm ?_ ?_) fun r hr =>
    wide_ext fun k hk => by rw [hr k hk, product_get _ _ k hk]
  · intro i it it' y hi e hy
    simp only [ring.mul_ints_loop0.body, e, bind_tc_ok]
    step with read_spec x i (by simpa using hi) as ⟨u, eu⟩
    step as ⟨xi, ex⟩
    have ex : xi.val = (ip x)[i.val]! := by rw [ip_get! x _ hi, ← eu, ex]; simp
    have inner : ring.mul_ints_loop0_loop0 ⟨0#usize, ring.N⟩ h y i xi ⦃ r => ∀ k < 256,
        (r.val[k]!).val = (y.val[k]!).val + shifted (ip h) i.val k * (ip x)[i.val]! ⦄ := by
      unfold ring.mul_ints_loop0_loop0
      refine turn_loop _ _ i.val y hi ?_ fun it it' z e => by simp [ring.mul_ints_loop0_loop0.body, e]
      intro j it it' z hj e hz
      simp only [ring.mul_ints_loop0_loop0.body, e, bind_tc_ok]
      have hy := hy ((i.val + j.val) % 256) (by omega)
      rw [← hz, ← ex] at hy
      step as ⟨n, en⟩
      by_cases c : i.val + j.val < 256
      · rw [if_pos (by scalar_tac)]
        step with read_spec h j (by simpa using hj) as ⟨w0, ew0⟩
        step as ⟨w, ew⟩
        have ew : w.val = (ip h)[j.val]! := by rw [ip_get! h _ hj, ← ew0, ew]; simp
        rw [Nat.mod_eq_of_lt c] at hy ⊢
        rw [shifted_low, ← ew, mul_comm] at hy
        have := fits128 hy.1
        step as ⟨p, ep⟩
        step as ⟨m, em⟩
        step with read_spec z m (by simp; omega) as ⟨o, eo⟩
        have := fits128 hy.2
        rw [← em, ← eo, ← ep] at this
        step as ⟨v, ev⟩
        step as ⟨a, ea⟩
        exact ⟨m, v, em, by rw [ev, eo, ep, em, shifted_low, ← ew, ← ex, mul_comm], by rw [ea]⟩
      · rw [if_neg (by scalar_tac)]
        step with read_spec h j (by simpa using hj) as ⟨w0, ew0⟩
        step as ⟨w, ew⟩
        have ew : w.val = (ip h)[j.val]! := by rw [ip_get! h _ hj, ← ew0, ew]; simp
        rw [show (i.val + j.val) % 256 = i.val + j.val - 256 by omega] at hy ⊢
        rw [shifted_high _ hj (by omega), ← ew, neg_mul, abs_neg, mul_comm, ← sub_eq_add_neg] at hy
        have := fits128 hy.1
        step as ⟨p, ep⟩
        step as ⟨m', em'⟩
        step as ⟨m, em, _⟩
        have em : m.val = i.val + j.val - 256 := by omega
        step with read_spec z m (by simp; omega) as ⟨o, eo⟩
        have := fits128 hy.2
        rw [← em, ← eo, ← ep] at this
        step as ⟨v, ev⟩
        step as ⟨a, ea⟩
        exact ⟨m, v, em, by rw [ev, eo, ep, em, shifted_high _ hj (by omega), ← ew, ← ex]; ring, by rw [ea]⟩
    step with inner as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'⟩
  · intro it it' y e; simp [ring.mul_ints_loop0.body, e]

theorem mul_wide_spec (x h : Wide) (hm : ∀ k < 256, wideMass (wideOf x) (wideOf h) k < 2 ^ 127) :
    ring.mul_wide x h ⦃ r => wideOf r = wide (wideOf x) (wideOf h) ⦄ := by
  have hN := N_val
  have hW : ring.WIDE.val = 96 := by simp [ring.WIDE]
  unfold ring.mul_wide ring.mul_wide_loop0
  refine spec_mono (conv_loop _ (fun e k => rounded (shifted (wideOf h) e k * (wideOf x)[e]!) 96) hm ?_ ?_) fun r hr =>
    wide_ext fun k hk => by rw [hr k hk, wide_get _ _ k hk]
  · intro i it it' y hi e hy
    simp only [ring.mul_wide_loop0.body, e, bind_tc_ok]
    have inner : ring.mul_wide_loop0_loop0 ⟨0#usize, ring.N⟩ x h y i ⦃ r => ∀ k < 256,
        (r.val[k]!).val = (y.val[k]!).val + rounded (shifted (wideOf h) i.val k * (wideOf x)[i.val]!) 96 ⦄ := by
      unfold ring.mul_wide_loop0_loop0
      refine turn_loop _ _ i.val y hi ?_ fun it it' z e => by simp [ring.mul_wide_loop0_loop0.body, e]
      intro j it it' z hj e hz
      simp only [ring.mul_wide_loop0_loop0.body, e, bind_tc_ok]
      step with read_spec x i (by simpa using hi) as ⟨xi, ex⟩
      have ex : xi.val = (wideOf x)[i.val]! := by rw [wide_val x _ hi, ex]
      step with read_spec h j (by simpa using hj) as ⟨w, ew⟩
      have ew : w.val = (wideOf h)[j.val]! := by rw [wide_val h _ hj, ew]
      have hy := hy ((i.val + j.val) % 256) (by omega)
      rw [← hz, ← ex] at hy
      by_cases c : i.val + j.val < 256
      · rw [Nat.mod_eq_of_lt c] at hy ⊢
        rw [shifted_low, ← ew, mul_comm] at hy
        step with mul_shift_spec xi w ring.WIDE (by omega) (by omega) (hW ▸ hy.1) as ⟨p, ep⟩
        rw [hW] at ep
        step as ⟨n, en⟩
        rw [if_pos (by scalar_tac)]
        step as ⟨m, em⟩
        step with read_spec z m (by simp; omega) as ⟨o, eo⟩
        have := fits128 hy.2
        rw [← em, ← eo, ← ep] at this
        step as ⟨v, ev⟩
        step as ⟨a, ea⟩
        exact ⟨m, v, em, by rw [ev, eo, ep, em, shifted_low, ← ew, ← ex, mul_comm], by rw [ea]⟩
      · rw [show (i.val + j.val) % 256 = i.val + j.val - 256 by omega] at hy ⊢
        rw [shifted_high _ hj (by omega), ← ew, neg_mul, rounded_neg, abs_neg, mul_comm, ← sub_eq_add_neg] at hy
        step with mul_shift_spec xi w ring.WIDE (by omega) (by omega) (hW ▸ hy.1) as ⟨p, ep⟩
        rw [hW] at ep
        step as ⟨n, en⟩
        rw [if_neg (by scalar_tac)]
        step as ⟨m', em'⟩
        step as ⟨m, em, _⟩
        have em : m.val = i.val + j.val - 256 := by omega
        step with read_spec z m (by simp; omega) as ⟨o, eo⟩
        have := fits128 hy.2
        rw [← em, ← eo, ← ep] at this
        step as ⟨v, ev⟩
        step as ⟨a, ea⟩
        exact ⟨m, v, em, by rw [ev, eo, ep, em, shifted_high _ hj (by omega), ← ew, ← ex, neg_mul, rounded_neg, mul_comm]; ring,
          by rw [ea]⟩
    step with inner as ⟨y', hy'⟩
    exact ⟨y', rfl, hy'⟩
  · intro it it' y e; simp [ring.mul_wide_loop0.body, e]

theorem adjoint_spec (a : Ints) (h : Small 62 (ip a)) : ring.adjoint_int a ⦃ r => ip r = adjoint (ip a) ⦄ := by
  have hN := N_val
  unfold ring.adjoint_int ring.adjoint_int_loop
  step with read_spec a 0#usize (by simp) as ⟨u, eu⟩
  step as ⟨b, eb⟩
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = -(a.val[256 - j]!).val) _ _ _ (by simp [hN]) (by simp [hN]) ?_ ?_) ?_
  · intro i it it' y h1 hi e _ _
    have h1 : 1 ≤ i.val := h1
    simp only [ring.adjoint_int_loop.body, e, bind_tc_ok]
    step as ⟨n, en, _⟩
    step with read_spec a n (by simp; omega) as ⟨w, ew⟩
    have := abs_lt.1 (h.get n.val (by omega))
    rw [← ew] at this
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    exact ⟨v, by rw [ev, ew, en, hN], by rw [ez]⟩
  · intro it it' y e; simp [ring.adjoint_int_loop.body, e]
  · rintro r ⟨h1, h2⟩
    refine ip_ext fun j hj => ?_
    rw [adjoint, Vector.getElem_ofFn]
    by_cases c : j = 0
    · subst c
      rw [if_pos (show (⟨0, hj⟩ : Fin 256) = 0 from rfl), h2 0 (.inl (by simp)), eb, set_get _ _ _ _ (by simp), if_pos (by simp), eu, ip_get]
    · rw [if_neg fun e => c (congrArg Fin.val e), h1 j (by simp; omega) (by omega), get_fin, ip_get! _ _ (Fin.isLt _),
        show (-(⟨j, hj⟩ : Fin 256)).val = 256 - j by rw [Fin.val_neg']; simp only; omega]

theorem sub_spec' (a b : Wide) (h : ∀ k < 256, |(wideOf a)[k]! - (wideOf b)[k]!| < 2 ^ 127) :
    ring.sub a b ⦃ r => ∀ k < 256, (r.val[k]!).val = (wideOf a)[k]! - (wideOf b)[k]! ⦄ := by
  have hN := N_val
  unfold ring.sub ring.sub_loop
  refine spec_mono (fill_loop _ (fun j (v : I128) => v.val = (wideOf a)[j]! - (wideOf b)[j]!) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
    fun r hr k hk => hr.1 k (by simp) (by omega)
  · intro i it it' y _ hi e _ _
    have hi : i.val < 256 := hN ▸ hi
    simp only [ring.sub_loop.body, e, bind_tc_ok]
    step with read_spec a i (by simpa using hi) as ⟨u, eu⟩
    step with read_spec b i (by simpa using hi) as ⟨w, ew⟩
    have := fits128 (h _ hi)
    rw [wide_val a _ hi, wide_val b _ hi, ← eu, ← ew] at this ⊢
    step as ⟨v, ev⟩
    step as ⟨z, ez⟩
    exact ⟨v, ev, by rw [ez]⟩
  · intro it it' y e; simp [ring.sub_loop.body, e]

end Refine.Glaze.Nonce
