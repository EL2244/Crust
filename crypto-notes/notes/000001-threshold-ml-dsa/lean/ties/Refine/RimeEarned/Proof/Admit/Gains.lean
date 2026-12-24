import Refine.RimeEarned.Proof.Admit.Product
import Refine.RimeEarned.Proof.Spectrum
/-! # The factors and gains at the roots -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Adm
theorem factors_spec (al be : I64) (s : Array U32 128#usize) (S : ℕ → ℕ) (hs : NatsAre 128 s.val S) (hS : ∀ t < 128, S t ≤ 2 ^ 17)
    (ha : 0 ≤ al.val ∧ al.val < 2 ^ 60) (hb : 0 ≤ be.val ∧ be.val < 2 ^ 40) :
    admit.factors al be s ⦃ r => NatsAre 128 r.val fun t => (al.val - be.val * S t).toNat ⦄ := by
  unfold admit.factors admit.factors_loop
  rw [roots_eq]
  refine spec_mono (fill_loop _ (fun t v => v.val = (al.val - be.val * S t).toNat) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 128 := hi
    simp only [admit.factors_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨i1, h1⟩
    have e1 : i1.val = S i.val := by rw [h1, ← (natsAre_iff.1 hs).2 _ hi, hu]; simp_lists
    have m : 0 ≤ be.val * i1.val ∧ be.val * i1.val ≤ 2 ^ 40 * 2 ^ 17 := by
      have : (S i.val : ℤ) ≤ 2 ^ 17 := by exact_mod_cast hS _ hi
      rw [e1]; exact ⟨by have := hb.1; positivity, mul_le_mul hb.2.le this (by positivity) (by positivity)⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have e4 : i4.val = max i3.val 0 := by rw [h4]; simp
    refine spec_bind (IScalar.hcast_inBounds_spec .U64 i4 (by scalar_tac)) fun i5 h5 => ?_
    step as ⟨a, ea⟩
    exact ⟨i5, by rw [← e1, ← h2, ← h3]; omega, by rw [ea]⟩
  · intro it it' y e
    simp [admit.factors_loop.body, e]
  · intro r h
    exact natsAre_iff.2 ⟨by simp, fun i hi => h.1 i (by simp) hi⟩
theorem positive_spec (y : Array U64 128#usize) (Y : ℕ → ℕ) (hy : NatsAre 128 y.val Y) :
    admit.positive y ⦃ r => (r = true ↔ ∀ t < 128, 0 < Y t) ⦄ := by
  unfold admit.positive admit.positive_loop
  rw [roots_eq]
  refine spec_mono (all_loop _ (fun t => 0 < Y t) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' b _ hi e
    have hi : i.val < 128 := hi
    simp only [admit.positive_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    have : u.val = Y i.val := by rw [← (natsAre_iff.1 hy).2 _ hi, hu]; simp_lists
    refine ⟨_, rfl, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← this]
    exact and_congr_right fun _ => by scalar_tac
  · intro it it' b e
    simp [admit.positive_loop.body, e]
  · intro r h
    simpa using h
theorem wide_ceil_spec (x y : U128) (hy : 0 < y.val) : core.num.U128.div_ceil x y ⦃ r => r.val = x.val ⌈/⌉ y.val ⦄ := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact Rust.roundUp_spec x y hy
theorem ceil_le (a : ℕ) {b : ℕ} (hb : 0 < b) : a ⌈/⌉ b ≤ a := by
  rw [ceilDiv_le_iff_le_smul hb]; exact Nat.le_mul_of_pos_left _ hb
theorem gains_spec (be : I64) (B : ℕ) (s : Array U32 128#usize) (y : Array U64 128#usize) (S Y : ℕ → ℕ) (hs : NatsAre 128 s.val S)
    (hS : ∀ t < 128, S t ≤ 2 ^ 17) (hy : NatsAre 128 y.val Y) (hY : ∀ t < 128, 0 < Y t) (hb : be.val = B ∧ B < 2 ^ 40) :
    admit.gains be s y ⦃ r => let γ (t : ℕ) : ℕ := (2 ^ 24 * B * S t) ⌈/⌉ Y t
      (∑ t ∈ range 128, γ t < 2 ^ 31 → ∃ a, r = some a ∧ ∀ t < 128, (a.val[t]!).val = γ t) ∧ (¬ ∑ t ∈ range 128, γ t < 2 ^ 31 → r = none) ⦄ := by
  unfold admit.gains admit.gains_loop
  rw [roots_eq]
  refine spec_bind (index_loop _ (fun k (x : Array I32 128#usize × U128) => x.2.val = ∑ t ∈ range k, (2 ^ 24 * B * S t) ⌈/⌉ Y t ∧
      x.2.val ≤ k * 2 ^ 81 ∧ ∀ t < k, (2 ^ 24 * B * S t) ⌈/⌉ Y t < 2 ^ 31 → (x.1.val[t]!).val = (((2 ^ 24 * B * S t) ⌈/⌉ Y t : ℕ) : ℤ))
    (fun x => x.2.val = ∑ t ∈ range 128, (2 ^ 24 * B * S t) ⌈/⌉ Y t ∧
      ∀ t < 128, (2 ^ 24 * B * S t) ⌈/⌉ Y t < 2 ^ 31 → (x.1.val[t]!).val = (((2 ^ 24 * B * S t) ⌈/⌉ Y t : ℕ) : ℤ)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' ⟨a, sum⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < 128 := hi
    dsimp only at h1 h2 h3
    simp only [admit.gains_loop.body, e, bind_tc_ok]
    refine spec_bind (IScalar.hcast_inBounds_spec .U128 be (by scalar_tac)) fun j hj => ?_
    have ej : j.val = B := by omega
    step as ⟨u, hu⟩
    refine spec_bind (wide_u32 _) fun i2 e2 => ?_
    have e2 : i2.val = S i.val := by rw [e2, ← (natsAre_iff.1 hs).2 _ hi, hu]; simp_lists
    have m : B * S i.val ≤ 2 ^ 40 * 2 ^ 17 := Nat.mul_le_mul hb.2.le (hS _ hi)
    refine spec_bind (U128.mul_spec (by rw [ej, e2]; scalar_tac)) fun i3 e3 => ?_
    rw [ej, e2] at e3
    step as ⟨i4, e4⟩
    have e4 : i4.val = 2 ^ 24 * B * S i.val := by
      rw [e4, e3, Nat.shiftLeft_eq, U128.size, U128.numBits, Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)]; ring
    step as ⟨v, hv⟩
    refine spec_bind (wide_u64 _) fun i6 e6 => ?_
    have e6 : i6.val = Y i.val := by rw [e6, ← (natsAre_iff.1 hy).2 _ hi, hv]; simp_lists
    refine spec_bind (wide_ceil_spec _ _ (e6 ▸ hY _ hi)) fun w hw => ?_
    rw [e4, e6] at hw
    have bw : w.val ≤ 2 ^ 81 := by rw [hw]; exact (ceil_le _ (hY _ hi)).trans (by rw [Nat.mul_assoc]; omega)
    refine spec_bind (U128.add_spec (by scalar_tac)) fun s1 hs1 => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨a', ea⟩
    refine ⟨_, rfl, by rw [sum_range_succ, hs1, h1, hw], by dsimp only; omega, fun t ht c => ?_⟩
    dsimp only
    rw [ea]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with d | rfl
    · rw [← h3 t d c]; simp_lists
    · obtain ⟨z, ez, hz⟩ := spec_imp_exists (UScalar.hcast_inBounds_spec .I32 w (by rw [← hw] at c; scalar_tac))
      simp only [lift, ok.injEq] at ez
      rw [← hw, ← hz, ← ez]; simp_lists
  · rintro it it' ⟨a, sum⟩ e ⟨h1, -, h3⟩
    simp only [admit.gains_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h1, h3⟩
  · rintro ⟨a, sum⟩ ⟨h1, h3⟩
    dsimp only at h1 h3
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    have ei : i.val = 2 ^ 31 := by rw [hi, Nat.one_shiftLeft, U128.size, U128.numBits]; rfl
    split
    · next c =>
      have c : sum.val < 2 ^ 31 := by scalar_tac
      rw [spec_ok]
      exact ⟨fun d => ⟨_, rfl, fun t ht => h3 t ht ((single_le_sum (f := fun t => (2 ^ 24 * B * S t) ⌈/⌉ Y t) (fun _ _ => Nat.zero_le _)
        (mem_range.2 ht)).trans_lt d)⟩, fun d => absurd (h1 ▸ c) d⟩
    · next c =>
      have c : ¬ sum.val < 2 ^ 31 := by scalar_tac
      rw [spec_ok]
      exact ⟨fun d => absurd d (h1 ▸ c), fun _ => rfl⟩
end Adm
end Refine.RimeEarned
