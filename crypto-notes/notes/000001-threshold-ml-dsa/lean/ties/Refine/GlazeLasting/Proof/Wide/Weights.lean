import Refine.GlazeLasting.Proof.Streams.Stream
import Refine.MoulinUnaided.Proof.Engine.Sums
/-! # The weights of a chain, their sum and their pieces -/
noncomputable section
namespace Refine.GlazeLasting.Draws
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Ring Refine.MoulinUnaided.Engine moulin_mpc
open _root_.Moulin.Sampler (weights)

theorem most_val : draws.MOST.val = 46 := by simp [draws.MOST]
theorem weights_spec : draws.WEIGHTS ⦃ a => ∀ i < 45, big a.val[i]! = Moulin.Sampler.w (i + 1) ⦄ := by
  unfold draws.WEIGHTS draws.weights draws.weights_loop
  refine loop.spec_decr_nat (fun s : _ × Usize => 45 - s.2.val)
    (fun s : Array ring.int192.I192 45#usize × Usize => 1 ≤ s.2.val ∧ s.2.val ≤ 45 ∧
      ∀ i < s.2.val, big s.1.val[i]! = Moulin.Sampler.w (i + 1)) _ _ _ ?_ ⟨by decide, by decide, fun i hi => ?_⟩
  · rintro ⟨a, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold draws.weights_loop.body
    have := most_val
    step as ⟨m, hm⟩
    split
    · have hi : i.val < 45 := by scalar_tac
      step as ⟨i1, e1⟩
      refine spec_bind (array_get a (by show _ < 45; omega)) ?_; rintro _ rfl
      refine spec_bind (mul_u64_spec _ _) fun x hx => ?_
      refine spec_bind (Pₘ := fun y => big y = Moulin.Sampler.w (i.val - 1)) ?_ fun y hy => spec_bind (big_sub _ _) fun z hz => ?_
      · split
        · have : i.val = 1 := by scalar_tac
          simp only [spec_ok, big_one, this]; rfl
        · have : i.val ≠ 1 := by scalar_tac
          step as ⟨i5, e5⟩
          refine spec_mono (array_get a (by show _ < 45; omega)) fun _ e => ?_
          rw [e, h3 _ (by omega), show i.val - 1 = i5.val + 1 by omega]
      step as ⟨b, hb⟩
      step as ⟨j, hj⟩
      have e2 : big a.val[i1.val]! = Moulin.Sampler.w i := by rw [h3 _ (by omega), show i1.val + 1 = i.val by omega]
      obtain ⟨n, hn⟩ : ∃ n, i.val = n + 1 := ⟨i.val - 1, by omega⟩
      have f1 := weight_facts n (by omega)
      have ez : big z = Moulin.Sampler.w (i.val + 1) := by
        rw [hz, hx, hy, e2, hn, Nat.add_sub_cancel, Moulin.Sampler.w]
        clear * - f1; simp only [UScalar.ofNatCore_val_eq]
        rw [wrap_eq (x := _ * _) (by rw [abs_lt]; omega), wrap_eq (by rw [abs_lt]; omega)]; omega
      refine ⟨h1.trans (by omega), by omega, fun u hu => ?_, by omega⟩
      rw [hb]; by_cases e : u = i.val
      · subst e; simpa [hi] using ez
      · rw [← h3 u (by omega)]
        simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    · have : i.val = 45 := by scalar_tac
      exact (spec_ok _).2 fun j hj => h3 j (by omega)
  · have : i = 0 := Nat.lt_one_iff.1 hi
    subst this; rw [getElem!_pos _ _ (by simp)]
    have : (Array.repeat 45#usize ring.int192.I192.ONE).val[0]'(by simp) = ring.int192.I192.ONE := by simp
    exact (congrArg big this).trans big_one
theorem weight_small : ∀ k < 45, Moulin.Sampler.w (k + 1) < 2 ^ 128 := by decide +kernel

variable {c : params.Chain} {n last : ℕ} (hc : IsChain c n last)
include hc
theorem sum_lt : (weights n last).sum < 2 ^ 147 := by
  have := weights_part_lt (n := n) (by have := hc.2.2.1; omega); have := hc.2.2.2; rw [sum_eq]; omega
theorem sum_spec : draws.sum c ⦃ r => big r = (weights n last).sum ⦄ := by
  obtain ⟨e1, e2, most, small⟩ := hc
  unfold draws.sum draws.sum_loop
  refine index_loop _ (fun k s => big s = (last + ∑ i ∈ range k, Moulin.Sampler.w (i + 1) : ℕ)) _ _ _ _ (by simp) (by simpa using e2) ?_ ?_
  · intro i it it' s lt e hs
    rw [e1] at lt
    simp only [draws.sum_loop.body, e, bind_tc_ok]
    refine spec_bind weights_spec fun a ha => spec_bind (array_get a (by show _ < 45; omega)) ?_; rintro _ rfl
    refine spec_bind (big_add _ _) fun s' hs' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := weights_part_lt (n := i.val + 1) (by omega)
    rw [hs', hs, ha i (by omega), sum_range_succ, ← Nat.add_assoc, ← Nat.cast_add]
    rw [sum_range_succ] at this
    exact wrap_nat (by omega)
  · intro it it' s e hs
    simp only [draws.sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, sum_eq, e1]⟩
theorem pieces_spec : draws.pieces c ⦃ r used => r.val.length = (weights n last).length ∧ used.val ≤ 4 ∧
      (∀ t < (weights n last).length, weight n last t < 2 ^ (32 * used.val)) ∧
      ∀ t < (weights n last).length, ∀ l < 4, ((r.val[t]!).val[l]!).val = piece32 (weight n last t) l ⦄ := by
  obtain ⟨e1, e2, most, small⟩ := hc
  have len := weights_length n last
  unfold draws.pieces draws.pieces_loop0
  refine spec_bind (bits_spec _ (by omega)) fun b hb => ?_
  rw [e2, Int.toNat_natCast] at hb
  have one : (UScalar.cast_fromBool .Usize (decide (b > 0#u32))).val = if last = 0 then 0 else 1 := by
    by_cases z : last = 0
    · rw [if_pos z, decide_eq_false (by subst z; simp at hb; scalar_tac)]; simp
    · have := Nat.size_pos.2 (Nat.pos_of_ne_zero z)
      rw [if_neg z, decide_eq_true (by scalar_tac)]; simp
  simp only [Std.lift, bind_tc_ok]
  have few : (weights n last).length ≤ 46 := by split_ifs at len <;> omega
  step as ⟨count, hcount⟩
  have hcount : count.val = (weights n last).length := by omega
  refine spec_bind (Pₘ := fun x => x.1.val.length = (weights n last).length ∧ x.2.val ≤ 128 ∧
    (∀ t < (weights n last).length, weight n last t < 2 ^ x.2.val) ∧
    ∀ t < (weights n last).length, ∀ l < 4, ((x.1.val[t]!).val[l]!).val = piece32 (weight n last t) l) ?_ ?_
  · refine index_loop _ (fun k (x : alloc.vec.Vec (Array U64 4#usize) × U32) => x.1.val.length = k ∧ x.2.val ≤ 128 ∧
      (∀ t < k, weight n last t < 2 ^ x.2.val) ∧
      ∀ t < k, ∀ l < 4, ((x.1.val[t]!).val[l]!).val = piece32 (weight n last t) l) _ _ _ _ (by simp) ⟨rfl, by simp, nofun, nofun⟩ ?_ ?_
    · rintro k it it' ⟨out, bits⟩ hk e ⟨lo, b1, b2, ho⟩
      dsimp only at lo b1 b2 ho
      rw [hcount] at hk
      simp only [draws.pieces_loop0.body, e, bind_tc_ok]
      have fit : weight n last k < 2 ^ 128 := by
        rw [weight_eq hk]; split
        · exact weight_small _ (by omega)
        · exact small
      refine spec_bind (Pₘ := fun w => big w = weight n last k) ?_ fun w hw => ?_
      · rw [weight_eq hk]
        split
        · rename_i lt
          have lt : k.val < n := e1 ▸ lt
          refine spec_bind weights_spec fun a ha => spec_mono (array_get a (by show _ < 45; omega)) fun _ e => ?_
          rw [e, ha k (by omega), if_pos lt]
        · rename_i ge
          exact (spec_ok _).2 (by rw [e2, if_neg (by rw [← e1]; exact ge)])
      unfold draws.pieces_loop0_loop0
      refine spec_bind (fill_loop _ (fun l (x : U64) => x.val = piece32 (weight n last k) l) 0#usize 4#usize _ (by simp) le_rfl
        (fun l it it' x _ hl e _ _ => ?_) fun it it' x e => by simp only [draws.pieces_loop0_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl)
        fun p hp => ?_
      · simp only [draws.pieces_loop0_loop0.body, e, bind_tc_ok, Std.lift]
        have hl : l.val < 4 := hl
        have cl : (UScalar.cast .U32 l).val = l.val := by scalar_tac
        step as ⟨s, hs⟩
        refine spec_bind (shr_spec _ s (by omega)) fun y hy => spec_bind (array_get y (by decide)) ?_; rintro _ rfl
        step as ⟨a, ha⟩
        refine ⟨_, ?_, by rw [ha]⟩
        have e := big_word y
        rw [hy, hw, hs, cl] at e
        rw [Scalar.and_low (k := 32) rfl, piece32]
        have e : (y.val[0]!).val = weight n last k / 2 ^ (32 * l.val) % 2 ^ 64 := by exact_mod_cast e
        show (y.val[0]!).val % 2 ^ 32 = _
        rw [e, Nat.mod_mod_of_dvd _ (by decide)]
      refine spec_bind (bits_spec _ (hw ▸ Int.natCast_nonneg _)) fun b hb => ?_
      rw [hw, Int.toNat_natCast] at hb
      have up := Nat.size_le.2 fit
      refine spec_bind (Pₘ := fun (z : U32) => z.val ≤ 128 ∧ bits.val ≤ z.val ∧ b.val ≤ z.val) ?_ fun z ⟨z1, z2, z3⟩ => ?_
      · split
        · refine spec_mono (bits_spec _ (hw ▸ Int.natCast_nonneg _)) fun b' hb' => ?_
          rw [hw, Int.toNat_natCast] at hb'
          exact ⟨by omega, by scalar_tac, by omega⟩
        · exact (spec_ok _).2 ⟨b1, le_rfl, by scalar_tac⟩
      step as ⟨out', eo⟩
      refine ⟨_, rfl, by simp [eo, lo], z1, fun t ht => ?_, fun t ht l hl => ?_⟩
      · by_cases c : t = k.val
        · exact c ▸ Nat.size_le.1 (hb ▸ z3)
        · exact (b2 t (by omega)).trans_le (Nat.pow_le_pow_right (by decide) z2)
      · by_cases c : t = k.val
        · rw [eo, c, show (out.val ++ [p])[k.val]! = p by rw [← lo]; simp]; exact hp.1 l (by simp) hl
        · rw [eo, show (out.val ++ [p])[t]! = out.val[t]! by simp [List.getElem?_append_left (show t < out.val.length by omega)]]
          exact ho t (by omega) l hl
    · rintro it it' ⟨out, bits⟩ e h
      simp only [draws.pieces_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hcount ▸ h⟩
  · rintro ⟨out, bits⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    step as ⟨u, hu⟩
    have cu : (UScalar.cast .Usize u).val = u.val := by scalar_tac
    refine ⟨h1, by omega, fun t ht => (h3 t ht).trans_le (Nat.pow_le_pow_right (by decide) (by omega)), h4⟩

end Refine.GlazeLasting.Draws
