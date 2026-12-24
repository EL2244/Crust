import Refine.MoulinHelped.Core.Proof.Fips.Ntt
open Common Refine.Moulin.Fips
/-! # The inverse transform (Algorithm 42) -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Shared.Games.Rust moulin_core
variable {m n : ℕ} {f : ℕ → Fq}

theorem inverse_block_spec {w : Slice U32} (h : Holds w.val m f) (start len : Usize) (hs : start.val + 2 * len.val ≤ m) {z : U32} {ζ : Fq}
    (hz : z.val = ζ.val) : fips.inverse_block w start len z ⦃ r =>
      Holds r.val m (blockFn start.val len.val len.val (fun x y => x + y) (fun x y => (y - x) * ζ) f) ⦄ := by
  have hm : m ≤ Usize.max := h.1 ▸ w.property
  unfold fips.inverse_block
  step as ⟨e, he⟩
  unfold fips.inverse_block_loop
  refine range_loop _ (start.val + len.val) (fun j w => ∃ k, j = start.val + k ∧
    Holds w.val m (blockFn start.val len.val k (fun x y => x + y) (fun x y => (y - x) * ζ) f)) _ _ _ he (by simp)
    ⟨0, rfl, by rwa [blockFn_zero]⟩ ?_ ?_
  · rintro j it it' w hj e ⟨k, ek, hw⟩
    simp only [fips.inverse_block_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec hw j (by omega)) fun a ha => ?_
    step as ⟨i, hi⟩
    refine spec_bind (read_spec hw i (by omega)) fun b hb => ?_
    rw [ek, blockFn_low _ _ _ (by omega)] at ha
    rw [hi, ek, blockFn_high] at hb
    refine spec_bind (add_spec ha hb) fun s hs => spec_bind (write_spec hw j (by omega) hs) fun w1 h1 => ?_
    refine spec_bind (sub_spec hb ha) fun d hd => spec_bind (mul_spec hd hz) fun t ht => ?_
    step as ⟨i', hi'⟩
    refine spec_bind (write_spec h1 i' (by omega) ht) fun w2 h2 => ?_
    rw [hi', ek] at h2
    exact (spec_ok _).2 ⟨w2, rfl, k + 1, by omega, blockFn_succ _ _ f (show k < len.val by omega) ▸ h2⟩
  · rintro it w e ⟨k, ek, hw⟩
    simp only [fips.inverse_block_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, (show k = len.val by omega) ▸ hw⟩

theorem inverse_layer_spec {w : Slice U32} (h : Holds w.val (n * 256) f) (len : Usize) (hl : len.val ∈ Ntt.lens) :
    fips.inverse_layer w len ⦃ r => Holds r.val (n * 256) (Moulin.Fips.down (n := n) len.val f) ⦄ := by
  have cs := consts
  have hm : n * 256 ≤ Usize.max := h.1 ▸ w.property
  obtain ⟨l0, l1, l2, l3, l4, l5, -⟩ := lens_facts hl
  unfold fips.inverse_layer
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  rw [hd, Slice.len_val, Slice.length, h.1] at he
  unfold fips.inverse_layer_loop Moulin.Fips.down
  refine range_loop _ _ (fun b w => Holds w.val (n * 256) (layerFn len.val b (fun _ x y => x + y)
    (fun b x y => (y - x) * Ntt.zetas (256 / len.val - 1 - b % (128 / len.val))) f)) _ _ _ he (by simp) ((layerFn_zero _ _ _ f).symm ▸ h) ?_ ?_
  · rintro b it it' w hb e hw
    have fit := block_fits hb
    simp only [fips.inverse_layer_loop.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [n_val] at e2
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [e4, n_val, l2] at e5
    step as ⟨i6, e6⟩
    have lt := Nat.mod_lt b.val l3
    rw [e5] at e6
    step as ⟨i7, e7⟩
    refine spec_bind (zeta_spec i7 (by omega)) fun z hz => ?_
    rw [e0] at e1
    refine spec_bind (inverse_block_spec hw i1 len (by omega) hz) fun w1 h1 => ?_
    rw [e7, e3, e2, e6, e1] at h1
    exact (spec_ok _).2 ⟨w1, rfl, layerFn_succ hl _ _ _ f ▸ h1⟩
  · rintro it w e hw
    simp only [fips.inverse_layer_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hw⟩

theorem scale_spec {w : Slice U32} (h : Holds w.val m f) {z : U32} {ζ : Fq} (hz : z.val = ζ.val) :
    fips.scale w z ⦃ r => Holds r.val m fun x => f x * ζ ⦄ := by
  unfold fips.scale fips.scale_loop
  refine range_loop _ m (fun k w => Holds w.val m (upTo k (fun x => f x * ζ) f)) _ _ _ h.1 (by simp) ((upTo_zero _ f).symm ▸ h) ?_ ?_
  · rintro k it it' w hk e hw
    simp only [fips.scale_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec hw k hk) fun a ha => ?_
    rw [upTo_at] at ha
    refine spec_bind (mul_spec ha hz) fun t ht => spec_bind (write_spec hw k hk ht) fun w1 h1 => ?_
    exact (spec_ok _).2 ⟨w1, rfl, upTo_succ _ _ f ▸ h1⟩
  · rintro it w e hw
    simp only [fips.scale_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hw.upTo'⟩

/-- inverse_ntt gives the inverse transform of each polynomial. -/
theorem inverse_ntt_spec {w : Slice U32} {v : Vec n Fq} (h : Below q w.val v) :
    fips.inverse_ntt w ⦃ r => Below q r.val (inttVec v) ⦄ := by
  have inverse_layers {w : Slice U32} {v : Vec n Fq} (h : Below q w.val v) : fips.inverse_ntt_loop w 1#usize ⦃ r => ∃ f,
      Holds r.val (n * 256) f ∧ ∀ (e : Fin n) (i : Fin 256), Ntt.blockEval 256 (Moulin.Fips.part f e) i = 256 * Ntt.elt v e i ⦄ := by
    have cs := consts
    unfold fips.inverse_ntt_loop
    refine loop.spec_decr_nat (fun x => 256 - x.2.val) (fun x => ∃ f, Holds x.1.val (n * 256) f ∧ x.2.val ∈ 256 :: Ntt.lens ∧
      ∀ (e : Fin n) (i : Fin 256), Ntt.blockEval x.2.val (Moulin.Fips.part f e) i = x.2.val * Ntt.elt v e i) _ _ _ ?_ ?_
    · rintro ⟨w, len⟩ ⟨f, hw, h0, h1⟩
      dsimp only at hw h0 h1
      simp only [fips.inverse_ntt_loop.body]
      rcases List.mem_cons.1 h0 with h0 | h0
      · rw [if_neg (by scalar_tac)]
        exact (spec_ok _).2 ⟨f, hw, fun e i => by simpa [h0] using h1 e i⟩
      · obtain ⟨l0, l1, -⟩ := lens_facts h0
        rw [if_pos (by scalar_tac)]
        refine spec_bind (inverse_layer_spec hw len h0) fun w1 hw1 => ?_
        step as ⟨len1, e1⟩
        rw [Nat.mul_comm] at e1
        refine ⟨⟨_, hw1, e1 ▸ twice_mem h0, fun e i => ?_⟩, by omega⟩
        rw [e1, eval_down h0 f e.isLt i.isLt, h1]; push_cast; ring
    · exact ⟨_, below_iff.1 h, show 1 ∈ 256 :: Ntt.lens by decide, fun r i => by simp [Ntt.blockEval_one, part_wide]⟩
  unfold fips.inverse_ntt
  refine spec_bind (inverse_layers h) ?_
  rintro w1 ⟨f, h1, h2⟩
  refine spec_bind (reduce_spec _) fun z hz => spec_mono (scale_spec h1 hz) fun r hr => hr.below fun c => ?_
  rw [inttVec, ← Ntt.intt_of_blocks (f := 8347681) (h2 c.divNat) (by decide +kernel), mul_comm, ← part_place f c]
  rfl
end Refine.Helped.Fips
