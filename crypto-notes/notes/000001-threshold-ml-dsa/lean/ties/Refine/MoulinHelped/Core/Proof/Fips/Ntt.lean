import Refine.MoulinHelped.Core.Proof.Fips.Base
import Refine.MoulinHelped.Core.Proof.Fips.Out
open Common Refine.Moulin.Fips
/-! # The transform (Algorithm 41) -/
namespace Refine.Helped.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Shared.Games.Rust moulin_core
variable {m n : ℕ} {f : ℕ → Fq}

theorem zetas_table : ∀ k < 256, fips.ZETAS.val[k]!.val = 1753 ^ Ntt.brv k % 8380417 := by
  unfold fips.ZETAS; decide +kernel
theorem zeta_spec (k : Usize) (hk : k.val < 256) : fips.zeta k ⦃ r => r.val = (Ntt.zetas k.val).val ⦄ := by
  unfold fips.zeta
  step as ⟨x, ex⟩
  step as ⟨y, ey⟩
  refine spec_mono (reduce_spec y) fun r hr => ?_
  have e : y.val = 1753 ^ Ntt.brv k.val % 8380417 := by
    rw [← zetas_table _ hk, getElem!_pos _ _ (by simpa using hk), ← ex, ey, U32.cast_U64_val_eq]
  rw [hr, e, ZMod.natCast_mod, Ntt.zetas]; simp

theorem forward_block_spec {w : Slice U32} (h : Holds w.val m f) (start len : Usize) (hs : start.val + 2 * len.val ≤ m) {z : U32} {ζ : Fq}
    (hz : z.val = ζ.val) : fips.forward_block w start len z ⦃ r =>
      Holds r.val m (blockFn start.val len.val len.val (fun x y => x + y * ζ) (fun x y => x - y * ζ) f) ⦄ := by
  have hm : m ≤ Usize.max := h.1 ▸ w.property
  unfold fips.forward_block
  step as ⟨e, he⟩
  unfold fips.forward_block_loop
  refine range_loop _ (start.val + len.val) (fun j w => ∃ k, j = start.val + k ∧
    Holds w.val m (blockFn start.val len.val k (fun x y => x + y * ζ) (fun x y => x - y * ζ) f)) _ _ _ he (by simp)
    ⟨0, rfl, by rwa [blockFn_zero]⟩ ?_ ?_
  · rintro j it it' w hj e ⟨k, ek, hw⟩
    simp only [fips.forward_block_loop.body, e, bind_tc_ok]
    refine spec_bind (read_spec hw j (by omega)) fun a ha => ?_
    step as ⟨i, hi⟩
    refine spec_bind (read_spec hw i (by omega)) fun b hb => ?_
    rw [ek, blockFn_low _ _ _ (by omega)] at ha
    rw [hi, ek, blockFn_high] at hb
    refine spec_bind (mul_spec hb hz) fun t ht => spec_bind (add_spec ha ht) fun s hs => ?_
    refine spec_bind (write_spec hw j (by omega) hs) fun w1 h1 => spec_bind (sub_spec ha ht) fun d hd => ?_
    step as ⟨i', hi'⟩
    refine spec_bind (write_spec h1 i' (by omega) hd) fun w2 h2 => ?_
    rw [hi', ek] at h2
    exact (spec_ok _).2 ⟨w2, rfl, k + 1, by omega, blockFn_succ _ _ f (show k < len.val by omega) ▸ h2⟩
  · rintro it w e ⟨k, ek, hw⟩
    simp only [fips.forward_block_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, (show k = len.val by omega) ▸ hw⟩

theorem lens_facts {len : ℕ} (h : len ∈ Ntt.lens) : 0 < len ∧ len ≤ 128 ∧ 256 / (2 * len) = 128 / len ∧ 0 < 128 / len ∧
    128 / len + 128 / len = 256 / len ∧ 256 / len ≤ 256 ∧ (len = 1 ∨ len / 2 ∈ Ntt.lens ∧ 2 * (len / 2) = len) := by
  rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
theorem block_fits {len b m : ℕ} (h : b < m / (2 * len)) : 2 * len * b + 2 * len ≤ m :=
  (Nat.mul_le_mul_left (2 * len) h).trans (Nat.mul_div_le ..)

theorem forward_layer_spec {w : Slice U32} (h : Holds w.val (n * 256) f) (len : Usize) (hl : len.val ∈ Ntt.lens) :
    fips.forward_layer w len ⦃ r => Holds r.val (n * 256) (up (n := n) len.val f) ⦄ := by
  have cs := consts
  have hm : n * 256 ≤ Usize.max := h.1 ▸ w.property
  obtain ⟨l0, l1, l2, l3, l4, l5, -⟩ := lens_facts hl
  unfold fips.forward_layer
  step as ⟨d, hd⟩
  step as ⟨e, he⟩
  rw [hd, Slice.len_val, Slice.length, h.1] at he
  unfold fips.forward_layer_loop up
  refine range_loop _ _ (fun b w => Holds w.val (n * 256) (layerFn len.val b
    (fun b x y => x + y * Ntt.zetas (128 / len.val + b % (128 / len.val)))
    (fun b x y => x - y * Ntt.zetas (128 / len.val + b % (128 / len.val))) f)) _ _ _ he (by simp) ((layerFn_zero _ _ _ f).symm ▸ h) ?_ ?_
  · rintro b it it' w hb e hw
    have fit := block_fits hb
    simp only [fips.forward_layer_loop.body, e, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [e2, n_val, l2] at e3
    rw [e4, n_val, l2] at e5
    step as ⟨i6, e6⟩
    have lt := Nat.mod_lt b.val l3
    rw [e5] at e6
    step as ⟨i7, e7⟩
    refine spec_bind (zeta_spec i7 (by omega)) fun z hz => ?_
    rw [e0] at e1
    refine spec_bind (forward_block_spec hw i1 len (by omega) hz) fun w1 h1 => ?_
    rw [e7, e3, e6, e1] at h1
    exact (spec_ok _).2 ⟨w1, rfl, layerFn_succ hl _ _ _ f ▸ h1⟩
  · rintro it w e hw
    simp only [fips.forward_layer_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, hw⟩

/-- ntt gives the transform of each polynomial. -/
theorem ntt_spec {w : Slice U32} {v : Vec n Fq} (h : Below q w.val v) : fips.ntt w ⦃ r => Below q r.val (nttVec v) ⦄ := by
  have cs := consts
  unfold fips.ntt
  step as ⟨l, hl⟩
  unfold fips.ntt_loop
  refine loop.spec_decr_nat (fun x => x.2.val) (fun x => ∃ f, Holds x.1.val (n * 256) f ∧ (x.2.val ∈ Ntt.lens ∨ x.2.val = 0) ∧
    ∀ (e : Fin n) (i : Fin 256), Ntt.blockEval (max 1 (2 * x.2.val)) (Moulin.Fips.part f e) i = Ntt.ntt (Ntt.elt v e) i) _ _ _ ?_ ?_
  · rintro ⟨w, len⟩ ⟨f, hw, h0 | h0, h1⟩
    · obtain ⟨l0, -, -, -, -, -, l6⟩ := lens_facts h0
      dsimp only at hw h0 h1 l0 l6
      simp only [fips.ntt_loop.body]
      rw [if_pos (by scalar_tac)]
      refine spec_bind (forward_layer_spec hw len h0) fun w1 hw1 => ?_
      step as ⟨len1, e1⟩
      refine ⟨⟨_, hw1, l6.elim (fun _ => .inr (by omega)) fun h => .inl (e1 ▸ h.1), fun e i => ?_⟩, by omega⟩
      rw [show max 1 (2 * len1.val) = len.val by omega, eval_up h0 f e.isLt i.isLt, ← h1, max_eq_right (by omega)]
    · dsimp only at hw h0 h1
      simp only [fips.ntt_loop.body]
      rw [if_neg (by scalar_tac)]
      refine (spec_ok _).2 (hw.below fun c => ?_)
      rw [nttVec, ← h1, h0, show max 1 (2 * 0) = 1 from rfl, Ntt.blockEval_one, part_place]
  · have e : l.val = 128 := by simpa using hl
    refine ⟨_, below_iff.1 h, .inl (by rw [e]; decide), fun r i => ?_⟩
    dsimp only
    rw [e, show max 1 (2 * 128) = 256 from rfl, Ntt.blockEval_all]
    simp only [part_wide]
end Refine.Helped.Fips
