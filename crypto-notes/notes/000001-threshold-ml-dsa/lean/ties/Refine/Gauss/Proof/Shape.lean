import Refine.Gauss.Proof.Lanes
import Refine.Gauss.Proof.Width
/-! # The three public calls, and the model at 44 lanes -/
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Rust Rime.Lemmas.Sampler

@[step] theorem new_spec (one two : U64 × U64) (l k : Usize)
    (h : Fits (one.1.val, one.2.val) (two.1.val, two.2.val) l.val k.val) :
    Shape.new one two l k ⦃ s => IsShape s (one.1.val, one.2.val) (two.1.val, two.2.val) l.val k.val ⦄ := by
  obtain ⟨a, b⟩ := one
  obtain ⟨c, d⟩ := two
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id h
  unfold Shape.new
  dsimp only at h5 h6 ⊢
  refine spec_bind (width_spec a b h1) fun w1 k1 => spec_bind (width_spec c d h2) fun w2 k2 => ?_
  have e1 : w1.bits.val = (ladder a.val b.val).sum := k1.bits
  have e2 : w2.bits.val = (ladder c.val d.val).sum := k2.bits
  have e3 : w2.levels.val = (ladder c.val d.val).length := k2.levels
  rw [← e1, ← e2] at h6
  rw [← e3] at h5
  clear e1 e2 e3
  step as ⟨i4, g4⟩
  step as ⟨L, gL⟩
  step
  step
  step
  step as ⟨i5, g5⟩
  step as ⟨i6, g6⟩
  step as ⟨i7, g7⟩
  step as ⟨i8, g8⟩
  step as ⟨i9, g9⟩
  step as ⟨i10, g10⟩
  step as ⟨i11, g11⟩
  step as ⟨i12, g12⟩
  step as ⟨i13, g13⟩
  step
  exact ⟨h, k1, k2, rfl, rfl⟩
@[step] theorem blocks_spec {s : Shape} {v₁ v₂ : ℕ × ℕ} {l k : ℕ} (h : IsShape s v₁ v₂ l k) :
    Shape.blocks s ⦃ n => n.val = 64 * ((l + k) / 2) ⦄ := by
  have := h.l_eq; have := h.k_eq; have := h.fits.2.2.2.1
  unfold Shape.blocks
  step as ⟨i, e⟩
  step as ⟨j, f⟩
  step as ⟨n, g⟩
  omega
@[step] theorem sample_spec {s : Shape} {v₁ v₂ : ℕ × ℕ} {l k : ℕ} (h : IsShape s v₁ v₂ l k) (blocks : Slice Block)
    (one two : Slice Poly) (hb : blocks.val.length = 64 * ((l + k) / 2)) (h1 : one.val.length = l) (h2 : two.val.length = k) :
    Shape.sample s blocks one two ⦃ r => Drawn v₁ v₂ l k blocks.val r.1 r.2.1.val r.2.2.val ⦄ := by
  have := h.l_eq; have := h.k_eq
  obtain ⟨a1, a2, -, f15, -, fit⟩ := h.fits
  unfold Shape.sample
  refine spec_bind (blocks_spec h) fun n hn => ?_
  step
  step
  step
  refine spec_bind (sample_core _ _ blocks one two _ _ l k h.one h.two h1 h2 f15 hb (by rwa [blk_m, blk_m])) ?_
  rintro ⟨b, x, y⟩ ⟨e, l1, l2, k1, k2⟩
  dsimp only at e l1 l2 k1 k2
  simp only [Std.uncurry_apply_pair, spec_ok]
  refine ⟨⟨l1, l2⟩, by rw [← e]; cases b <;> rfl, k1, k2, ⟨bound_lt a1, fun j hj c hc => ?_⟩, ⟨bound_lt a2, fun j hj c hc => ?_⟩⟩
  · rw [k1 j hj c hc]; exact lane_le a1 ..
  · rw [k2 j hj c hc]; exact lane_le a2 ..

theorem bit_strings (blocks : List Block) : Rime.Strings.bit (strings blocks) = bit 5 blocks := by
  funext i p
  unfold Rime.Strings.bit bit
  split
  · rename_i h
    rw [decide_eq_true (by omega), Bool.true_and, show p / 1088 = p / 8 / 136 by omega]
    unfold strings fixed fix
    dsimp only
    rw [bytes_getD (by simp; omega), getElem!_pos _ (p / 8 % 136) (by simp; omega)]
  · rename_i h
    rw [decide_eq_false (by omega), Bool.false_and]
theorem value_lane (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ) : value X b1 b2 g =
    (lane 44 X (if g < 20 then b1 else b2) g (ladBit X b1.m.sum g), tied 44 X (if g < 20 then b1 else b2) g) := by
  have : high 44 X g = hiOf X g := by unfold high hiOf; congr 1; funext t; omega
  unfold lane tied
  rw [this]; rfl
theorem agrees : Agrees := by
  intro v₁ v₂ blocks good one two h
  unfold Rime.gaussianSample
  rw [bit_strings]
  have e : (sampleVec (bit 5 blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).2 = !good := by
    rw [h.flag, Bool.not_not]
    simp only [sampleVec, ties, value_lane, fails]
  have v (p : ℕ) (hp : p < 2816) : (sampleVec (bit 5 blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).1.getD p 0 =
      (value (bit 5 blocks (p % 256 % 64)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) (4 * (p / 256) + p % 256 / 64)).1 := by
    unfold sampleVec; rw [map_range_getD _ _ hp]
  generalize sampleVec (bit 5 blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = r at e v ⊢
  dsimp only
  rw [e]
  cases good
  · rfl
  refine congrArg some (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> have := i.isLt <;> dsimp only [flat]
  · rw [v _ (by omega), value_lane, h.one_eq _ (by omega) _ (by omega), first, if_pos (by omega)]
    refine congrArg (lane 44 _ _ _) (funext fun r => ?_)
    rw [ladBit, if_pos (by omega)]
  · rw [v _ (by omega), value_lane, h.two_eq _ (by omega) _ (by omega), second, if_neg (by omega),
      show (1280 + i.val) % 256 = i.val % 256 by omega, show (1280 + i.val) / 256 = 5 + i.val / 256 by omega,
      show 4 * (5 + i.val / 256) + i.val % 256 / 64 = 4 * 5 + (4 * (i.val / 256) + i.val % 256 / 64) by omega]
    refine congrArg (lane 44 _ _ _) (funext fun r => ?_)
    rw [ladBit, if_neg (by omega)]
    refine congrArg (bit 5 blocks _) ?_
    omega
theorem rows_fit : Rows := by
  unfold Rows; decide +kernel
end Refine.Gauss
