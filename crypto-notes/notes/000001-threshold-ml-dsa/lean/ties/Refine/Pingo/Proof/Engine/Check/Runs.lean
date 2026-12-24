import Refine.Pingo.Proof.Engine.Check.Words
import Refine.Pingo.Proof.Engine.Ext
import Refine.Pingo.Proof.Squares.Words
/-! # Runs of 32 elements -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

theorem xor_spec (a x : Run) : check.xor a x ⦃ r => ∀ k < 32, (r.val[k]!).val = (a.val[k]!).val ^^^ (x.val[k]!).val ⦄ := by
  unfold check.xor check.xor_loop
  refine index_loop _ (fun d (o : Run) => ∀ k < 32, (o.val[k]!).val = if k < d then (a.val[k]!).val ^^^ (x.val[k]!).val else (a.val[k]!).val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro d it it' o hd e ih
    rw [side] at hd
    simp only [check.xor_loop.body, e, bind_tc_ok, lift]
    step with idx as ⟨u, hu⟩
    step with idx as ⟨v, hv⟩
    step with upd as ⟨b, hb⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [hb, row_set _ _ (by simpa using hd)]
    split
    · subst k; rw [if_pos (by omega), UScalar.val_xor, hu, hv, ih _ hd, if_neg (by omega)]
    · rw [ih k hk]; congr 1; simp; omega
  · intro it it' o e ih
    simp only [check.xor_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun k hk => by rw [ih k hk, if_pos (by rw [side]; exact hk)]⟩
theorem run_double_spec (x : Runs) : check.double x ⦃ r => ∀ i < 32, runAt τ r i = τ.z * runAt τ x i ⦄ := by
  unfold check.double
  iterate 8 (step with idx as ⟨_, h0⟩; subst h0)
  (step with idx_mut as ⟨a, b, ha, h0⟩; subst h0)
  (step with idx as ⟨_, h0⟩; subst h0)
  step with xor_spec as ⟨a1, h1⟩
  (step with idx_mut as ⟨c, b, hc, h0⟩; subst h0)
  (step with idx as ⟨_, h0⟩; subst h0)
  step with xor_spec as ⟨a3, h3⟩
  (step with idx_mut as ⟨d, b, hd, h0⟩; subst h0)
  (step with idx as ⟨_, h0⟩; subst h0)
  step with xor_spec as ⟨a4, h4⟩
  intro i hi
  have s := τ.small
  have t := two_eq τ
  simp only [Array.set_val_eq, Array.make, Array.from_val, UScalar.ofNatCore_val_eq, List.set_cons_succ, List.set_cons_zero,
    List.getElem!_cons_succ, List.getElem!_cons_zero] at ha hc hd
  simp only [runAt, planes, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Array.set_val_eq, Array.make, Array.from_val,
    UScalar.ofNatCore_val_eq, List.set_cons_succ, List.set_cons_zero, List.getElem!_cons_succ, List.getElem!_cons_zero, h1 i hi, h3 i hi, h4 i hi,
    ha, hc, hd, plane_xor]
  linear_combination (-plane τ ((x.val[7]!).val[i]!).val) * s
/-- The eight words of place i, read by φ. -/
def val2 (φ : ℕ → τ.E) (x : Runs) (i : ℕ) : τ.E := ∑ c ∈ range 8, τ.z ^ c * φ (g2 x c i).val
theorem bit_one (x : U8) (d : Usize) (y : U8) (h : y.val = x.val >>> d.val) : (y &&& 1#u8) = 1#u8 ↔ x.val.testBit d.val := by
  rw [UScalar.eq_equiv, UScalar.val_and, h, Nat.testBit, show (1#u8).val = 1 from rfl, Nat.and_comm]
  have : 1 &&& x.val >>> d.val ≤ 1 := Nat.and_le_left
  simp only [bne_iff_ne]; omega
theorem add_scaled_gen (φ : ℕ → τ.E) (hφ : ∀ x y, φ (x ^^^ y) = φ x + φ y) (Q : ℕ → Prop) (hQ : ∀ x y, Q x → Q y → Q (x ^^^ y)) (a x : Runs) (s : U8)
    (qa : ∀ c < 8, ∀ i < 32, Q (g2 a c i).val) (qx : ∀ c < 8, ∀ i < 32, Q (g2 x c i).val) : check.add_scaled a x s ⦃ r =>
      (∀ c < 8, ∀ i < 32, Q (g2 r c i).val) ∧ ∀ i < 32, val2 τ φ r i = val2 τ φ a i + τ.byte s.val * val2 τ φ x i ⦄ := by
  have inner (o : Runs) (k : U8) (c : Usize) (hc : c.val < 8) : check.add_scaled_loop0_loop0 ⟨0#usize, 8#usize⟩ o x k c ⦃ r => ∀ e < 8, ∀ i < 32,
      (g2 r e i).val = if k.val.testBit e then (g2 o e i).val ^^^ (g2 x c.val i).val else (g2 o e i).val ⦄ := by
    unfold check.add_scaled_loop0_loop0
    refine index_loop _ (fun d (r : Runs) => ∀ e < 8, ∀ i < 32, (g2 r e i).val =
      if e < d ∧ k.val.testBit e then (g2 o e i).val ^^^ (g2 x c.val i).val else (g2 o e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro d it it' r hd e ih
      have hd : d.val < 8 := by simpa using hd
      simp only [check.add_scaled_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨y, hy⟩
      have b := bit_one k d y hy
      split
      · (step with idx_mut as ⟨u, bk, hu, h0⟩; subst h0)
        step with idx as ⟨v, hv⟩
        step with xor_spec as ⟨w, hw⟩
        refine ⟨_, rfl, fun f hf i hi => ?_⟩
        rw [g2_row _ _ (by simpa using hd)]
        split
        · subst f
          have := ih _ hd i hi
          rw [if_neg (by omega)] at this
          rw [if_pos ⟨by omega, b.1 ‹_›⟩, hw i hi, hu, hv, ← this]; rfl
        · rw [ih f hf i hi]; congr 1; simp; omega
      · refine (spec_ok _).2 ⟨_, rfl, fun f hf i hi => ?_⟩
        rw [ih f hf i hi]; congr 1
        have : ¬ k.val.testBit d.val := fun h => absurd (b.2 h) ‹_›
        by_cases c : f = d.val
        · simp [c, this]
        · simp; omega
    · intro it it' r e ih
      simp only [check.add_scaled_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun f hf i hi => by rw [ih f hf i hi]; simp [hf]⟩
  unfold check.add_scaled check.add_scaled_loop0
  refine index_loop _ (fun d (y : Runs × U8) => τ.byte y.2.val = τ.z ^ d * τ.byte s.val ∧ (∀ c < 8, ∀ i < 32, Q (g2 y.1 c i).val) ∧ ∀ i < 32,
    val2 τ φ y.1 i = val2 τ φ a i + τ.byte s.val * ∑ c ∈ range d, τ.z ^ c * φ (g2 x c i).val) _ _ _ _ (by simp) ⟨by simp, qa, by simp⟩ ?_ ?_
  · rintro d it it' ⟨o, k⟩ hd e ⟨i1, i2, i3⟩
    have hd : d.val < 8 := by simpa using hd
    simp only [check.add_scaled_loop0.body, e, bind_tc_ok]
    step with inner as ⟨r, hr⟩
    step with double_spec τ as ⟨k', hk⟩
    refine ⟨_, rfl, by rw [hk, i1]; ring, fun c hc i hi => ?_, fun i hi => ?_⟩
    · rw [hr c hc i hi]; split
      exacts [hQ _ _ (i2 c hc i hi) (qx _ hd i hi), i2 c hc i hi]
    · have : val2 τ φ r i = val2 τ φ o i + τ.byte k.val * φ (g2 x d.val i).val := by
        rw [val2, val2, Tower.byte, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [hr c (Finset.mem_range.1 hc) i hi]
        cases k.val.testBit c <;> simp [hφ]; ring
      dsimp only at *
      rw [this, i3 i hi, i1, Finset.sum_range_succ]; ring
  · rintro it it' ⟨o, k⟩ e ⟨i1, i2, i3⟩
    simp only [check.add_scaled_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, i2, i3⟩
theorem add_scaled_spec (a x : Runs) (s : U8) : check.add_scaled a x s ⦃ r => ∀ i < 32, runAt τ r i = runAt τ a i + τ.byte s.val * runAt τ x i ⦄ :=
  spec_mono (add_scaled_gen τ (plane τ) (plane_xor τ) (fun _ => True) (by simp) a x s (by simp) (by simp)) fun _ h => h.2
theorem masks_val (m : Runs) (i : ℕ) : ∑ c ∈ range 8, bitE τ ((m.val[c]!).val[i]!).val 0 * τ.z ^ c = val2 τ (bitE τ · 0) m i :=
  Finset.sum_congr rfl fun _ _ => mul_comm ..
theorem add_scaled_masks {a x : Runs} {u y} (ha : IsMasks τ a u) (hx : IsMasks τ x y) (s : U8) :
    check.add_scaled a x s ⦃ r => IsMasks τ r fun i => u i + τ.byte s.val * y i ⦄ :=
  spec_mono (add_scaled_gen τ (bitE τ · 0) (fun _ _ => bitE_xor τ ..) (fun x => x = 0 ∨ x = 2 ^ 32 - 1)
    (by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp) a x s ha.1 hx.1) fun _ h =>
      ⟨h.1, fun i hi => by rw [masks_val, h.2 i hi, ← masks_val, ← masks_val, ha.2 i hi, hx.2 i hi]⟩
theorem zero_masks : IsMasks τ (Array.repeat 8#usize (Array.repeat 32#usize 0#u32)) 0 :=
  ⟨fun c hc i hi => .inl (congrArg (·.val) (g2_repeat (N := 32#usize) (M := 8#usize) 0#u32 c i hc hi)), fun i hi => Finset.sum_eq_zero fun c hc => by
    have : _ = 0 := congrArg (·.val) (g2_repeat (N := 32#usize) (M := 8#usize) 0#u32 c i (Finset.mem_range.1 hc) hi)
    rw [g2] at this; rw [this]; simp [bitE]⟩
theorem zero_runs (i : ℕ) (hi : i < 32) : runAt τ (Array.repeat 8#usize (Array.repeat 32#usize 0#u32)) i = 0 :=
  planes_zero τ fun c hc => congrArg (·.val) (g2_repeat (N := 32#usize) (M := 8#usize) 0#u32 c i hc hi)
/-- Masks from bits. -/
theorem masks_of {m : Runs} {b : ℕ → ℕ → Bool} (h : ∀ c < 8, ∀ i < 32, (g2 m c i).val = if b c i then 2 ^ 32 - 1 else 0) :
    IsMasks τ m fun i => ∑ c ∈ range 8, ((b c i).toNat : τ.E) * τ.z ^ c :=
  ⟨fun c hc i hi => by have := h c hc i hi; rw [g2] at this; rw [this]; split <;> simp, fun i hi => Finset.sum_congr rfl fun c hc => by
    have := h c (Finset.mem_range.1 hc) i hi
    rw [g2] at this; rw [this]; cases b c i <;> simp [bitE]⟩
theorem neg_bit (x y : U32) (i : ℕ) (n : ℕ) (h : x.val = n >>> i) (hy : y.val = (2 ^ 32 - (x &&& 1#u32).val) % 2 ^ 32) :
    y.val = if n.testBit i then 2 ^ 32 - 1 else 0 := by
  rw [hy, UScalar.val_and, h, Nat.testBit, show (1#u32).val = 1 from rfl, Nat.and_comm]
  have : 1 &&& n >>> i ≤ 1 := Nat.and_le_left
  rcases (show 1 &&& n >>> i = 0 ∨ 1 &&& n >>> i = 1 by omega) with e | e <;> rw [e] <;> rfl
theorem loan (r : Runs) : (do let (a, back) ← pingo.core.hint.black_box r; ok (back a) : Result Runs) = ok r := by
  simp [pingo.core.hint.black_box, Boxed.box]
theorem wire_masks_spec (x : small.Wire) (W : ℕ) (hx : x.val.length = 8 * W) (k : Usize) (hk : 32 ∣ k.val) (hW : k.val / 64 < W) :
    check.masks x k ⦃ r => IsMasks τ r fun i => wireAt τ x.val W (k.val + i) ⦄ := by
  have inner (o : Runs) (c : Usize) (hc : c.val < 8) (b : U32) : check.masks_loop0_loop0 ⟨0#usize, check.SIDE⟩ o c b ⦃ r => ∀ e < 8, ∀ i < 32,
      (g2 r e i).val = if e = c.val then (if b.val.testBit i then 2 ^ 32 - 1 else 0) else (g2 o e i).val ⦄ := by
    unfold check.masks_loop0_loop0
    refine index_loop _ (fun d (r : Runs) => ∀ e < 8, ∀ i < 32, (g2 r e i).val =
      if e = c.val ∧ i < d then (if b.val.testBit i then 2 ^ 32 - 1 else 0) else (g2 o e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro d it it' r hd e ih
      rw [side] at hd
      simp only [check.masks_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨y, hy⟩
      step as ⟨w, hw⟩
      (step with idx_mut as ⟨u, bk, hu, h0⟩; subst h0)
      step with upd as ⟨v, hv⟩
      refine ⟨_, rfl, fun f hf i hi => ?_⟩
      rw [g2_row _ _ (by simpa using hc)]
      split
      · subst f
        rw [hv, row_set _ _ (by simpa using hd)]
        split
        · subst i; rw [if_pos ⟨rfl, by omega⟩, neg_bit y w d.val b.val hy hw]
        · rw [hu, ← g2, ih _ hc i hi]; congr 1; simp; omega
      · rw [ih f hf i hi]; simp [*]
    · intro it it' r e ih
      simp only [check.masks_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun f hf i hi => by rw [ih f hf i hi]; simp [side, hi]⟩
  unfold check.masks small.Wire.words
  have big : x.val.length ≤ Usize.max := x.property
  step as ⟨w, hw⟩
  replace hw : w.val = W := by rw [hw]; simp [hx]
  have outer : check.masks_loop0 ⟨0#usize, 8#usize⟩ x k (Array.repeat 8#usize (Array.repeat 32#usize 0#u32)) w ⦃ r => ∀ c < 8, ∀ i < 32,
      (g2 r c i).val = if (x.val[c * W + (k.val + i) / 64]!).val.testBit ((k.val + i) % 64) then 2 ^ 32 - 1 else 0 ⦄ := by
    unfold check.masks_loop0
    refine index_loop _ (fun d (y : small.Wire × Runs) => y.1 = x ∧ ∀ c < d, ∀ i < 32, (g2 y.2 c i).val =
      if (x.val[c * W + (k.val + i) / 64]!).val.testBit ((k.val + i) % 64) then 2 ^ 32 - 1 else 0) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro d it it' ⟨_, r⟩ hd e ⟨rfl, ih⟩
      have hd : d.val < 8 := by simpa using hd
      have : d.val * W + W ≤ 8 * W := by nlinarith
      simp only [check.masks_loop0.body, e, bind_tc_ok, lift]
      have m : d.val * w.val ≤ Usize.max := by rw [hw]; exact le_trans (by omega) (hx ▸ big)
      have hx' := hx
      have big' := hx ▸ big
      dsimp only at hx' big'
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      rw [hw] at ha
      step as ⟨j, hj⟩
      step as ⟨u, hu⟩
      step as ⟨s, hs⟩
      step as ⟨t, ht⟩
      step with inner as ⟨r', hr⟩
      refine ⟨_, rfl, rfl, fun c hc i hi => ?_⟩
      rw [hr c (by omega) i hi]
      split
      · subst c
        rw [UScalar.cast_val_eq, ht, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hs, hu, show (k.val + i) / 64 = k.val / 64 by omega,
          show (k.val + i) % 64 = k.val % 64 + i by omega, ← hb, ← ha, ← hj, getElem!_pos _ _ (by omega)]
        simp [hi, UScalarTy.numBits]
      · exact ih c (by omega) i hi
    · rintro it it' ⟨_, r⟩ e ⟨rfl, ih⟩
      simp only [check.masks_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ih⟩
  step with outer as ⟨r, hr⟩
  rw [loan]
  exact (spec_ok _).2 (masks_of τ hr)
theorem plane_mask (x m : ℕ) (hx : x < 2 ^ 32) (h : m = 0 ∨ m = 2 ^ 32 - 1) : plane τ (x &&& m) = bitE τ m 0 * plane τ x := by
  rcases h with rfl | rfl
  · simp [plane, bitE]
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]; simp [bitE]
theorem add_weighed_spec (a : Runs) (mul : Std.Array Runs 8#usize) (m : Runs) {w y : ℕ → τ.E}
    (hw : ∀ c < 8, ∀ i < 32, runAt τ mul.val[c]! i = τ.z ^ c * w i) (hm : IsMasks τ m y) :
    check.add_weighed a mul m ⦃ r => ∀ i < 32, runAt τ r i = runAt τ a i + w i * y i ⦄ := by
  have inner (o : Runs) (c d : Usize) (hc : c.val < 8) (hd : d.val < 8) : check.add_weighed_loop0_loop0_loop0 ⟨0#usize, check.SIDE⟩ o mul m c d ⦃ r =>
      ∀ e < 8, ∀ i < 32, (g2 r e i).val = if e = d.val then (g2 o e i).val ^^^ ((g2 mul.val[c.val]! e i).val &&& (g2 m c.val i).val) else (g2 o e i).val ⦄ := by
    unfold check.add_weighed_loop0_loop0_loop0
    refine index_loop _ (fun k (r : Runs) => ∀ e < 8, ∀ i < 32, (g2 r e i).val = if e = d.val ∧ i < k then
      (g2 o e i).val ^^^ ((g2 mul.val[c.val]! e i).val &&& (g2 m c.val i).val) else (g2 o e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' r hk e ih
      rw [side] at hk
      simp only [check.add_weighed_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
      iterate 9 (step with idx as ⟨_, h0⟩; subst h0)
      (step with idx_mut as ⟨u, bk, hu, h0⟩; subst h0)
      step with upd as ⟨v, hv⟩
      refine ⟨_, rfl, fun f hf i hi => ?_⟩
      rw [g2_row _ _ (by simpa using hd)]
      split
      · subst f
        rw [hv, row_set _ _ (by simpa using hk)]
        split
        · subst i
          have := ih _ hd _ hk
          rw [if_neg (by omega)] at this
          rw [if_pos ⟨rfl, by omega⟩, UScalar.val_xor, UScalar.val_and, ← this]; rfl
        · rw [hu, ← g2, ih _ hd i hi]; congr 1; simp; omega
      · rw [ih f hf i hi]; simp [*]
    · intro it it' r e ih
      simp only [check.add_weighed_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun f hf i hi => by rw [ih f hf i hi]; simp [side, hi]⟩
  have middle (o : Runs) (c : Usize) (hc : c.val < 8) : check.add_weighed_loop0_loop0 ⟨0#usize, 8#usize⟩ o mul m c ⦃ r =>
      ∀ e < 8, ∀ i < 32, (g2 r e i).val = (g2 o e i).val ^^^ ((g2 mul.val[c.val]! e i).val &&& (g2 m c.val i).val) ⦄ := by
    unfold check.add_weighed_loop0_loop0
    refine index_loop _ (fun k (r : Runs) => ∀ e < 8, ∀ i < 32, (g2 r e i).val = if e < k then
      (g2 o e i).val ^^^ ((g2 mul.val[c.val]! e i).val &&& (g2 m c.val i).val) else (g2 o e i).val) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' r hk e ih
      have hk : k.val < 8 := by simpa using hk
      simp only [check.add_weighed_loop0_loop0.body, e, bind_tc_ok]
      step with inner as ⟨r', hr⟩
      refine ⟨_, rfl, fun f hf i hi => ?_⟩
      rw [hr f hf i hi, ih f hf i hi]
      split
      · subst f; simp
      · congr 1; simp; omega
    · intro it it' r e ih
      simp only [check.add_weighed_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, fun f hf i hi => by rw [ih f hf i hi]; simp [hf]⟩
  unfold check.add_weighed check.add_weighed_loop0
  refine index_loop _ (fun k (r : Runs) => ∀ i < 32, runAt τ r i = runAt τ a i + w i * ∑ c ∈ range k, bitE τ (g2 m c i).val 0 * τ.z ^ c)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e ih
    have hk : k.val < 8 := by simpa using hk
    simp only [check.add_weighed_loop0.body, e, bind_tc_ok]
    step with middle as ⟨r', hr⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    have : runAt τ r' i = runAt τ r i + bitE τ (g2 m k.val i).val 0 * runAt τ mul.val[k.val]! i := by
      simp only [runAt, planes, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := hr c (Finset.mem_range.1 hc) i hi
      rw [g2] at this
      rw [this, plane_xor, plane_mask τ _ (g2 m k.val i).val (U32.lt_succ_max _) (hm.1 _ hk i hi)]; simp only [g2]; ring
    rw [this, ih i hi, hw _ hk i hi, Finset.sum_range_succ]; ring
  · intro it it' r e ih
    simp only [check.add_weighed_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun i hi => by rw [ih i hi, ← hm.2 i hi]; rfl⟩

end Refine.Pingo.Eng
