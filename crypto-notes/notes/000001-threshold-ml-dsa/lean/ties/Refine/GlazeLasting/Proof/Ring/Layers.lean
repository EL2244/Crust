import Refine.GlazeLasting.Proof.Ring.Passes
/-! # The eight layers of each transform, and the moves between a list and its groups -/
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.Moulin.Slots
variable [L : Quad.Laws] {four roots : Fours} {w : ZQ} {x : ℕ → ℕ → ZQ}

theorem forward_layer (hw : w ^ 256 = -1) (hr : All roots.val 256 (2 ^ 27) fun i _ => w ^ i) {β b : ℕ} (hβ : β < 8) (c len : Usize) (k : U8)
    (hl : len.val = 128 / 2 ^ β) (hc : c.val = 2 ^ β) (hk : k.val = 2 ^ β) (hb : b + 2 ^ 28 ≤ 2 ^ 32)
    (h : All four.val 256 b fun n l => level w (x l) β (2 * len.val) n) :
    ring.forward_loop0_loop1_loop0 ⟨0#usize, c⟩ roots four len k ⦃ t k' => All t.val 256 (b + 2 ^ 28) (fun n l => level w (x l) (β + 1) len.val n) ∧
      k'.val = 2 ^ (β + 1) % 256 ⦄ := by
  have facts : ∀ β < 8, 2 * (128 / 2 ^ β) * 2 ^ β = 256 ∧ 0 < 128 / 2 ^ β ∧ 2 ^ β ≤ 128 := by decide
  obtain ⟨f1, f2, f3⟩ := facts β hβ
  rw [← hl] at f1 f2
  have := usize_big
  unfold ring.forward_loop0_loop1_loop0
  refine index_loop _ (fun j (s : Fours × U8) => Mid s.1.val b (fun n l => level w (x l) β (2 * len.val) n) (fun n l => level w (x l) (β + 1) len.val n)
    (· < 2 * len.val * j) ∧ s.2.val = (2 ^ β + j) % 256) _ _ _ _ (by simp) ⟨Mid.start h fun n _ => by simp, by simp; omega⟩ ?_ ?_
  · rintro j it it' ⟨s, m⟩ hj e ⟨h1, h2⟩
    dsimp only at h1 h2 hj
    have fit : 2 * len.val * j.val + 2 * len.val ≤ 256 := by
      have := Nat.mul_le_mul_left (2 * len.val) (show j.val + 1 ≤ 2 ^ β by omega)
      rw [f1, mul_add, mul_one] at this; exact this
    unfold ring.forward_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    have ij : i.val * j.val = 2 * len.val * j.val := by rw [hi]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have ij : i2.val * j.val = 2 * len.val * j.val := by rw [hi2]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have e1 : i1.val = 2 * len.val * j.val := by omega
    have hm : m.val = 2 ^ β + j.val := by omega
    step with forward_block (rt := (w ^ ·)) i1 i4 len m hr (e1 ▸ h1) (by omega) hb f2 (by omega)
      (fun i hi l _ => by rw [e1, hm]; exact level_step hw (x l) hβ (by omega) hi) as ⟨t, ht⟩
    simp only [lift, bind_tc_ok]
    refine spec_ok _ |>.2 ⟨_, rfl, ht.congr fun n _ => by rw [e1, mul_add, mul_one], ?_⟩
    simp only [core.num.U8.wrapping_add_val_eq]
    simp [hm, U8.size, U8.numBits, add_assoc]
  · rintro it it' ⟨s, m⟩ e ⟨h1, h2⟩
    unfold ring.forward_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    dsimp only at h1 h2
    exact spec_ok _ |>.2 ⟨_, rfl, h1.stop fun n hn => by rw [hc, f1]; exact hn, by rw [h2, hc, pow_succ, mul_two]⟩

theorem forward_layers (hw : w ^ 256 = -1) (hr : All roots.val 256 (2 ^ 27) fun i _ => w ^ i) (len : Usize) (hl : len.val = 128)
    (h : All four.val 256 (2 ^ 27) fun n l => x l n) : ring.forward_loop0_loop1 roots four len 1#u8 ⦃ t =>
      All t.val 256 (2 ^ 32) fun n l => ∑ u ∈ range 256, x l u * (w ^ (2 * Fips204.bitRev8 n + 1)) ^ u ⦄ := by
  unfold ring.forward_loop0_loop1
  refine loop.spec_decr_nat (fun z => z.2.1.val) (fun z => ∃ β ≤ 8, z.2.1.val = 128 / 2 ^ β ∧ z.2.2.val = 2 ^ β % 256 ∧
    All z.1.val 256 (2 ^ 27 + β * 2 ^ 28) fun n l => level w (x l) β (256 / 2 ^ β) n) _ _ _ ?_
    ⟨0, by omega, hl, rfl, h.congr fun n hn l _ => (level_zero _ hn).symm⟩
  rintro ⟨s, m, k⟩ ⟨β, hβ, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have facts : ∀ β < 8, 2 * (128 / 2 ^ β) = 256 / 2 ^ β ∧ 256 / (256 / 2 ^ β) = 2 ^ β ∧ 2 ^ β % 256 = 2 ^ β ∧ 128 / 2 ^ β / 2 = 128 / 2 ^ (β + 1) ∧
    256 / 2 ^ (β + 1) = 128 / 2 ^ β ∧ 0 < 128 / 2 ^ β ∧ 128 / 2 ^ β ≤ 128 := by decide
  unfold ring.forward_loop0_loop1.body
  dsimp only
  split
  · next ge =>
    have lt : β < 8 := by
      by_contra c
      obtain rfl : β = 8 := by omega
      have : 1 ≤ m.val := by scalar_tac
      omega
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := facts β lt
    have := usize_big
    step as ⟨i, hi⟩
    step as ⟨c, hc⟩
    step with forward_layer (x := x) hw hr lt c m k h1 (by rw [hc, degree_val, hi, h1, f1, f2]) (h2.trans f3) (b := 2 ^ 27 + β * 2 ^ 28) (by omega)
      (by rw [h1, f1]; exact h3) as ⟨t, k', ht, hk'⟩
    step as ⟨m', hm'⟩
    refine ⟨⟨β + 1, lt, by rw [hm', h1, f4], hk', ?_⟩, by omega⟩
    rw [f5, ← h1, add_mul, one_mul, ← add_assoc]; exact ht
  · next ge =>
    have : β = 8 := by
      by_contra c
      have := (facts β (by omega)).2.2.2.2.2.1
      exact ge (by scalar_tac)
    subst this
    exact spec_ok _ |>.2 ((h3.mono (by norm_num)).congr fun n hn l _ => level_last _ hn)

theorem backward_layer (hw : w ^ 256 = -1) (hr : All roots.val 256 (2 ^ 27) fun i _ => w ^ i) {t b : ℕ} (ht : t < 8) (c len : Usize)
    (hl : len.val = 2 ^ t) (hc : c.val = 128 / 2 ^ t) (hb : b + 2 ^ 28 ≤ 2 ^ 32) (h : All four.val 256 b fun n l => stage (w ^ 2) (x l) (2 ^ t) n) :
    ring.backward_loop0_loop1_loop0 ⟨0#usize, c⟩ four roots len ⦃ r => All r.val 256 (b + 2 ^ 28) fun n l => stage (w ^ 2) (x l) (2 * 2 ^ t) n ⦄ := by
  have facts : ∀ t < 8, 2 * 2 ^ t * (128 / 2 ^ t) = 256 := by decide
  have f1 := facts t ht
  have p : 0 < 2 ^ t := by positivity
  unfold ring.backward_loop0_loop1_loop0
  refine index_loop _ (fun j (s : Fours) => Mid s.val b (fun n l => stage (w ^ 2) (x l) (2 ^ t) n) (fun n l => stage (w ^ 2) (x l) (2 * 2 ^ t) n)
    (· < 2 * 2 ^ t * j)) _ _ _ _ (by simp) (Mid.start h fun n _ => by simp) ?_ ?_
  · rintro j it it' s hj e h1
    have fit : 2 * 2 ^ t * j.val + 2 * 2 ^ t ≤ 256 := by
      have := Nat.mul_le_mul_left (2 * 2 ^ t) (show j.val + 1 ≤ 128 / 2 ^ t by omega)
      rw [f1, mul_add, mul_one] at this; exact this
    unfold ring.backward_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    step with backward_block (rt := (w ^ ·)) len j hr (by rw [hl]) h1 hb (by omega) (by omega)
      (fun i hi l _ => by rw [hl] at hi ⊢; exact stage_pair hw (x l) ht fit hi) as ⟨r, hr'⟩
    exact ⟨_, rfl, hr'.congr fun n _ => by rw [hl, mul_add, mul_one]⟩
  · rintro it it' s e h1
    unfold ring.backward_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h1.stop fun n hn => by rw [hc, f1]; exact hn⟩

theorem backward_layers (hw : w ^ 256 = -1) (hr : All roots.val 256 (2 ^ 27) fun i _ => w ^ i)
    (h : All four.val 256 (2 ^ 27) fun n l => x l n) : ring.backward_loop0_loop1 four roots 1#usize ⦃ r =>
      All r.val 256 (2 ^ 32) fun n l => stage (w ^ 2) (fun i => x l (brv i)) 256 n ⦄ := by
  unfold ring.backward_loop0_loop1
  refine loop.spec_decr_nat (fun z => 256 - z.2.val) (fun z => ∃ t ≤ 8, z.2.val = 2 ^ t ∧
    All z.1.val 256 (2 ^ 27 + t * 2 ^ 28) fun n l => stage (w ^ 2) (fun i => x l (brv i)) (2 ^ t) n) _ _ _ ?_
    ⟨0, by omega, rfl, h.congr fun n hn l _ => (stage_first _ _ hn).symm⟩
  rintro ⟨s, m⟩ ⟨t, ht, h1, h3⟩
  dsimp only at h1 h3
  have facts : ∀ t < 8, 256 / (2 * 2 ^ t) = 128 / 2 ^ t ∧ 2 ^ t ≤ 128 ∧ 0 < 2 ^ t := by decide
  have dv := degree_val
  unfold ring.backward_loop0_loop1.body
  dsimp only
  split
  · next lt =>
    have lt : t < 8 := by
      by_contra c
      obtain rfl : t = 8 := by omega
      have : m.val < params.DEGREE.val := lt
      omega
    obtain ⟨f1, f2, f3⟩ := facts t lt
    have := usize_big
    step as ⟨i, hi⟩
    step as ⟨c, hc⟩
    step with backward_layer (x := fun l i => x l (brv i)) hw hr lt c m h1 (by rw [hc, dv, hi, h1, f1]) (b := 2 ^ 27 + t * 2 ^ 28) (by omega) h3 as ⟨r, hr'⟩
    step as ⟨m', hm'⟩
    refine ⟨⟨t + 1, lt, by rw [hm', h1, pow_succ], ?_⟩, by omega⟩
    rw [pow_succ' 2 t, add_mul, one_mul, ← add_assoc]; exact hr'
  · next ge =>
    have : t = 8 := by
      by_contra c
      have := (facts t (by omega)).2.1
      exact ge (show m.val < params.DEGREE.val by omega)
    subst this
    exact spec_ok _ |>.2 (h3.mono (by norm_num))
end Refine.GlazeLasting.Ring
