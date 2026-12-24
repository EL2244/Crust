import Refine.Pingo.Proof.Locks.BitPointsAdd
/-! # One batch, and the four lanes of a cell -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

/-- The weight of set i toward a place, and what lane l of a batch adds to cell c before the weight is halved. -/
def toward (s : seeds.Seeds) (p i : ℕ) : ℤ := if (setOf s i).testBit p then 0 else weightOf s i
def lack (s : seeds.Seeds) (y : List Usize) (b : seeds.Batch) (a l : ℕ) : ℤ := -live b l * toward s (y[a]!).val (idx b l)
def bitAt (st : ℕ → Masks.Stream) (n c i : ℕ) : ℤ := ((st i (16 * (n + c / 13) + c % 13)).toNat : ℕ)
/-- What a batch adds to the cells of A signers, with half as the half of the weight. -/
def gain (half : ℤ → ℤ) (s : seeds.Seeds) (y : List Usize) (st : ℕ → Masks.Stream) (n A : ℕ) (b : seeds.Batch) (c l : ℕ) : ℤ :=
  if c / 13 < A then bitAt st n c (idx b l) * half (lack s y b (c / 13) l) else 0

theorem batch_spec (hw : Words64) (s : seeds.Seeds) (y : Slice Usize) (hy : ∀ p ∈ y.val, p.val < 32) (hl : y.length ≤ 17) (k : Usize)
    (hk : k.val < 2 ^ 16) (bs : alloc.vec.Vec seeds.Batch) (i : Usize) (hi : i.val < bs.val.length) (fb : Fine s bs.val[i.val]) (r : seeds.Room)
    {st : ℕ → Masks.Stream} {c} (hr : Bits r.words.val (fun l => st (idx bs.val[i.val] l)) c) (hc : c < r.words.val.length)
    (hn : y.length * (k.val + 1) ≤ 4 * c) (v u : alloc.vec.Vec Lanes) (hv : v.val.length = 13 * y.length) (hu : u.val.length = 13 * y.length) :
    seeds.Seeds.bit_points_loop0_loop0 ⟨0#usize, y.len⟩ s y k bs y.len r v u i ⦃ r' v' u' => r' = r ∧
      Adds v.val v'.val (gain (· % 2 ^ 32) s y.val st (k.val * y.length) y.length bs.val[i.val]) ∧
      Adds u.val u'.val (gain (· / 2 ^ 32) s y.val st (k.val * y.length) y.length bs.val[i.val]) ⦄ := by
  unfold seeds.Seeds.bit_points_loop0_loop0
  have mx := hw.max
  refine index_loop _ (fun a (z : alloc.vec.Vec Lanes × alloc.vec.Vec Lanes) =>
    Adds v.val z.1.val (gain (· % 2 ^ 32) s y.val st (k.val * y.length) a bs.val[i.val]) ∧
    Adds u.val z.2.val (gain (· / 2 ^ 32) s y.val st (k.val * y.length) a bs.val[i.val])) _ _ _ _ (by simp)
    ⟨Adds.refl _ (by simp [gain]), Adds.refl _ (by simp [gain])⟩ ?_ ?_
  · rintro a it it' ⟨x, z⟩ ha hn' ⟨h1, h2⟩
    have ha : a.val < y.val.length := by simpa using ha
    have l1 : x.val.length = v.val.length := h1.1
    have l2 : z.val.length = u.val.length := h2.1
    simp only [seeds.Seeds.bit_points_loop0_loop0.body, hn', lift, bind_tc_ok] at *
    step as ⟨b, hb⟩
    step as ⟨p, hp⟩
    step with lacking_spec s b (hb ▸ fb) p (hy p (hp ▸ List.getElem_mem ha)) as ⟨w, hw'⟩
    have ka : k.val * y.val.length ≤ 2 ^ 16 * 17 := Nat.mul_le_mul hk.le hl
    have ey : y.len.val = y.val.length := by simp
    step as ⟨q, hq⟩
    step as ⟨q1, hq1⟩
    step as ⟨q2, hq2⟩
    have e13 : (UScalar.cast .U32 params.SCORE_BITS).val = 13 := by rw [UScalar.cast_val_eq, score_bits]; rfl
    have hn2 : k.val * y.val.length + y.val.length ≤ 4 * c := by rw [← Nat.succ_mul, Nat.mul_comm]; exact hn
    have v2 : q2.val = 16 * (k.val * y.val.length + a.val) := by rw [hq2, hq1, hq, ey]
    step with take_spec hw (alloc.vec.Vec.deref r.words) (by simpa using hr) q2 (UScalar.cast .U32 params.SCORE_BITS) (by omega) (by omega)
      (by omega) (by simpa using hc) as ⟨bits, hbits⟩
    step with thirteen_spec x z a w bits (by show _ ≤ x.val.length; scalar_tac) (by show _ ≤ z.val.length; scalar_tac) as ⟨x', z', g1, g2⟩
    have key (half : ℤ → ℤ) (c0 l : ℕ) (hl : l < 4) : gain half s y.val st (k.val * y.length) (a.val + 1) bs.val[i.val] c0 l =
        gain half s y.val st (k.val * y.length) a.val bs.val[i.val] c0 l +
          if c0 / 13 = a.val then bitOf bits (c0 % 13) l * half (w.val[l]!).val else 0 := by
      unfold gain
      by_cases d : c0 / 13 = a.val
      · rw [if_pos (by omega), if_neg (by omega), if_pos d, zero_add, bitOf, hbits l hl, e13, num_testBit,
          decide_eq_true (Nat.mod_lt _ (by norm_num)), Bool.true_and, v2, bitAt, d, hw' l hl, lack, toward, bang _ _ ha, ← hp, ← hb,
          Fine.wt (s := s) (b := b) (hb ▸ fb) l hl]
        split <;> simp
      · rw [if_neg d, add_zero]; exact if_congr (by omega) rfl rfl
    exact ⟨_, rfl, h1.trans g1 (key _), h2.trans g2 (key _)⟩
  · rintro it it' ⟨x, z⟩ hn' h
    simp only [seeds.Seeds.bit_points_loop0_loop0.body, hn', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h⟩

theorem lane_bound {s} {bs : List seeds.Batch} (h : ∀ b ∈ bs, Fine s b) (g : seeds.Batch → ℤ) (C : ℤ) (hC : 0 ≤ C) (l : ℕ) (hl : l < 4)
    (hg : ∀ b ∈ bs, |g b| ≤ C * -live b l) : |(bs.map g).sum| ≤ C * across bs fun _ => |(1 : ℤ)| := by
  induction bs with
  | nil => simp [across]
  | cons b bs ih =>
    have a := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) fun c hc => hg c (List.mem_cons_of_mem _ hc)
    have p := (h b List.mem_cons_self).pos
    have : -live b l ≤ ∑ l ∈ range 4, -live b l * |(1 : ℤ)| := by
      simp only [abs_one, mul_one]
      exact single_le_sum (f := fun l => -live b l) (fun i hi => p i (mem_range.1 hi)) (mem_range.2 hl)
    simp only [across, List.map_cons, List.sum_cons] at a ⊢
    rw [mul_add]
    exact (abs_add_le _ _).trans (add_le_add ((hg b List.mem_cons_self).trans (mul_le_mul_of_nonneg_left this hC)) a)

theorem gain_bound {s y st n A b c l} (fb : Fine s b) (hl : l < 4) (half : ℤ → ℤ) (h0 : half 0 = 0) (hh : ∀ w, |w| ≤ 2 ^ 63 → |half w| ≤ 2 ^ 32) :
    |gain half s y st n A b c l| ≤ 2 ^ 32 * -live b l := by
  have p := fb.pos l hl
  unfold gain
  split
  · rcases (fb l hl).2 with e | e
    · have : |lack s y b (c / 13) l| ≤ 2 ^ 63 := by
        rw [lack, e.1, neg_neg, one_mul, toward]
        split
        · simp
        · exact i64_abs _
      have := hh _ this
      rw [e.1, abs_mul, bitAt]
      cases st (idx b l) _ <;> simp
      omega
    · simp [lack, e.1, h0]
  · rw [abs_zero]; positivity

theorem four_cells (v u : alloc.vec.Vec Lanes) (a i : Usize) (hi : i.val < 13) (hv : 13 * a.val + 13 ≤ v.val.length)
    (hu : 13 * a.val + 13 ≤ u.val.length) (lo hi' : ℕ → ℤ) (h1 : ∀ l < 4, word4 v.val[13 * a.val + i.val]! l % 2 ^ 64 = lo l % 2 ^ 64 ∧
      0 ≤ lo l ∧ lo l ≤ 2 ^ 48) (h2 : ∀ l < 4, word4 u.val[13 * a.val + i.val]! l % 2 ^ 64 = hi' l % 2 ^ 64 ∧ |hi' l| ≤ 2 ^ 48) :
    seeds.Seeds.bit_points_loop1_loop0_loop0 ⟨0#usize, stream.LANES⟩ v u a i 0#i128 ⦃ r => r.val = ∑ l ∈ range 4, (lo l + 2 ^ 32 * hi' l) ⦄ := by
  unfold seeds.Seeds.bit_points_loop1_loop0_loop0
  have e := lanes_val
  have e13 := score_bits
  have := v.property
  refine index_loop _ (fun k (x : I128) => x.val = ∑ l ∈ range k, (lo l + 2 ^ 32 * hi' l) ∧ |x.val| ≤ k * 2 ^ 81) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' x hl hn ⟨g1, g2⟩
    have hl : l.val < 4 := by omega
    simp only [seeds.Seeds.bit_points_loop1_loop0_loop0.body, hn, lift, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨c, hc⟩
    step as ⟨a1, ha1⟩
    step as ⟨w, hw⟩
    step as ⟨p', hp'⟩
    step as ⟨c', hc'⟩
    step as ⟨a2, ha2⟩
    step as ⟨z, hz⟩
    have vc : c.val = 13 * a.val + i.val := by rw [hc, hp, e13]
    have vc' : c'.val = 13 * a.val + i.val := by rw [hc', hp', e13]
    obtain ⟨b1, b2, b3⟩ := h1 l.val hl
    obtain ⟨b4, b5⟩ := h2 l.val hl
    rw [← vc, bang _ _ (by omega), ← ha1, word4, bang _ _ (by simpa using hl), ← hw] at b1
    rw [← vc', bang _ _ (by omega), ← ha2, word4, bang _ _ (by simpa using hl), ← hz] at b4
    have vw : (UScalar.hcast .I128 w).val = lo l.val := by
      have : w.val < 2 ^ 64 := w.hBounds
      rw [UScalar.hcast_val_eq, show (w.val : ℤ) = lo l.val by omega]
      exact Glaze.Rotation.bmod_small (by rw [abs_lt]; omega)
    have vz : (IScalar.cast .I128 (UScalar.hcast .I64 z)).val = hi' l.val := by
      rw [widen, signed_word]; exact sw_of b4 (by omega)
    rw [abs_le] at b5 g2
    step with I128.ShiftLeft_IScalar_spec as ⟨t, ht, _⟩
    have vt : t.val = 2 ^ 32 * hi' l.val := by
      rw [ht, vz, Int.shiftLeft_eq, mul_comm]
      simp only [I128.size, I128.numBits]
      exact Glaze.Rotation.bmod_small (by rw [abs_lt]; norm_num; omega)
    have hl' : (l.val : ℤ) < 4 := by exact_mod_cast hl
    have s1 := wadd x (UScalar.hcast .I128 w) (by rw [vw, abs_lt]; omega)
    have s2 := wadd (core.num.I128.wrapping_add x (UScalar.hcast .I128 w)) t (by rw [s1, vw, vt, abs_lt]; omega)
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [s2, s1, vw, vt, sum_range_succ, ← g1, add_assoc]
    · rw [s2, s1, vw, vt, abs_le]; push_cast; omega
  · rintro it it' x hn h
    simp only [seeds.Seeds.bit_points_loop1_loop0_loop0.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e ▸ h.1⟩

end Sd
end Refine.Pingo
