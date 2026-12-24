import Refine.GlazeSamples.Statement.Leaves
import Refine.GlazeSamples.Proof.Vector.Block
import Refine.GlazeLasting.Proof.Trees.Base
import Refine.Glaze.Proof.Rotation.Loops
/-! # Label, residue and the small loops of the sums over leaves -/
noncomputable section
namespace Refine.GlazeSamples.Leaves.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Glaze (Flow)
open Mldsa (read)
open GlazeLasting (IsPrefix Spells prefixOf Sponges.Laws)
open MoulinUnaided.Ring (big big_three big_add wrap_eq pow2_spec mul_i64_spec lt64)
open moulin_mpc.ring.int192 (I192)
open _root_.Refine.GlazeSamples.Vector.Drawn (set_at)
open Glaze.Rotation (bmod_small)

theorem four_sum (g : ℕ → ℤ) (n : ℕ) : ∑ y ∈ range (4 * (n + 1)), g y = ∑ y ∈ range (4 * n), g y + ∑ l ∈ range 4, g (4 * n + l) := by
  rw [Nat.mul_succ, sum_range_add]
theorem add32 (a b : I32) (h : |a.val + b.val| < 2 ^ 31) : (core.num.I32.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.I32.wrapping_add_val_eq]; simpa [I32.size, I32.numBits, IScalar.size] using bmod_small (k := 31) h
theorem sub32 (a b : I32) (h : |a.val - b.val| < 2 ^ 31) : (core.num.I32.wrapping_sub a b).val = a.val - b.val := by
  rw [core.num.I32.wrapping_sub_val_eq]; simpa [I32.size, I32.numBits, IScalar.size] using bmod_small (k := 31) h
theorem mul32 (a b : I32) (h : |a.val * b.val| < 2 ^ 31) : (core.num.I32.wrapping_mul a b).val = a.val * b.val := by
  rw [core.num.I32.wrapping_mul_val_eq]; simpa [I32.size, I32.numBits, IScalar.size] using bmod_small (k := 31) h
theorem two_words (a b : U64) : big (Array.make 3#usize [a, b, 0#u64]) = a.val + 2 ^ 64 * b.val := by rw [big_three]; simp
theorem extra : setup.leaves.EXTRA ⦃ r => r.val = 10 ⦄ := by
  unfold setup.leaves.EXTRA params.LEAF params.times
  simp only [bind_assoc, bind_tc_ok]
  refine spec_bind (pow2_spec _ (by simp)) fun a ha => spec_bind (MoulinUnaided.Ring.mul_u64_spec _ _) fun b hb => ?_
  have := MoulinUnaided.Ring.big_word b
  rw [hb, ha, wrap_eq (by norm_num)] at this
  step as ⟨x, hx⟩
  rw [getElem!_pos b.val _ (by simp)] at this
  simp at this hx; rw [hx]; omega

theorem label_spec [S : Sponges.Laws] (sid : Array U8 64#usize) (p v : Usize) (u : U8) :
    setup.leaves.label sid p v u ⦃ x => IsPrefix x (label (bytes sid.val) p.val v.val u.val) ⦄ := by
  have sp : Spells (Rust.toStr "glaze-samples/tree-leaf") "glaze-samples/tree-leaf" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  have one (p : Usize) : [byte (UScalar.cast .U8 p)] = le 1 p.val := by
    rw [← le_one, UScalar.cast_val_eq]; simp [le, UScalarTy.numBits, Fin.ofNat]
  unfold setup.leaves.label label
  simp only [lift, bind_tc_ok]
  refine spec_mono (S.new _ sp ⟨by simp, by simp⟩) fun x hx => ?_
  rw [← one, ← one, le_one]
  simpa [parts, bytes] using hx
theorem joined_spec [W : Wide.Laws] (s : Slice I192) (h : 3 ≤ s.val.length) (b : ∀ i < 3, |big s.val[i]!| < 2 ^ 180) :
    setup.leaves.joined s ⦃ r => big r = (big s.val[0]! + 2 ^ 128 * big s.val[1]! + 2 ^ 256 * big s.val[2]!) % Q2 ⦄ := by
  have q2 : (Q2 : ℤ) < 2 ^ 176 ∧ (0 : ℤ) < Q2 := by norm_num [Q2, GlazeLasting.Q, Moulin.P]
  have b0 := b 0 (by omega); have b1 := b 1 (by omega); have b2 := b 2 (by omega)
  rw [getElem!_pos s.val _ (by omega)] at b0 b1 b2
  rw [getElem!_pos s.val 0 (by omega), getElem!_pos s.val 1 (by omega), getElem!_pos s.val 2 (by omega)]
  have small (x y : ℤ) (hy : |y| < 2 ^ 180) : |x % Q2 + y| < 2 ^ 190 := by
    have := Int.emod_nonneg x q2.2.ne'; have := Int.emod_lt_of_pos x q2.2
    generalize (Q2 : ℤ) = M at *
    rw [abs_lt] at *; norm_num at *; omega
  unfold setup.leaves.joined
  step as ⟨c, hc⟩
  refine spec_bind (W.reduce c (by rw [hc]; exact b2.trans (by norm_num))) fun c1 h1 => spec_bind (pow2_spec _ (by simp)) fun t ht => spec_bind (W.times _ _) fun c2 h2 => ?_
  step as ⟨m, hm⟩
  refine spec_bind (big_add _ _) fun c3 h3 => ?_
  rw [h2, wrap_eq ((small _ _ (hm ▸ b1)).trans (by norm_num))] at h3
  refine spec_bind (W.reduce c3 (h3 ▸ small _ _ (hm ▸ b1))) fun c4 h4 => spec_bind (pow2_spec _ (by simp)) fun t' ht' => spec_bind (W.times _ _) fun c5 h5 => ?_
  step as ⟨a, ha⟩
  refine spec_bind (big_add _ _) fun c6 h6 => ?_
  rw [h5, wrap_eq ((small _ _ (ha ▸ b0)).trans (by norm_num))] at h6
  refine spec_mono (W.reduce c6 (h6 ▸ small _ _ (ha ▸ b0))) fun r hr => ?_
  rw [hr, h6, h4, h3, h1, ht, ht', hc, hm, ha]
  generalize (Q2 : ℤ) = M
  have e : ((128#u32).val) = 128 := by simp
  have mod (x : ℤ) : x % M ≡ x [ZMOD M] := Int.mod_modEq x M
  rw [e]
  refine ((mod _).add_right _).trans ((((mod _).trans (((mod _).trans ((mod _).mul_right _)).add_right _)).mul_right _).add_right _ |>.trans ?_)
  exact congrArg (· % M) (by push_cast; ring)
theorem sixteen (x : Common.Bytes) (i : ℕ) (h : i + 16 ≤ x.length) :
    number ((x.drop i).take 8) + 2 ^ 64 * number ((x.drop (i + 8)).take 8) = number ((x.drop i).take 16) := by
  rw [show 16 = 8 + 8 by rfl, List.take_add, GlazeLasting.Trees.number_append, List.drop_drop, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; norm_num
theorem fortyeight (x : Common.Bytes) (h : 48 ≤ x.length) :
    number ((x.drop 0).take 16) + 2 ^ 128 * number ((x.drop 16).take 16) + 2 ^ 256 * number ((x.drop 32).take 16) = number (x.take 48) := by
  rw [show 48 = 16 + (16 + 16) by rfl, List.take_add, List.take_add, GlazeLasting.Trees.number_append, GlazeLasting.Trees.number_append, List.drop_drop,
    List.length_take, List.length_take, List.length_drop, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), List.drop_zero]; ring
theorem part_spec [S : Sponges.Laws] (b : Slice U8) (i : Usize) (hi : i.val < 3) (h : 48 ≤ b.length) :
    setup.leaves.part b i ⦃ r => big r = number (((bytes b.val).drop (16 * i.val)).take 16) ⦄ := by
  have := usize_big
  have : 48 ≤ b.val.length := h
  unfold setup.leaves.part
  step as ⟨i1, h1⟩
  refine spec_bind (S.word b i1 (by omega)) fun x hx => ?_
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  refine spec_bind (S.word b i4 (by omega)) fun y hy => (spec_ok _).2 ?_
  rw [two_words, hx, hy, ← sixteen _ _ (by simp; omega), show 8 * i1.val = 16 * i.val by omega, show 8 * i4.val = 16 * i.val + 8 by omega]; push_cast; rfl
theorem part_lt (x : Common.Bytes) : |(number (x.take 16) : ℤ)| < 2 ^ 180 := by
  have := (number_lt (x.take 16)).trans_le (Nat.pow_le_pow_right (by norm_num) (List.length_take_le ..))
  rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast this.trans (by norm_num)
theorem residue_spec [Sponges.Laws] [Wide.Laws] (b : Slice U8) (h : 48 ≤ b.length) :
    setup.leaves.residue b ⦃ r => big r = (number ((bytes b.val).take 48) : ℤ) % Q2 ⦄ := by
  unfold setup.leaves.residue
  refine spec_bind (part_spec b _ (by simp) h) fun x hx => spec_bind (part_spec b _ (by simp) h) fun y hy => spec_bind (part_spec b _ (by simp) h) fun z hz => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (joined_spec _ (by simp) fun i hi => ?_) fun r hr => ?_
  · interval_cases i <;> simp only [Array.val_to_slice, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ, hx, hy, hz] <;> exact part_lt _
  · simp only [Array.val_to_slice, Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_succ, hx, hy, hz] at hr
    rw [hr, ← fortyeight _ (by simpa using h)]; simp

theorem seeds_spec [S : Sponges.Laws] (nodes : Slice U8) (sd : zeroize.Zeroizing (Array (Array U64 4#usize) 4#usize)) (y : Usize) (h : 32 * (y.val + 1) ≤ nodes.length) :
    setup.leaves.sums_loop1_loop0_loop0 ⟨0#usize, 4#usize⟩ nodes sd y ⦃ r => ∀ i < 4, ∀ l < 4, r.val.val[i]!.val[l]!.val =
      if l = y.val % 4 then number (((bytes nodes.val).drop (8 * (4 * y.val + i))).take 8) else sd.val.val[i]!.val[l]!.val ⦄ := by
  have := nodes.property
  unfold setup.leaves.sums_loop1_loop0_loop0
  refine index_loop _ (fun k (r : zeroize.Zeroizing (Array (Array U64 4#usize) 4#usize)) => ∀ i < 4, ∀ l < 4, r.val.val[i]!.val[l]!.val =
      if i < k ∧ l = y.val % 4 then number (((bytes nodes.val).drop (8 * (4 * y.val + i))).take 8) else sd.val.val[i]!.val[l]!.val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e I
    have hk : k.val < 4 := by simpa using hk
    simp only [setup.leaves.sums_loop1_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine spec_bind (S.word nodes i2 (by omega)) fun x hx => ?_
    step as ⟨i4, h4⟩
    step as ⟨a, back, ha, hb⟩
    step as ⟨a2, h5⟩
    refine ⟨_, rfl, fun i hi l hl => ?_⟩
    have := I i hi l hl
    rw [hb, Array.set_val_eq, set_at _ _ _ (by simp; omega)]
    split
    · next c =>
      subst c
      rw [getElem!_pos r.val.val _ (by simp; omega), ← ha] at this
      rw [h5, Array.set_val_eq, set_at _ _ _ (by simp; omega)]
      split
      · rw [if_pos (by omega), hx, h2, h1]
      · rw [this, if_neg (by omega), if_neg (by omega)]
    · rw [this]; exact if_congr (by omega) rfl rfl
  · intro it it' r e I
    simp only [setup.leaves.sums_loop1_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi l hl => (I i hi l hl).trans (if_congr (by simp; omega) rfl rfl)⟩
theorem weights_spec {K : Usize} (wt : Slice (Array I32 K)) (w : zeroize.Zeroizing (Array (Array I32 4#usize) K)) (y : Usize) (h : y.val < wt.length) :
    setup.leaves.sums_loop1_loop0_loop1 ⟨0#usize, K⟩ wt w y ⦃ r => ∀ k < K.val, ∀ l < 4, r.val.val[k]!.val[l]! =
      if l = y.val % 4 then wt.val[y.val]!.val[k]! else w.val.val[k]!.val[l]! ⦄ := by
  unfold setup.leaves.sums_loop1_loop0_loop1
  refine index_loop _ (fun j (r : zeroize.Zeroizing (Array (Array I32 4#usize) K)) => ∀ k < K.val, ∀ l < 4, r.val.val[k]!.val[l]! =
      if k < j ∧ l = y.val % 4 then wt.val[y.val]!.val[k]! else w.val.val[k]!.val[l]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e I
    simp only [setup.leaves.sums_loop1_loop0_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨u, hu⟩
    step as ⟨x, hx⟩
    step as ⟨i4, h4⟩
    step as ⟨a, back, ha, hb⟩
    step as ⟨a2, h5⟩
    refine ⟨_, rfl, fun i hi l hl => ?_⟩
    have := I i hi l hl
    rw [hb, Array.set_val_eq, set_at _ _ _ (by simp; omega)]
    split
    · next c =>
      subst c
      rw [getElem!_pos r.val.val _ (by simp; omega), ← ha] at this
      rw [h5, Array.set_val_eq, set_at _ _ _ (by simp; omega)]
      split
      · rw [if_pos (by omega), hx, getElem!_pos wt.val _ h, ← hu, getElem!_pos u.val _ (by simp; omega)]
      · rw [this, if_neg (by omega), if_neg (by omega)]
    · rw [this]; exact if_congr (by omega) rfl rfl
  · intro it it' r e I
    simp only [setup.leaves.sums_loop1_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun i hi l hl => (I i hi l hl).trans (if_congr (by omega) rfl rfl)⟩
theorem entries_spec (a b : Array U64 4#usize) (r : Array I32 4#usize) (h : ∀ l < 4, a.val[l]!.val < 512 ∧ b.val[l]!.val < 512) :
    setup.leaves.sums_loop1_loop2_loop0 ⟨0#usize, 4#usize⟩ a b r ⦃ s => ∀ l < 4, s.val[l]!.val = (a.val[l]!.val - 256 : ℤ) + 10 * (b.val[l]!.val - 256) ⦄ := by
  have nb : moulin_core.gauss.scan.BIAS.val = 256 := by simp [moulin_core.gauss.scan.BIAS]
  unfold setup.leaves.sums_loop1_loop2_loop0
  refine index_loop _ (fun k (s : Array I32 4#usize) => ∀ l < k, s.val[l]!.val = (a.val[l]!.val - 256 : ℤ) + 10 * (b.val[l]!.val - 256)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' s hk e I
    have hk : k.val < 4 := by simpa using hk
    obtain ⟨la, lb⟩ := h _ hk
    simp only [setup.leaves.sums_loop1_loop2_loop0.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [getElem!_pos a.val _ (by simp; omega), ← hx] at la
    rw [getElem!_pos b.val _ (by simp; omega), ← hy] at lb
    refine spec_bind extra fun t ht => spec_bind extra fun t' ht' => ?_
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨s', hs⟩
    have e8 : i8.val = 2816 := by rw [h8, h7, ht', nb]
    have e4 : (core.num.U64.wrapping_add x (core.num.U64.wrapping_mul y t)).val = x.val + y.val * 10 := by
      rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, ht]; simp [U64.size, U64.numBits]; omega
    have c (z : U64) (hz : z.val < 2 ^ 20) : (UScalar.hcast .I32 z).val = z.val := by
      rw [UScalar.hcast_val_eq]; exact bmod_small (k := 31) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)
    refine ⟨_, rfl, fun l hl => ?_⟩
    rw [hs, Array.set_val_eq, set_at _ _ _ (by simp; omega)]
    split
    · next q =>
      rw [q, sub32 _ _ (by rw [c _ (by omega), c _ (by omega), abs_lt]; omega), c _ (by omega), c _ (by omega), getElem!_pos a.val _ (by simp; omega), ← hx,
        getElem!_pos b.val _ (by simp; omega), ← hy]; omega
    · exact I l (by omega)
  · intro it it' s e I
    simp only [setup.leaves.sums_loop1_loop2_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => I l (by simpa using hl)⟩
theorem dot_spec {K : Usize} (w : zeroize.Zeroizing (Array (Array I32 4#usize) K)) (r : Array I32 4#usize) (k : Usize) (hk : k.val < K.val) (x : I32)
    (hb : ∀ l < 4, |w.val.val[k.val]!.val[l]!.val * r.val[l]!.val| ≤ 1705 * 2 ^ 10) (hx : |x.val| + 4 * (1705 * 2 ^ 10) < 2 ^ 31) :
    setup.leaves.sums_loop1_loop2_loop1_loop0 ⟨0#usize, 4#usize⟩ w r k x ⦃ s => s.val = x.val + ∑ l ∈ range 4, w.val.val[k.val]!.val[l]!.val * r.val[l]!.val ⦄ := by
  unfold setup.leaves.sums_loop1_loop2_loop1_loop0
  refine index_loop _ (fun j (s : I32) => s.val = x.val + ∑ l ∈ range j, w.val.val[k.val]!.val[l]!.val * r.val[l]!.val ∧ |s.val| ≤ |x.val| + j * (1705 * 2 ^ 10))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' s hj e ⟨I, B⟩
    have hj : j.val < 4 := by simpa using hj
    have b := hb _ hj
    simp only [setup.leaves.sums_loop1_loop2_loop1_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨u, hu⟩
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    have ev : w.val.val[k.val]!.val[j.val]!.val * r.val[j.val]!.val = u.val * v.val := by
      rw [getElem!_pos w.val.val _ (by simp; omega), ← ha, getElem!_pos a.val _ (by simp; omega), ← hv, getElem!_pos r.val _ (by simp; omega), ← hu, mul_comm]
    rw [ev] at b
    have m := mul32 u v (by omega)
    have t := abs_add_le s.val (u.val * v.val)
    have := add32 s (core.num.I32.wrapping_mul u v) (by rw [m]; omega)
    exact ⟨_, rfl, by rw [this, m, sum_range_succ, ev, I, add_assoc], by rw [this, m]; push_cast; omega⟩
  · intro it it' s e I
    simp only [setup.leaves.sums_loop1_loop2_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I.1⟩

end Refine.GlazeSamples.Leaves.Own
