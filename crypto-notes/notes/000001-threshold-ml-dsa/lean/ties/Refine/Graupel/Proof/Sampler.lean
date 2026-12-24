import Refine.Graupel.Proof.Gauss
import Refine.Graupel.Proof.Lists
import Refine.GraupelFhe.Proof.Ring
/-! # Noisy rounding -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset Result ControlFlow
namespace Sampler
attribute [local irreducible] tableScan Noise.value centre
theorem shift_bounds (r n h m : ℤ) (r0 : 0 ≤ r) (r1 : r ≤ h * 2) (n0 : -2 ^ 60 ≤ n) (n1 : n ≤ 2 ^ 60) (h0 : 0 < h)
    (h1 : h * 2 ≤ 2 ^ 55) (hm : 2 ^ 61 ≤ m * (h * 2)) : -m ≤ (r + n + h) / (h * 2) ∧ (r + n + h) / (h * 2) < m := by
  rw [Int.le_ediv_iff_mul_le (by omega), Int.ediv_lt_iff_lt_mul (by omega), neg_mul]
  omega
theorem round_one_spec (x : Slice U8) (noise : sampler.Noise) (f : U128) (m : U64) (d : Noise) (u : NoiseBytes)
    (hx : Reads x.val u) (hd : IsNoise noise d) (hm : Rounds d m.val) : sampler.round_one x noise f m ⦃ r =>
      r.val = ((roundGrid d.bits (centre d.bits m.val f.val) (d.value u) : ℤ) : ZMod m.val).val ⦄ := by
  unfold sampler.round_one
  obtain ⟨hfit, hm1, hm2, hb1, hb2⟩ := rounds_fit hm
  have hm0 := hfit.1
  have hl : noise.last.val = lastOf d := by rw [hd.2]; cases d <;> rfl
  have hb := hd.1
  step with centre_spec as ⟨whole, rest, w0, w1, r0, r1, hc⟩
  step as ⟨i, hi⟩
  have ei : i.val = lastOf d := by rw [hi, cast128, hl]
  have hw : sampler.weighted x sampler.DRAWS i ⦃ r => r.val = d.value u ⦄ :=
    value_eq d u ▸ weighted_spec x i u _ hx (ei ▸ weights_eq d)
  step with hw as ⟨s, hs⟩
  have hv := abs_le.1 (value_le d u)
  step as ⟨n, hn⟩
  have en : n.val = d.value u := by
    rw [hn, cast64 _ (hs ▸ le_trans (by norm_num) hv.1) (hs ▸ lt_of_le_of_lt hv.2 (by norm_num)), hs]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  obtain ⟨k, hk⟩ : ∃ k, d.bits = k + 1 := ⟨d.bits - 1, (Nat.sub_add_cancel (le_trans (by norm_num) hb1)).symm⟩
  have hm3 : (2 : ℤ) ^ 61 ≤ m.val * 2 ^ (k + 1) := by rw [← hk]; exact_mod_cast hm2
  have hk1 : (2 : ℤ) ^ (k + 1) ≤ 2 ^ 55 := pow_le_pow_right₀ (by norm_num) (hk ▸ hb2)
  rw [hk, roundGrid_eq, ← hk, ← hb, ← hc, hb, hk, ← en]
  rw [hb, hk] at r1 h3
  rw [← en] at hv
  rw [hk] at hb hb2
  clear hm2 hc hw hs en ei hl hi hn hb1 hk hm hd hx
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have e4 : i4.val = 2 ^ k := by
    have : (2 : ℤ) ^ k ≤ 2 ^ 55 := pow_le_pow_right₀ (by norm_num) (by omega)
    have p0 : (0 : ℤ) < 2 ^ k := by positivity
    rw [h4, h3, Nat.add_sub_cancel, Int.shiftLeft_eq, one_mul, show I64.size = 2 ^ 64 by simp [I64.size, I64.numBits]]
    generalize (2 : ℤ) ^ k = h at *
    exact bmod64 _ (by omega) (by omega)
  rw [hb, Scalar.shr_eq] at h6
  have p0 : (0 : ℤ) < 2 ^ k := by positivity
  rw [pow_succ (2 : ℤ) k] at *
  clear h4 h3 hb hb2
  generalize (2 : ℤ) ^ k = h at *
  have e2 : i2.val = rest.val + n.val := by rw [h2, core.num.I64.wrapping_add_val_eq, bmod64] <;> omega
  have e5 : i5.val = rest.val + n.val + h := by rw [h5, core.num.I64.wrapping_add_val_eq, e2, e4, bmod64] <;> omega
  obtain ⟨t0, t1⟩ := shift_bounds _ _ _ _ r0 r1 hv.1 hv.2 p0 hk1 hm3
  rw [show whole.val * (h * 2) + rest.val + n.val + h = rest.val + n.val + h + (h * 2) * whole.val by ring,
    Int.add_mul_ediv_left _ _ (by omega), ← e5, ← h6]
  rw [← e5, ← h6] at t0 t1
  clear h6 hm3 e5 e4 e2 h5 h2 hk1 r1 p0
  step as ⟨y, hy⟩
  have ey : y.val = whole.val + i6.val := by rw [hy, core.num.I64.wrapping_add_val_eq, bmod64] <;> omega
  step as ⟨i7, h7⟩
  have e7 : (i7.val : ℤ) = y.val % 2 ^ 64 := by
    rw [h7, IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
  have h8 := raised_spec i7 m y.val e7 (by omega) (by omega) hfit
  step with h8 as ⟨i8, e8⟩
  step as ⟨i9, h9⟩
  have e9 : (i9.val : ℤ) = ((if y.val < 0 then y.val + m.val else y.val) - m.val) % 2 ^ 64 := by
    rw [h9, core.num.U64.wrapping_sub_val_eq, show UScalar.size .U64 = 2 ^ 64 by simp [U64.size, U64.numBits]]
    generalize (if y.val < 0 then y.val + m.val else y.val) = z at *
    omega
  refine spec_mono (raised_spec i9 m _ e9 (by split <;> omega) (by split <;> omega) hfit) fun r hr => ?_
  have : NeZero m.val := ⟨hm0.ne'⟩
  refine Int.natCast_inj.1 ?_
  rw [ZMod.val_intCast, hr, add_comm i6.val, ← ey]
  have key : ∀ j : ℤ, 0 ≤ y.val + m.val * j → y.val + m.val * j < m.val → y.val % m.val = y.val + m.val * j := fun j a b => by
    rw [← Int.add_mul_emod_self_left y.val m.val j, Int.emod_eq_of_lt a b]
  split <;> split
  · rw [key 1 (by omega) (by omega)]; omega
  · omega
  · rw [key 0 (by omega) (by omega)]; omega
  · rw [key (-1) (by omega) (by omega)]; omega
theorem flatMap_piece {α β : Type} (f : α → List β) (n : ℕ) (h : ∀ a, (f a).length = n) :
    ∀ (l : List α) (k : ℕ) (a : α), l[k]? = some a → ((l.flatMap f).drop (n * k)).take n = f a
  | [], _, _, e => by simp at e
  | b :: l, 0, a, e => by
    obtain rfl : b = a := by simpa using e
    simp [h]
  | b :: l, k + 1, a, e => by
    rw [List.flatMap_cons, mul_add, mul_one, add_comm, ← List.drop_drop, List.drop_left' (h b)]
    exact flatMap_piece f n h l k a (by simpa using e)
theorem reads_piece {n : ℕ} (x : List U8) (u : Fin n → NoiseBytes) (k : ℕ) (hu : bytes x = (noiseBytes u).take (320 * k))
    (i : Fin n) (hi : i.val < k) : Reads ((x.drop (320 * i)).take 320) (u i) := by
  have hl (v : NoiseBytes) : (row (List.ofFn v)).length = 320 := by rw [row_length, List.length_ofFn]
  have e : bytes ((x.drop (320 * i)).take 320) = row (List.ofFn (u i)) := by
    rw [bytes_take, bytes_drop, hu, List.drop_take, List.take_take, min_eq_left (by omega), noiseBytes]
    exact flatMap_piece _ _ hl _ _ _ (by simp)
  refine ⟨by rw [← bytes_length, e, hl], fun j => ?_⟩
  rw [Rust.fixed, bytes_take, bytes_drop, e, row_piece _ _ (u i j) (by rw [List.getElem?_ofFn, dif_pos j.2]), fix_ofFn]
theorem centre_bounds (d : Noise) (m x : ℕ) : centre d.bits m x * 2 ^ 128 ≤ 2 ^ d.bits * m * x + 2 ^ 128 ∧
    2 ^ d.bits * m * x ≤ centre d.bits m x * 2 ^ 128 + 2 ^ 128 := by
  have e : (m : ℤ) * x = 2 ^ 64 * (m * (x / 2 ^ 64) : ℕ) + (m * (x % 2 ^ 64) : ℕ) := by
    conv_lhs => rw [← Nat.div_add_mod x (2 ^ 64)]
    push_cast; ring
  rw [mul_assoc, e, centre]
  generalize m * (x / 2 ^ 64) = a
  generalize m * (x % 2 ^ 64) = b
  cases d <;> simp only [Noise.bits] <;> omega
theorem bytes_spec : sampler.BYTES ⦃ n => n.val = 320 ⦄ := by
  unfold sampler.BYTES
  have : sampler.DRAWS.val = 20 := by simp [sampler.DRAWS]
  step*
end Sampler
open Sampler
attribute [local irreducible] tableScan Noise.value centre roundGrid

/-- The first k values of a vector, from the bytes for them and their fractions. -/
@[step] theorem round_noisily_spec {n : ℕ} (coins : Slice U8) (noise : sampler.Noise) (x : Slice U128) (m : U64) (d : Noise)
    (u : Fin n → NoiseBytes) (k : ℕ) (hk : k ≤ n) (hn : n ≤ 2 ^ 14) (hd : IsNoise noise d) (hm : Rounds d m.val)
    (hx : x.length = k) (hu : bytes coins.val = (noiseBytes u).take (320 * k)) :
    sampler.round_noisily coins noise x m ⦃ r => nats r.val.val = (vals fun i : Fin n =>
      ((roundGrid d.bits (centre d.bits m.val x.val[i.val]!.val) (d.value (u i)) : ℤ) : ZMod m.val)).take k ⦄ := by
  unfold sampler.round_noisily sampler.round_noisily_loop
  generalize hf : (fun i : Fin n =>
      ((roundGrid d.bits (centre d.bits m.val x.val[i.val]!.val) (d.value (u i)) : ℤ) : ZMod m.val)) = f
  have hc : coins.val.length = 320 * k := by
    have : (noiseBytes u).length = 320 * n := by
      simp [noiseBytes, List.length_flatMap, row_length, List.map_ofFn, Function.comp_def, mul_comm]
    rw [← bytes_length, hu, List.length_take, this]; omega
  step as ⟨v, hv⟩
  step as ⟨o, ho⟩
  refine index_loop _ (fun j (s : zeroize.Zeroizing (alloc.vec.Vec U64)) => s.val.length = k ∧
    ∀ i : Fin n, i.val < j → s.val.val[i.val]!.val = (f i).val) _ _ _ _ (by simp) (by simp [ho, hv, hx]) ?_ ?_
  · rintro j it it' s hj en ⟨h1, h2⟩
    unfold sampler.round_noisily_loop.body
    simp only [en, bind_tc_ok]
    have hj' : j.val < k := by scalar_tac
    have := usize_big
    step with bytes_spec as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step with bytes_spec as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    rw [e1] at e2
    rw [e4, e3] at e5
    step as ⟨c, c1, c2⟩
    step as ⟨g, hg⟩
    have hr : Reads c.val (u ⟨j.val, by omega⟩) := by
      rw [c1, List.slice, e5, e2, show 320 * (j.val + 1) - 320 * j.val = 320 by omega]
      exact reads_piece _ u k hu ⟨j.val, _⟩ hj'
    step with round_one_spec as ⟨y, hy⟩
    unfold zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
    simp only [bind_tc_ok]
    step as ⟨z, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun i hi => ?_⟩
    rcases eq_or_ne i.val j.val with e | e
    · obtain rfl : i = ⟨j.val, hj'.trans_le hk⟩ := Fin.ext e
      rw [← hf, hback]
      simp only
      rw [getElem!_pos x.val _ (by scalar_tac), ← hg, ← hy]
      simp_lists
    · rw [← h2 i (by omega), hback]
      simp_lists
  · rintro it it' s en ⟨h1, h2⟩
    unfold sampler.round_noisily_loop.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    refine List.ext_getElem (by simp only [vals, nats_length, List.length_take, List.length_ofFn]; scalar_tac) fun i a b => ?_
    have hi : i < k := by simpa [h1] using a
    simp only [nats, vals, List.getElem_map, List.getElem_take, List.getElem_ofFn]
    rw [← h2 ⟨i, by omega⟩ (by scalar_tac), getElem!_pos]
/-- The sampler's centre keeps the distance that the model asks of Evaluator.scaled. -/
theorem centre_near (d : Noise) (m : ℕ) (x : ZQ) (h : Rounds d m) :
    ∃ j : ℤ, |(centre d.bits m (fraction x) : ℝ) - 2 ^ d.bits * (m * (x.val / Q + j))| ≤ 2 := by
  obtain ⟨j, h0, h7⟩ := fraction_near x
  obtain ⟨_, hm, _, _, hb⟩ := rounds_fit h
  have hc := centre_bounds d m (fraction x)
  refine ⟨j, ?_⟩
  generalize (x.val / Q + j : ℝ) = t at *
  have e : (2 : ℝ) ^ d.bits * m ≤ 2 ^ 55 * 2 ^ 61 :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hb) (by exact_mod_cast hm.le) (by positivity) (by positivity)
  have e0 : (0 : ℝ) ≤ 2 ^ d.bits * m := by positivity
  have c1 : (centre d.bits m (fraction x) : ℝ) * 2 ^ 128 ≤ 2 ^ d.bits * m * fraction x + 2 ^ 128 := by exact_mod_cast hc.1
  have c2 : (2 : ℝ) ^ d.bits * m * fraction x ≤ centre d.bits m (fraction x) * 2 ^ 128 + 2 ^ 128 := by exact_mod_cast hc.2
  rw [← mul_assoc]
  generalize (2 : ℝ) ^ d.bits * m = a at *
  have a0 := mul_nonneg e0 h0
  have a1 := mul_le_mul e h7 h0 (by positivity)
  rw [abs_le]
  constructor <;> nlinarith
end Refine.Graupel
