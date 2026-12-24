import Refine.Pingo.Statement.Score
import Refine.Pingo.Proof.Rows
import Refine.Pingo.Proof.Score.Pins
/-! # The two lines of the score -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar Glaze.Fx
open Refine.Glaze (isqrt_wide_spec mul_shift_spec)
open _root_.Pingo.Relation (spin)

theorem shl_val (x : U128) (k : ℕ) : x.val <<< k % U128.size = x.val * 2 ^ k % 2 ^ 128 := by
  rw [Nat.shiftLeft_eq]; simp [U128.size, U128.numBits]
theorem wadd_sc (x y : U128) : (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq, size128]
theorem ints_get_sc {ty n} {l : List (IScalar ty)} {x : Fin n → ℤ} (h : IntsAre l x) (i : Fin n) : (l[i.val]!).val = x i := by
  have hl := h.length
  have := congrArg (·[i.val]!) h
  simpa [ints, getElem!_pos, hl] using this

theorem plain_sums (kc : Std.Array I64 256#usize) (g : Slice I128) (hg : 256 ≤ g.length) (h1 : ∀ i < 256, |(kc.val[i]!).val| ≤ 2 ^ 19)
    (h2 : ∀ i < 256, |(g.val[i]!).val| < 2 ^ 96) : score.plain_loop ⟨0#usize, 256#usize⟩ kc g 0#i128 0#i128 ⦃ dot n2 =>
      dot.val = ∑ i ∈ Finset.range 256, (kc.val[i]!).val * (g.val[i]!).val ∧ |dot.val| ≤ 2 ^ 123 ∧
      n2.val = ∑ i ∈ Finset.range 256, (kc.val[i]!).val ^ 2 ⦄ := by
  unfold score.plain_loop
  refine index_loop _ (fun k (s : I128 × I128) => s.1.val = ∑ i ∈ Finset.range k, (kc.val[i]!).val * (g.val[i]!).val ∧
    |s.1.val| ≤ k * 2 ^ 115 ∧ s.2.val = ∑ i ∈ Finset.range k, (kc.val[i]!).val ^ 2 ∧ 0 ≤ s.2.val ∧ s.2.val ≤ k * 2 ^ 38) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨dot, n2⟩ hi e ⟨a1, a2, a3, a4, a5⟩
    have hi : i.val < 256 := by simpa using hi
    dsimp only at a1 a2 a3 a4 a5
    simp only [score.plain_loop.body, e, lift, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    rw [← getElem!_pos kc.val _ (by simpa using hi)] at hx
    rw [← getElem!_pos g.val _ (by scalar_tac)] at hy
    have b1 := h1 _ hi; have b2 := h2 _ hi
    rw [← hx] at b1; rw [← hy] at b2
    have c := up128 x
    have p : |x.val * y.val| ≤ 2 ^ 115 := by
      rw [abs_mul]; exact (mul_le_mul b1 b2.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q : x.val * x.val ≤ 2 ^ 38 := by rw [← abs_mul_abs_self]; exact (mul_le_mul b1 b1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have q0 := mul_self_nonneg x.val
    step as ⟨x1, hx1⟩
    rw [← getElem!_pos kc.val _ (by simpa using hi), ← hx] at hx1
    subst hx1
    step as ⟨x2, hx2⟩
    rw [← getElem!_pos kc.val _ (by simpa using hi), ← hx] at hx2
    subst hx2
    step as ⟨z, hz⟩
    rw [c] at hz
    step as ⟨w, hw⟩
    have ki : (i.val : ℤ) ≤ 255 := by omega
    have m : (core.num.I128.wrapping_mul (IScalar.cast .I128 x2) y).val = x2.val * y.val := by
      rw [core.num.I128.wrapping_mul_val_eq, c]; exact bmod128 (by linarith)
    have s : |dot.val + x2.val * y.val| ≤ (i.val + 1 : ℤ) * 2 ^ 115 := (abs_add_le _ _).trans (by linarith)
    have d : (core.num.I128.wrapping_add dot (core.num.I128.wrapping_mul (IScalar.cast .I128 x2) y)).val = dot.val + x2.val * y.val := by
      rw [core.num.I128.wrapping_add_val_eq, m]; exact bmod128 (by nlinarith)
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [d, Finset.sum_range_succ, a1, hx, hy]
    · rw [d]; exact_mod_cast s
    · rw [hw, hz, Finset.sum_range_succ, a3, ← hx, sq]
    · omega
    · push_cast; omega
  · rintro it it' ⟨dot, n2⟩ e ⟨a1, a2, a3, -⟩
    simp only [score.plain_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2.trans (by norm_num), a3⟩

/-- The sum of 256 bits, shifted down. -/
theorem wide_math (root hi lo m : ℕ) (last dot P : ℤ) (hlo : lo < 2 ^ 128) (hr : root < 2 ^ 84)
    (e : (hi : ℤ) * 2 ^ 128 + lo = P + (if last < 0 then (root : ℤ) * 2 ^ 128 else 0)) (hm : m = if last < 0 then root else 0)
    (a b : ℕ) (ha : (a : ℤ) = dot % 2 ^ 128) (hb : (b : ℤ) = dot / 2 ^ 64 % 2 ^ 128) (c : ℕ)
    (hc : c = if 2 ^ 128 ≤ lo + a * 2 ^ 64 % 2 ^ 128 then 1 else 0) :
    (((((hi + (2 ^ 128 - m)) % 2 ^ 128 + b) % 2 ^ 128 + c) % 2 ^ 128 % 2 ^ 78 * 2 ^ 50 + (lo + a * 2 ^ 64 % 2 ^ 128) % 2 ^ 128 / 2 ^ 78 : ℕ) : ℤ) % 2 ^ 128 =
      (dot * 2 ^ 64 + P) / 2 ^ 78 % 2 ^ 128 := by
  have a' : a * 2 ^ 64 % 2 ^ 128 = a % 2 ^ 64 * 2 ^ 64 := shl_mod a 64 (by norm_num)
  rw [a'] at hc ⊢
  have a1 : ((a % 2 ^ 64 : ℕ) : ℤ) = dot % 2 ^ 64 := by omega
  have a2 : a % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  generalize a % 2 ^ 64 = A at *
  have hm' : m < 2 ^ 128 := by split at hm <;> omega
  have e' : (hi : ℤ) * 2 ^ 128 + lo = P + m * 2 ^ 128 := by rw [e, hm]; split <;> simp
  obtain ⟨j, hj⟩ : ∃ j : ℤ, ((((hi + (2 ^ 128 - m)) % 2 ^ 128 + b) % 2 ^ 128 + c) % 2 ^ 128 : ℕ) = hi - m + dot / 2 ^ 64 + c + j * 2 ^ 128 := by
    refine ⟨-((hi - m + dot / 2 ^ 64 + c) / 2 ^ 128), ?_⟩
    generalize dot / 2 ^ 64 = D at *
    clear e e' hc hm ha a1
    omega
  have hL : (((lo + A * 2 ^ 64) % 2 ^ 128 : ℕ) : ℤ) = lo + A * 2 ^ 64 - c * 2 ^ 128 := by
    clear hj e e' hm ha hb a1; split at hc <;> omega
  generalize (((hi + (2 ^ 128 - m)) % 2 ^ 128 + b) % 2 ^ 128 + c) % 2 ^ 128 = H at *
  generalize (lo + A * 2 ^ 64) % 2 ^ 128 = L at *
  have d := Int.emod_add_mul_ediv dot (2 ^ 64)
  have T : dot * 2 ^ 64 + P = L + (H * 2 ^ 50 - j * 2 ^ 178) * 2 ^ 78 := by
    rw [hL, hj, a1]; linear_combination -e' - 2 ^ 64 * d
  rw [T, Int.add_mul_ediv_right _ _ (by norm_num)]
  clear * -
  omega

set_option maxHeartbeats 1000000 in
theorem plain_spec {d r} (h : OnRow d r) (kc : Std.Array I64 256#usize) (g : Slice I128) (κ c γ) (hk : IntsAre kc.val (spin c (Relation.whole κ)))
    (hg : IntsAre g.val γ) (hs : ∑ k, spin c (Relation.whole κ) k ^ 2 ≤ (r.Bt : ℤ) ^ 2) (hγ : ∀ t : Fin 257, |γ t| < 2 ^ 96) :
    score.plain d.b kc g ⦃ x => x.val = Scores.unitsOf r κ c γ ∧ |x.val| < 2 ^ 111 ⦄ := by
  have hB := h.bounds.Bt; have vb := h.1.Bt; have lg := hg.length; have := DIM_val
  generalize hy : spin c (Relation.whole κ) = y at hk hs
  have k1 (i : Fin 256) : |y i| ≤ 2 ^ 19 := by
    have : y i ^ 2 ≤ (r.Bt : ℤ) ^ 2 := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hs
    have := sq_le_sq.1 this
    rw [abs_of_nonneg (a := (r.Bt : ℤ)) (by positivity)] at this; omega
  unfold score.plain
  step with plain_sums kc g (by scalar_tac) (fun i hi => ints_get_sc hk ⟨i, hi⟩ ▸ k1 _) (fun i hi => ints_get_sc hg ⟨i, by omega⟩ ▸ hγ _) as ⟨dot, n2, e1, e2, e3⟩
  have s1 : dot.val = ∑ k : Fin 256, y k * γ k.castSucc := by
    rw [e1, Finset.sum_range]; exact Finset.sum_congr rfl fun k _ => by rw [ints_get_sc hk k, ← ints_get_sc hg k.castSucc]; rfl
  have s3 : n2.val = ∑ k : Fin 256, y k ^ 2 := by rw [e3, Finset.sum_range]; exact Finset.sum_congr rfl fun k _ => by rw [ints_get_sc hk k]
  rw [← s3] at hs
  have n0 : 0 ≤ n2.val := s3 ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bb : (r.Bt : ℤ) ^ 2 < 2 ^ 38 := by
    have : r.Bt ^ 2 < (2 ^ 19) ^ 2 := Nat.pow_lt_pow_left hB.2 (by norm_num)
    exact_mod_cast this
  simp only [lift, bind_tc_ok]
  have cb := up128 d.b
  rw [sq] at bb hs
  step as ⟨b2, eb⟩
  rw [cb, vb] at eb
  step as ⟨i2, ei⟩
  step as ⟨root, er⟩
  have u3 := hcastU i2
  have vr : (root.val : ℤ) = Squares.isqrt (((r.Bt : ℤ) ^ 2 - ∑ k, y k ^ 2) * 2 ^ 128) := by
    rw [er, Squares.isqrt, Int.sqrt]; congr 2
    show _ + 0 = _
    rw [sq, ← s3]; omega
  have br : root.val < 2 ^ 84 := by
    rw [er, Nat.sqrt_lt']; show _ + 0 < _; omega
  step as ⟨i4, e4⟩
  step as ⟨last, el⟩
  have vl : last.val = γ (Fin.last 256) := by
    rw [el, ← ints_get_sc hg (Fin.last 256), getElem!_pos g.val _ (by simp [lg])]; congr 2; simp; omega
  have bl := vl ▸ hγ (Fin.last 256)
  step as ⟨hi, lo, ew⟩
  step as ⟨i6, e6⟩
  rw [shr_sign last (k := 127) rfl] at e6
  step as ⟨i8, e8⟩
  step as ⟨i12, e12⟩
  rw [shl_val] at e12
  obtain ⟨o1, o2⟩ := oadd lo i12
  generalize core.num.U128.overflowing_add lo i12 = o at o1 o2
  obtain ⟨lo1, carry⟩ := o
  dsimp only at o1 o2
  show (do let i15 ← dot >>> 64#i32; _) ⦃ _ ⦄
  step as ⟨i15, e15⟩
  step as ⟨i19, e19⟩
  step as ⟨i20, e20⟩
  have mk : Mask (IScalar.hcast .U128 (IScalar.cast .I128 (UScalar.hcast .I64 i8))) (last.val < 0) := by
    refine mask_of_sign (by rw [up128, e8, UScalar.hcast_val_eq, IScalar.hcast_val_eq, e6]; split <;> decide +kernel) _
  have ul := hcastU last
  have ul' : last.val % 2 ^ 128 = last.val + if last.val < 0 then 2 ^ 128 else 0 := by
    have l := abs_lt.1 bl; clear * - l; split <;> omega
  have P1 : |(root.val : ℤ) * last.val| < 2 ^ 180 := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact (mul_lt_mul'' (show (root.val : ℤ) < 2 ^ 84 by exact_mod_cast br) bl (Int.natCast_nonneg _) (abs_nonneg _)).trans_le (by norm_num)
  have key := wide_math root.val hi.val lo.val _ last.val dot.val (root.val * last.val) (lt128 lo) br
    (by have : (hi.val : ℤ) * 2 ^ 128 + lo.val = root.val * (last.val % 2 ^ 128) := by rw [← ul]; exact_mod_cast ew
        rw [this, ul']; split <;> ring)
    (mk.and_right root) _ _ (hcastU dot) (by rw [hcastU i15, e15, shr_eq]) (UScalar.cast_fromBool .U128 carry).val
    (by rw [fromBool128, ← e12]; simp [o2])
  have v20 : i20.val = lo1.val / 2 ^ 78 := by rw [e20, Nat.shiftRight_eq_div_pow]
  have l20 : i20.val < 2 ^ 50 := by have l := lt128 lo1; clear * - l v20; omega
  rw [shl_val, show (50 : ℕ) = 128 - 78 from rfl, shl_mod _ _ (by norm_num)] at e19
  have v21 : (i19 ||| i20).val = i19.val + i20.val := by
    rw [show i19 ||| i20 = i20 ||| i19 from ueq (BitVec.or_comm _ _), or_high l20 e19, e19]; ring
  have T : |(dot.val * 2 ^ 64 + root.val * last.val) / 2 ^ 78| < 2 ^ 110 := by
    have l := abs_lt.1 P1; have l' := abs_le.1 e2; rw [abs_lt]
    generalize (root.val : ℤ) * last.val = P at *
    clear * - l l'; omega
  have vs : (UScalar.hcast .I128 (i19 ||| i20)).val = (dot.val * 2 ^ 64 + root.val * last.val) / 2 ^ 78 := by
    rw [hcastI, ← bmod128 (T.trans (by norm_num))]
    refine bmod_congr ?_
    rw [← key, v21, e19, v20, o1, wadd_sc, wadd_sc, wsub, e12]
  have T' := abs_lt.1 (vs ▸ T)
  generalize UScalar.hcast .I128 (i19 ||| i20) = sum at vs T' ⊢
  clear key v21 e19 v20 l20 o1 o2 e12 e15 e20 T P1 ul ul' mk e6 e8 ew er u3 e1 e3 bl br
  step as ⟨i22, e22⟩
  have hh := Pins.half_eq r h.2
  have rb : 0 ≤ Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83 ∧
      Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83 < 2 ^ 82 := by
    have : ∀ r ∈ Coin.rows.take 10, 0 ≤ Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83 ∧
      Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83 < 2 ^ 82 := by decide +kernel
    exact this r h.2
  step with mul_shift_spec b2 params.LN2_WIDE 83#u32 (by simp) (by simp)
    (by rw [eb, LN2_val]; show |Glaze.rounded _ 83| < _; rw [abs_lt]; clear * - rb; omega) as ⟨i23, e23⟩
  rw [eb, LN2_val] at e23
  have e23' : i23.val = Glaze.rounded (r.Bt * r.Bt * 58966440806378323534486035691038621100) 83 := e23
  rw [← e23'] at rb
  step as ⟨x, ex⟩
  refine ⟨?_, by rw [abs_lt]; clear * - ex e22 T' rb; omega⟩
  rw [ex, e22, vs, e23, Scores.unitsOf, hy, hh, ← s1, ← vr, vl]

end Refine.Pingo
