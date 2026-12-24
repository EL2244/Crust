import Refine.GlazeSamples.Statement.Wide
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.MoulinUnaided.Proof.Ring.Int192
import Refine.MoulinUnaided.Proof.CoreField
/-! # Reduction and products modulo Q2 -/
noncomputable section
namespace Refine.GlazeSamples.Wide.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open _root_.Refine.MoulinUnaided (Word fp_mul fp_sub)
open MoulinUnaided.Ring
open GlazeLasting (Q ZQ IsZ Q_eq)
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem rest_of {x m k r : ℤ} (e : r = x - m * k) (lo : 0 ≤ r) (hi : r < m) : r = x % m := by
  rw [show x = r + m * k by omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt lo hi]
theorem floor_of (x : ℤ) {d : ℤ} (h : 0 < d) : d * (x / d) ≤ x ∧ x < d * (x / d) + d := by
  have := Int.mul_ediv_add_emod x d; have := Int.emod_nonneg x h.ne'; have := Int.emod_lt_of_pos x h; omega
theorem P_eq : Moulin.P = 16476570255361 := rfl
theorem Q2_eq : Q2 = 89706981203733960931912017984685636442709967805208577 := by rw [Q2, Q_eq, P_eq]
theorem Q2_range : (0 : ℤ) < Q2 ∧ (Q2 : ℤ) < 2 ^ 176 := by rw [Q2_eq]; norm_num
theorem estimate {c lo s : ℤ} (hc : -2 ^ 62 ≤ c ∧ c ≤ 2 ^ 62) (hl : 0 ≤ lo ∧ lo < 2 ^ 128) (hs : s = c * 4923939700873696147 / 2 ^ 110) :
    (-2 ^ 15 ≤ s ∧ s ≤ 2 ^ 15) ∧ 0 ≤ lo + 2 ^ 128 * c - Q2 * (s - 1) ∧ lo + 2 ^ 128 * c - Q2 * (s - 1) < 3 * Q2 := by
  have := floor_of (c * 4923939700873696147) (d := 2 ^ 110) (by norm_num)
  rw [← hs] at this; clear hs
  rw [Q2_eq]; push_cast
  norm_num at hc hl this
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [this.1, this.2, hc.1, hc.2, hl.1, hl.2]
theorem estimate_long {n t s : ℤ} (hn : 0 ≤ n ∧ n < 2 ^ 208) (ht : t = n / 2 ^ 144) (hs : s = t * 4923939700873696147 / 2 ^ 94) :
    (0 ≤ s ∧ s < 2 ^ 33) ∧ 0 ≤ n - Q2 * s ∧ n - Q2 * s < 2 * Q2 := by
  have a := floor_of n (d := 2 ^ 144) (by norm_num); have b := floor_of (t * 4923939700873696147) (d := 2 ^ 94) (by norm_num)
  have t0 : 0 ≤ t := ht ▸ Int.ediv_nonneg hn.1 (by norm_num)
  have s0 : 0 ≤ s := hs ▸ Int.ediv_nonneg (by positivity) (by norm_num)
  rw [← ht] at a; rw [← hs] at b; clear hs ht
  rw [Q2_eq]; push_cast
  norm_num at a b hn
  refine ⟨⟨s0, ?_⟩, ?_, ?_⟩ <;> linarith [a.1, a.2, b.1, b.2, hn.1, hn.2]
theorem one_step {x m k v r : ℤ} (e : v = x - m * k) (lo : 0 ≤ v) (hi : v < 2 * m) (hr : r = if v < m then v else v - m) : r = x % m := by
  split at hr
  · exact rest_of (k := k) (hr.trans e) (by omega) (by omega)
  · exact rest_of (k := k + 1) (by rw [hr, e]; ring) (by omega) (by omega)
theorem two_steps {x m k v w r : ℤ} (e : v = x - m * k) (lo : 0 ≤ v) (hi : v < 3 * m) (hw : w = if v < m then v else v - m)
    (hr : r = if w < m then w else w - m) : r = x % m := by
  split at hw
  · exact one_step (hw.trans e) (by omega) (by omega) hr
  · exact one_step (k := k + 1) (by rw [hw, e]; ring) (by omega) (by omega) hr
theorem top_part (a b c : U64) : big (Array.make 3#usize [a, b, c]) = (a.val + 2 ^ 64 * b.val) + 2 ^ 128 * signed c := by
  rw [big_three, signed_def]; split <;> ring
theorem crt {n low i r : ℤ} (lq : low = n % 5444517870735015415413993718908291373057)
    (hi : i = 5444517870735015415413993718908291373057 * ((n - low) * 5523276209620 % 16476570255361)) (hr : r = wrap (low + i)) : r = n % Q2 := by
  have a := floor_of n (d := 5444517870735015415413993718908291373057) (by norm_num)
  have b := floor_of ((n - low) * 5523276209620) (d := 16476570255361) (by norm_num)
  rw [Int.emod_def] at lq hi
  generalize n / 5444517870735015415413993718908291373057 = j at *
  generalize (n - low) * 5523276209620 / 16476570255361 = k at *
  have en : n - low = 5444517870735015415413993718908291373057 * j := by linarith
  rw [en] at hi b
  rw [hr, wrap_eq (by rw [abs_lt]; norm_num; constructor <;> linarith [a.1, a.2, b.1, b.2]), Q2_eq]
  push_cast
  exact rest_of (k := k - j * 1825111389216285889927338749092992351699) (by linarith) (by linarith [a.1, b.1]) (by linarith [a.2, b.2, Int.add_one_le_iff.2 a.2, Int.add_one_le_iff.2 b.2])
theorem p_spec : moulin_core.field.P ⦃ r => r.val = 16476570255361 ⦄ := Refine.Moulin.P_spec
theorem less_pick (x m : I192) (hx : 0 ≤ big x ∧ big x < 2 ^ 190) (hm : 0 ≤ big m ∧ big m < 2 ^ 190) :
    wide.less x m ⦃ r => big r = if big x < big m then big x else big x - big m ⦄ := by
  unfold wide.less
  refine spec_bind (big_sub _ _) fun y hy => spec_bind (sign_spec _) fun w hw => ?_
  rw [wrap_eq (by rw [abs_lt]; omega)] at hy
  refine spec_bind (core.hint.black_box_spec w) fun w' e => ?_
  subst e
  refine spec_mono (select_spec _ _ hw) fun r hr => ?_
  split
  · rw [hr.1 (by omega)]
  · rw [hr.2 (by omega), hy]

variable [A : GlazeLasting.Arith.Laws]
theorem q_spec : glaze_lasting.zq.Q ⦃ r => big r = 5444517870735015415413993718908291373057 ⦄ :=
  spec_mono A.modulus fun r h => by rw [h, Q_eq]; rfl
theorem q2_lit : wide.Q2 ⦃ r => big r = 89706981203733960931912017984685636442709967805208577 ⦄ := by
  unfold wide.Q2
  refine spec_bind q_spec fun q hq => spec_bind p_spec fun p hp => spec_mono (mul_u64_spec _ _) fun r hr => ?_
  rw [hr, hq, hp, wrap_eq (by norm_num)]; norm_num
theorem q2_spec : wide.Q2 ⦃ r => big r = Q2 ⦄ := spec_mono q2_lit fun r h => by rw [h, Q2_eq]; rfl

theorem less_q (v : I192) (lo : 0 ≤ big v) (hi : big v < 3 * Q2) :
    (do let q ← wide.Q2; wide.less v q) ⦃ r => (big r = if big v < Q2 then big v else big v - Q2) ∧ 0 ≤ big r ∧ big r < 3 * Q2 ⦄ := by
  have := Q2_range
  refine spec_bind q2_spec fun q h => spec_mono (less_pick _ _ (by omega) (by omega)) fun r hr => ⟨h ▸ hr, ?_⟩
  split at hr <;> omega
theorem reduce_spec (x : I192) (h : |big x| < 2 ^ 190) : wide.reduce x ⦃ r => big r = big x % Q2 ⦄ := by
  obtain ⟨a, b, c, rfl⟩ := three x
  have lo : 0 ≤ (a.val : ℤ) + 2 ^ 64 * b.val ∧ (a.val : ℤ) + 2 ^ 64 * b.val < 2 ^ 128 := by have := lt64 a; have := lt64 b; omega
  have ex := top_part a b c
  have bound : -2 ^ 62 ≤ signed c ∧ signed c ≤ 2 ^ 62 := by rw [ex, abs_lt] at h; omega
  unfold wide.reduce
  step as ⟨i, hi⟩
  obtain rfl : i = c := by simpa using hi
  simp only [lift, bind_tc_ok]
  have h1 : (UScalar.hcast .I64 i).val = signed i := by rw [UScalar.hcast_val_eq]; rfl
  have h2 : (IScalar.cast .I128 (UScalar.hcast .I64 i)).val = signed i := by
    rw [IScalar.cast_val_eq, h1]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  have h3 : (UScalar.hcast .I128 wide.RECIPROCAL).val = 4923939700873696147 := by unfold wide.RECIPROCAL; rfl
  have h4 : (core.num.I128.wrapping_mul (IScalar.cast .I128 (UScalar.hcast .I64 i)) (UScalar.hcast .I128 wide.RECIPROCAL)).val = signed i * 4923939700873696147 := by
    rw [core.num.I128.wrapping_mul_val_eq, h2, h3]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  generalize core.num.I128.wrapping_mul _ _ = m at h4
  step as ⟨s, hs⟩
  rw [Scalar.shr_eq, h4] at hs
  obtain ⟨sb, v0, v1⟩ := estimate bound lo hs
  rw [← ex] at v0 v1
  generalize Array.make 3#usize [a, b, i] = x at *
  clear * - sb v0 v1 A
  have h5 : (IScalar.cast .I64 s).val = s.val := by
    rw [IScalar.cast_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  have h6 : (core.num.I64.wrapping_sub (IScalar.cast .I64 s) 1#i64).val = s.val - 1 := by
    rw [core.num.I64.wrapping_sub_val_eq, h5]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  generalize core.num.I64.wrapping_sub _ _ = k at h6
  have := Q2_range
  refine spec_bind q2_spec fun q hq => spec_bind (mul_i64_spec _ _) fun u hu => spec_bind (big_sub _ _) fun v hv => ?_
  obtain ⟨t, et⟩ := wrap_mod (big q * k.val)
  rw [← hu, hq, h6] at et
  rw [wrap_congr (y := big x - Q2 * (s.val - 1)) (by rw [et, ← sub_sub, Int.sub_mul_emod_self_left]), wrap_eq (by rw [abs_lt]; omega)] at hv
  rw [← hv] at v0 v1
  rw [← bind_assoc_eq]
  exact spec_bind (less_q v v0 v1) fun w hw => spec_mono (less_q w hw.2.1 hw.2.2) fun r hr => two_steps hv v0 v1 hw.1 hr.1

theorem reduce_long_spec (n : ℕ) (low : I192) (top : U64) (hn : n < 2 ^ 208) (hl : big low % 2 ^ 192 = n % 2 ^ 192) (ht : top.val = n / 2 ^ 144) :
    wide.reduce_long low top ⦃ r => big r = n % Q2 ⦄ := by
  unfold wide.reduce_long
  simp only [lift, bind_tc_ok]
  have h1 : (UScalar.cast .U128 top).val = top.val := by clear * -; scalar_tac
  have h2 : (UScalar.cast .U128 wide.RECIPROCAL).val = 4923939700873696147 := by unfold wide.RECIPROCAL; rfl
  have h3 : (core.num.U128.wrapping_mul (UScalar.cast .U128 top) (UScalar.cast .U128 wide.RECIPROCAL)).val = top.val * 4923939700873696147 := by
    rw [core.num.U128.wrapping_mul_val_eq, h1, h2, Refine.Moulin.size128]; have := lt64 top; clear * - this; omega
  generalize core.num.U128.wrapping_mul _ _ = m at h3
  step as ⟨s, hs⟩
  rw [Nat.shiftRight_eq_div_pow, h3] at hs
  obtain ⟨sb, v0, v1⟩ := estimate_long (n := n) (t := top.val) (s := s.val) ⟨Int.natCast_nonneg n, by clear * - hn; omega⟩
    (by rw [ht, Int.natCast_div, Nat.cast_pow]; rfl) (by rw [hs, Int.natCast_div, Nat.cast_pow, Nat.cast_mul]; rfl)
  clear * - sb v0 v1 hl A
  have h5 : (UScalar.cast .U64 s).val = s.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  generalize UScalar.cast .U64 s = k at h5
  have := Q2_range
  refine spec_bind q2_spec fun q hq => spec_bind (mul_u64_spec _ _) fun u hu => spec_bind (big_sub _ _) fun v hv => ?_
  obtain ⟨t, et⟩ := wrap_mod (big q * k.val)
  rw [← hu, hq, h5] at et
  rw [wrap_congr (y := n - Q2 * s.val) (by rw [et, ← sub_sub, Int.sub_mul_emod_self_left, Int.sub_emod, hl, ← Int.sub_emod]),
    wrap_eq (by rw [abs_lt]; clear * - v0 v1 this; generalize n - Q2 * (s.val : ℤ) = y at *; omega)] at hv
  rw [← hv] at v0 v1
  exact spec_mono (less_q v v0 (by clear * - v1 this; omega)) fun r hr => one_step hv v0 v1 hr.1

theorem lifted_p {x : U64} {u : ZMod onP.p} (h : IsP x u) : moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.lifted x ⦃ r => big r = Q * u.val ⦄ := by
  have lt : u.val < 16476570255361 := ZMod.val_lt (n := 16476570255361) u
  unfold moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.lifted
  rw [MoulinUnaided.fp_value, bind_tc_ok]
  refine spec_bind q_spec fun q hq => spec_mono (mul_u64_spec _ _) fun r hr => ?_
  rw [hr, hq, show x.val = u.val from h, wrap_eq (by rw [abs_lt]; omega), Q_eq]; rfl

theorem times_spec [Ext] [S : GlazeLasting.Streams.Laws] (a b : I192) : wide.times a b ⦃ r => big r = big a * big b % Q2 ⦄ := by
  unfold wide.times
  refine spec_bind (A.from_big a) fun z hz => spec_bind (A.from_big b) fun z1 h1 => spec_bind (A.mul hz h1) fun z2 h2 => spec_bind (A.value h2) fun low hl => ?_
  refine spec_bind (S.mod_p a) fun f hf => spec_bind (S.mod_p b) fun f1 g1 => spec_bind (fp_mul hf g1) fun f2 g2 => spec_bind (S.mod_p low) fun f3 g3 => ?_
  refine spec_bind (fp_sub g2 g3) fun f4 g4 => ?_
  have inv : wide.OVER_Q ⦃ r => Word r (5523276209620 : Moulin.Fp) ⦄ := by unfold wide.OVER_Q moulin_core.field.Fp.residue; exact (spec_ok _).2 rfl
  refine spec_bind inv fun f5 g5 => spec_bind (fp_mul g4 g5) fun f6 g6 => spec_bind (lifted_p g6) fun i hi => spec_mono (big_add _ _) fun r hr => ?_
  rw [← Int.cast_mul] at hl
  rw [← Int.cast_mul] at hi
  generalize big a * big b = n at *
  have lq : big low = n % 5444517870735015415413993718908291373057 := by rw [hl, ZMod.val_intCast, Q_eq]; rfl
  have e : (((n : Moulin.Fp) - (big low : Moulin.Fp)) * 5523276209620) = (((n - big low) * 5523276209620 : ℤ) : Moulin.Fp) := by push_cast; rfl
  have e2 : ((((n - big low) * 5523276209620 : ℤ) : Moulin.Fp).val : ℤ) = (n - big low) * 5523276209620 % 16476570255361 := ZMod.val_intCast _
  rw [Q_eq] at hi
  have hi : big i = 5444517870735015415413993718908291373057 * ((n - big low) * 5523276209620 % 16476570255361) := by rw [← e2, ← e]; exact hi
  exact crt lq hi hr

end Refine.GlazeSamples.Wide.Own
