import Refine.MoulinUnaided.Proof.Engine.Sums
import Refine.MoulinUnaided.Proof.Engine.Interval
/-! # src/engine/sample.rs, Prime::draw and KeyPad

Draws by rejection are in Draws and Interval, and the sums of a chain in Chains and Sums. -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii word)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.sample hiding weights
open _root_.Moulin.Sampler (weights)

theorem wrap_add (a b : ℤ) : wrap (wrap a + wrap b) = wrap (a + b) := by
  obtain ⟨s, hs⟩ := wrap_mod a; obtain ⟨t, ht⟩ := wrap_mod b
  exact wrap_congr (by rw [hs, ht]; omega)
theorem narrow_word {a b c : U64} {x S : ℤ} (hc : (c.val : ℤ) = S % 2 ^ 64) (hx : x = a.val + 2 ^ 32 * b.val - S) (le : |x| < 2 ^ 62)
    {u : U64} (hu : u.val = b.val <<< 32 % U64.size) :
    (UScalar.hcast .I64 (core.num.U64.wrapping_sub (core.num.U64.wrapping_add a u) c)).val = x := by
  have := lt64 c
  rw [signed_hcast, signed_def, core.num.U64.wrapping_sub_val_eq, core.num.U64.wrapping_add_val_eq, hu, Nat.shiftLeft_eq,
    UScalar.size_UScalarTyU64, U64.size_eq]
  rw [abs_lt] at le
  split_ifs <;> omega
theorem zero_words (n : Usize) : alloc.vec.from_elem core.clone.CloneU64 0#u64 n ⦃ v => v.val = List.replicate n.val 0#u64 ⦄ := by
  step as ⟨v, hv⟩
  exact hv
/-- Writes the values that four sums each give, modulo the prime m. -/
theorem reduce_sums [Ext] {p m} (hp : PrimeIs p m) {sums out : Slice U64} {bias} {n : ℕ} {A : ℕ → ℕ → ℕ} {u z : ℕ → ℤ} (hn : n < 2 ^ 20)
    (len : 4 * n ≤ sums.val.length) (small : ∀ l i, A l i < 2 ^ 47) (hs : ∀ i < n, ∀ l < 4, (sums.val[4 * i + l]!).val = A l i)
    (hz : ∀ i, z i = ∑ l ∈ range 4, 2 ^ (32 * l) * (A l i : ℤ) - Ring.big bias) (ho : Words out.val n u) :
    reduce p sums bias out ⦃ r => Words r.val n fun i => z i % m ⦄ := by
  have range := hp.range
  have pos : (0 : ℤ) < m := by omega
  have grown (x) : (do let a ← ring.prime.Prime.of_big p x; ring.prime.Prime.grow p a) ⦃ r => r.val < m ∧
      (r.val : ℤ) ≡ Ring.big x * 2 ^ 64 [ZMOD m] ⦄ := spec_bind (of_big_spec hp x) fun a ha => spec_mono (grow_spec hp a) fun r hr => by
    have := Int.emod_lt_of_pos (Ring.big x) pos
    have := Int.emod_lt_of_pos (signed a * 2 ^ 64) pos
    refine ⟨by omega, ?_⟩
    rw [hr, signed_small (by omega), ha]
    exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).mul_right _)
  unfold reduce
  rw [← LawfulMonad.bind_assoc]
  refine spec_bind (grown bias) fun b ⟨lb, hb⟩ => ?_
  simp only [Std.lift, bind_tc_ok]
  have cb : (UScalar.hcast .I128 b).val = b.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
  unfold reduce_loop0
  refine spec_bind (fill_loop _ (fun l (x : U64) => x.val < m ∧ (x.val : ℤ) ≡ 2 ^ (32 * l) * 2 ^ 64 [ZMOD m]) 0#usize 4#usize _
    (by simp) le_rfl (fun l it it' x _ hl e _ _ => ?_) fun it it' x e => by
      simp only [reduce_loop0.body, e, bind_tc_ok]; exact spec.ret rfl) fun fs ⟨hf, _⟩ => ?_
  · have hl : l.val < 4 := hl
    simp only [reduce_loop0.body, e, bind_tc_ok, Std.lift]
    have cl : (UScalar.cast .U32 l).val = l.val := cast_small (by omega)
    step as ⟨s, hs⟩
    refine spec_bind (pow2_spec s (by omega)) fun y hy => ?_
    rw [← LawfulMonad.bind_assoc]
    refine spec_bind (grown y) fun w hw => ?_
    step as ⟨a, ha⟩
    rw [hy, hs, cl] at hw
    exact ⟨w, hw.1, hw.2, by rw [ha]⟩
  unfold reduce_loop1
  refine map_loop _ _ ho (by simpa using ho.1) (fun i it it' s hi e ls _ => ?_) fun it it' s e => by
    simp only [reduce_loop1.body, e, bind_tc_ok]; rfl
  simp only [reduce_loop1.body, e, bind_tc_ok]
  step as ⟨x, hx⟩
  refine spec_bind (Pₘ := fun (y : I128) => |y.val| ≤ m + 4 * (2 ^ 47 * m) ∧ y.val ≡ z i * 2 ^ 64 [ZMOD m]) ?_ fun y ⟨ly, hy⟩ => ?_
  · unfold reduce_loop1_loop0
    refine index_loop _ (fun k (y : I128) => |y.val| ≤ m + k * (2 ^ 47 * m) ∧
      y.val ≡ (∑ l ∈ Finset.range k, 2 ^ (32 * l) * (A l i : ℤ) - Ring.big bias) * 2 ^ 64 [ZMOD m]) _ _ _ _ (by simp)
      ⟨by rw [hx, cb, abs_neg, Nat.abs_cast]; simp; omega, by rw [hx, cb]; simpa using hb.neg⟩ ?_ ?_
    · rintro l it it' y hl e ⟨ly, hy⟩
      have hl : l.val < 4 := hl
      simp only [reduce_loop1_loop0.body, e, bind_tc_ok, Std.lift]
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨a, ha⟩
      rw [← getElem!_pos sums.val i2.val (by omega), h2, h1] at ha
      have va : a.val = A l i := ha ▸ hs i hi l hl
      have := small l i
      refine spec_bind (array_get fs hl) ?_; rintro _ rfl
      obtain ⟨lf, mf⟩ := hf l (by simp) hl
      refine spec_bind (product_spec _ _) fun t ht => spec.ret ⟨_, rfl, ?_⟩
      rw [signed_hcast, signed_small (by omega), signed_small (by omega), va] at ht
      have t0 : 0 ≤ t.val := by rw [ht]; positivity
      have t1 : t.val ≤ 2 ^ 47 * m := by rw [ht]; exact mul_le_mul (by exact_mod_cast this.le) (by exact_mod_cast lf.le) (by positivity) (by positivity)
      have l3 : (l.val : ℤ) * (2 ^ 47 * m) ≤ 3 * (2 ^ 47 * m) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
      rw [abs_le] at ly
      have sum : (core.num.I128.wrapping_add y t).val = y.val + t.val := by
        rw [core.num.I128.wrapping_add_val_eq]; exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
      rw [sum, Nat.cast_succ, add_mul, one_mul, sum_range_succ, ht]
      refine ⟨abs_le.2 ⟨by omega, by omega⟩, (hy.add (mf.mul_left _)).trans (by rw [show ∀ a b c d e : ℤ,
        (a - b) * e + d * (c * e) = (a + c * d - b) * e from fun _ _ _ _ _ => by ring])⟩
    · rintro it it' y e h
      simp only [reduce_loop1_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, hz i ▸ h⟩
  refine spec_bind (shrink_spec hp y (by omega)) fun w ⟨lw, hw⟩ => ?_
  step as ⟨s', hs'⟩
  exact ⟨_, w, rfl, by simp [hs'], cancel hp.odd lw (hw.trans hy)⟩

variable [X : Ext] {H : Calls} (hH : Serves H) {d : Draws} {v : Str} {s : String} (hv : bytes v.val = ascii s)
  (k n : Usize) (hk : k.val < 2 ^ 14) (hn : n.val < 2 ^ 20) {c : engine.params.Chain} {w last : ℕ} (hc : ChainIs c w last)
include hH hv hk hn hc
theorem narrow_spec (fit : top w last < 2 ^ 62) : narrow d v k c n ⦃ r => Ints r.val n (chain H (bytes d.val) w last s k) ⦄ := by
  unfold narrow
  rw [← LawfulMonad.bind_assoc]
  refine spec_bind (top_bits hc) fun b hb => ?_
  have : b.val ≤ 62 := hb ▸ Nat.size_le.2 fit
  simp only [massert, show b ≤ 62#u32 from this, if_true, bind_tc_ok]
  refine spec_bind (sums_spec hv k n hk hn (show H = Wire.calls from hH) hc (L := 2#usize) (by decide) fun t _ =>
    (weight_le ..).trans_lt (by unfold top at fit; show _ < 2 ^ 64; omega)) fun sums ⟨A, len, small, hs, val⟩ => ?_
  refine spec_bind (chain_bias hc) fun bias hb => spec_bind (array_get bias (by decide)) ?_; rintro _ rfl
  step as ⟨out, ho⟩
  simp only [secret_new, bind_tc_ok]
  unfold narrow_loop
  refine index_loop _ (fun i (out : alloc.vec.Vec I64) => Written (fun x (u : I64) => u.val = chain H (bytes d.val) w last s k x)
    (fun _ => True) n.val i out.val) _ _ _ _ (by simp) (Written.start ho trivial) ?_ ?_
  · rintro i it it' out hi e ho
    have len : 2 * n.val ≤ sums.val.length := len
    simp only [narrow_loop.body, e, bind_tc_ok, secret_deref, deref_mut_eq, Std.uncurry_apply_pair, Std.lift,
      alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    step as ⟨i1, h1⟩
    refine spec_bind (get_usize sums (by omega)) ?_; rintro _ rfl
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    refine spec_bind (get_usize sums (by omega)) ?_; rintro _ rfl
    step as ⟨u, hu⟩
    refine spec_bind (put_usize out (by rw [ho.1]; omega)) ?_
    rintro ⟨_, back⟩ hb'
    refine spec.ret ⟨_, rfl, hb' _ ▸ ho.set (narrow_word (hb ▸ big_word bias) ?_ ((chain_le ..).trans_lt (by exact_mod_cast fit)) hu)⟩
    rw [val, h1, h4, h3, show (sums.val[2 * i.val]!).val = _ from hs i hi 0 (by decide), show (sums.val[2 * i.val + 1]!).val = _ from
      hs i hi 1 (by decide)]
    simp [sum_range_succ]
  · rintro it it' out e ho
    simp only [narrow_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, ho.1, ho.all⟩
omit hH in
theorem big_calls (hH : H = Wire.calls) : engine.sample.big d v k c n ⦃ r => Bigs r.val n (chain H (bytes d.val) w last s k) ⦄ := by
  have most := sum_lt hc
  unfold engine.sample.big
  refine spec_bind (sums_spec hv k n hk hn hH hc (L := 5#usize) (by decide) fun t _ =>
    (weight_le ..).trans_lt (most.trans (by decide))) fun sums ⟨A, len, small, hs, val⟩ => ?_
  refine spec_bind (chain_bias hc) fun bias hb => spec_bind (big_negate _) fun low hl => ?_
  step as ⟨out, ho⟩
  · rfl
  simp only [secret_new, bind_tc_ok]
  unfold big_loop0
  refine index_loop _ (fun i (out : alloc.vec.Vec ring.int192.I192) => Written (fun x u => Ring.big u = chain H (bytes d.val) w last s k x)
    (· = low) n.val i out.val) _ _ _ _ (by simp) (Written.start ho rfl) ?_ ?_
  · rintro i it it' out hi e ho
    have len : 5 * n.val ≤ sums.val.length := len
    have lo : i.val < out.val.length := ho.1 ▸ hi
    simp only [big_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun (o : alloc.vec.Vec ring.int192.I192) => ∃ u, o.val = out.val.set i.val u ∧
      Ring.big u = wrap (-Ring.big bias + ∑ l ∈ range 5, 2 ^ (32 * l) * (A l i : ℤ))) ?_ fun o ⟨u, eo, hu⟩ => spec.ret ⟨_, rfl, ?_⟩
    · unfold big_loop0_loop0
      refine index_loop _ (fun j (o : alloc.vec.Vec ring.int192.I192) => ∃ u, o.val = out.val.set i.val u ∧
        Ring.big u = wrap (-Ring.big bias + ∑ l ∈ range j, 2 ^ (32 * l) * (A l i : ℤ))) _ _ _ _ (by simp) ⟨low, ?_, by simpa using hl⟩ ?_ ?_
      · have := ho.2 i hi
        rw [if_neg (Nat.lt_irrefl _), getElem!_pos out.val i.val lo] at this
        rw [← this, List.set_getElem_self]
      · rintro l it it' o hl e ⟨u, eo, hu⟩
        have hl : l.val < 5 := hl
        have lo' : i.val < o.val.length := by simpa [eo] using lo
        simp only [big_loop0_loop0.body, e, bind_tc_ok, secret_deref, deref_mut_eq, Std.uncurry_apply_pair, Std.lift,
          alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
        refine spec_bind (get_usize o lo') ?_; rintro _ rfl
        step as ⟨i2, h2⟩
        step as ⟨i3, h3⟩
        refine spec_bind (get_usize sums (by omega)) ?_; rintro _ rfl
        have cl : (UScalar.cast .U32 l).val = l.val := cast_small (by omega)
        step as ⟨t, ht⟩
        refine spec_bind (shl_spec _ t (by omega)) fun y hy => spec_bind (big_add _ _) fun z hz => spec_bind (put_usize o lo') ?_
        rintro ⟨_, back⟩ hb'
        refine spec.ret ⟨_, rfl, z, by rw [hb', eo, List.set_set], ?_⟩
        rw [hz, hy, big_three, h3, h2, show (sums.val[5 * i.val + l.val]!).val = _ from hs i hi l hl, ht, cl, eo,
          getElem!_pos _ _ (by simpa), List.getElem_set_self, hu, wrap_add, sum_range_succ]
        refine congrArg wrap ?_
        rw [show (0#u64 : U64).val = 0 from rfl, if_pos (by decide), Nat.cast_zero]
        ring
      · rintro it it' o e h
        simp only [big_loop0_loop0.body, e, bind_tc_ok]
        exact spec.ret ⟨_, rfl, h⟩
    · rw [eo]
      refine ho.set ?_
      have le := chain_le H (bytes d.val) w last s k i
      rw [hu, hb, neg_add_eq_sub, ← show _ = ∑ l ∈ range 5, _ - _ from val i]
      exact wrap_eq (le.trans_lt (by unfold top; exact_mod_cast (by omega : 155 * (weights w last).sum < 2 ^ 191)))
  · rintro it it' out e ho
    simp only [big_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, ho.1, ho.all⟩
theorem big_spec : engine.sample.big d v k c n ⦃ r => Bigs r.val n (chain H (bytes d.val) w last s k) ⦄ :=
  big_calls hv k n hk hn hc (show H = Wire.calls from hH)
omit hH in
theorem wide_calls (hH : H = Wire.calls) (fit : top w last < 2 ^ 126) :
    engine.sample.wide d v k c n ⦃ r => Ints r.val n (chain H (bytes d.val) w last s k) ⦄ := by
  unfold engine.sample.wide
  rw [← LawfulMonad.bind_assoc]
  refine spec_bind (top_bits hc) fun b hb => ?_
  have : b.val ≤ 126 := hb ▸ Nat.size_le.2 fit
  simp only [massert, show b ≤ 126#u32 from this, if_true, bind_tc_ok]
  refine spec_bind (big_calls hv k n hk hn hc hH) fun values hval => ?_
  step as ⟨out, ho⟩
  simp only [secret_new, bind_tc_ok]
  unfold wide_loop
  refine index_loop _ (fun i (out : alloc.vec.Vec I128) => Written (fun x (u : I128) => u.val = chain H (bytes d.val) w last s k x)
    (fun _ => True) n.val i out.val) _ _ _ _ (by simp) (Written.start ho trivial) ?_ ?_
  · rintro i it it' out hi e ho
    simp only [wide_loop.body, e, bind_tc_ok, secret_deref, deref_mut_eq, Std.uncurry_apply_pair,
      alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (get_usize values (hval.1 ▸ hi)) ?_; rintro _ rfl
    refine spec_bind (low_i128_spec _) fun u hu => spec_bind (put_usize out (ho.1 ▸ hi)) ?_
    rintro ⟨_, back⟩ hb'
    refine spec.ret ⟨_, rfl, hb' _ ▸ ho.set ?_⟩
    have le := abs_lt.1 ((chain_le H (bytes d.val) w last s k i).trans_lt (show (top w last : ℤ) < 2 ^ 126 by exact_mod_cast fit))
    rw [hu, hval.2 i hi]
    exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
  · rintro it it' out e ho
    simp only [wide_loop.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, ho.1, ho.all⟩
theorem wide_chain (fit : top w last < 2 ^ 126) :
    engine.sample.wide d v k c n ⦃ r => Ints r.val n (chain H (bytes d.val) w last s k) ⦄ := wide_calls hv k n hk hn hc (show H = Wire.calls from hH) fit
theorem residues_of_spec (fit : w ≤ 45) (low : last < 2 ^ 128 := by norm_num) : engine.sample.residues_of d v k c n ⦃ r => Residues r.1 .Q1 n (chain H (bytes d.val) w last s k) ∧
    Ring.Words r.2.val n fun i => chain H (bytes d.val) w last s k i % Moulin.P ⦄ := by
  have few : ∀ t < 45, Moulin.Sampler.w (t + 1) < 2 ^ 128 := by decide +kernel
  unfold engine.sample.residues_of
  refine spec_bind (sums_spec hv k n hk hn (show H = Wire.calls from hH) hc (L := 4#usize) (by decide) fun t ht => ?_) fun sums ⟨A, len, small, hs, val⟩ => ?_
  · rw [weight_eq ht]
    split_ifs
    exacts [few t (by omega), low]
  have one {p m bias out u} (hp : PrimeIs p m) (hb : Ring.big bias = 256 * (weights w last).sum) (ho : Words out.val n u) :=
    reduce_sums hp (sums := sums.deref) (out := out) (z := chain H (bytes d.val) w last s k) hn (by simpa using len) small
      (by simpa using hs) (fun i => hb ▸ val i) ho
  refine spec_bind (residues_zero _ n (by omega)) fun r hr => spec_bind (zero_words n) fun out ho => ?_
  simp only [secret_new, bind_tc_ok]
  unfold residues_of_loop
  refine spec_bind (rows_loop (fun g z => z = fun i => chain H (bytes d.val) w last s k i % prime g) _ (residues_iff.1 hr) rfl rfl
    (fun g it it' r F hg e h _ => ?_) fun it it' r e => by simp only [residues_of_loop.body, e, bind_tc_ok]; rfl) fun r ⟨F, hF, e⟩ => ?_
  · simp only [residues_of_loop.body, e, bind_tc_ok, secret_deref]
    refine prime_at hg.2 fun p hp => spec_bind (chain_bias hc) fun bias hb => spec_bind (row_mut_spec h g hg) ?_
    rintro ⟨row, back⟩ ⟨hw, hback⟩
    exact spec_bind (one hp hb hw) fun row' hw' => spec.ret ⟨_, _, rfl, hback row' _ hw', rfl⟩
  simp only [secret_deref, deref_mut_eq, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair]
  refine spec_bind (chain_bias hc) fun bias hb => spec_bind field_spec fun p hp => ?_
  refine spec_bind (one (out := out.slice) (u := fun i => (out.slice.val[i]!).val) hp hb ⟨by rw [show out.slice.val = out.val from rfl, ho]; simp,
    fun _ _ => rfl⟩) fun row hw => spec.ret ⟨hF.residues fun g hg i _ => by rw [e g hg]; simp [first], hw⟩
omit hH hv hk hn hc in
theorem keyed : Keyed := ⟨fun _ _ => fresh_spec, fun H d hH => ⟨fun v i => stream_eq (show H = Wire.calls from hH) v i ▸ spec.ret (Wire.yields_opened _),
  fun ch v n e hv hn => by
    obtain ⟨c, e', hc⟩ := spec_imp_exists (chain_plain 13#usize (by decide))
    obtain rfl := Result.ok_injective (e.symm.trans e')
    exact wide_chain hH hv 0#usize n (by decide) hn hc (tops.2.2.2.2.2.2.2.2.2.trans (by decide))⟩⟩
end Refine.MoulinUnaided.Engine
