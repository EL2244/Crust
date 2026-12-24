import Refine.GlazeSamples.Proof.Bytes.Numbers
import Refine.GlazeLasting.Proof.Arith.Pack
import Refine.Glaze.Proof.Base
/-! # pack -/
noncomputable section
namespace Refine.GlazeSamples.Packed.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open MoulinUnaided.Ring (big)
open GlazeLasting.Arith.Own (le_add le_congr number_get)

/-- The samples of I take n bits. -/
def Bits {M : Type} (I : wide.Modulus M) (n : ℕ) : Prop := 0 < n ∧ n ≤ 176 ∧ I.BITS ⦃ b => b.val = n ⦄
theorem bits_of {M : Type} (I : wide.Modulus M) (k Is) [L : Modulus.Laws I k Is] : Bits I k.bits := by
  refine ⟨?_, ?_, L.bits⟩ <;> rcases L.kind with rfl | rfl <;> simp [Kind.bits]
variable {M : Type} {I : wide.Modulus M} {n : ℕ}
theorem size_spec (w : Glaze.Words64) (B : Bits I n) (count : Usize) (h : count.val < 2 ^ 32) : samples.bytes I count ⦃ r => r.val = (n * count.val + 7) / 8 ⦄ := by
  have := w.max
  unfold samples.bytes
  refine spec_bind B.2.2 fun b hb => ?_
  have := B.2.1
  have c : (UScalar.cast .Usize b).val = n := by rw [← hb]; simp
  have : count.val * n ≤ 2 ^ 32 * 176 := Nat.mul_le_mul h.le B.2.1
  simp only [lift, bind_tc_ok]
  refine spec_bind (Usize.mul_spec (by rw [c]; omega)) fun i hi => ?_
  step as ⟨r, hr⟩
  rw [hr, hi, c, mul_comm]; rfl
theorem width_spec (B : Bits I n) (w : U32) (h : 64 * w.val < n) : samples.width I w ⦃ r => r.val = min (n - 64 * w.val) 64 ⦄ := by
  have := B.2.1
  unfold samples.width
  step as ⟨i, hi⟩
  refine spec_bind B.2.2 fun b hb => ?_
  step as ⟨j, hj⟩
  split
  · step as ⟨i3, h3⟩
    refine spec_bind B.2.2 fun b' hb' => ?_
    step as ⟨r, hr⟩
    scalar_tac
  · rw [spec_ok]; scalar_tac
theorem count_spec (B : Bits I n) {α} (f : U32 → Result α) (p : α → Prop) (h : ∀ c : U32, c.val = (n + 63) / 64 → f c ⦃ p ⦄) :
    (do let i ← I.BITS; let c ← core.num.U32.div_ceil i 64#u32; f c) ⦃ p ⦄ := by
  refine spec_bind B.2.2 fun b hb => ?_
  step as ⟨c, hc⟩
  exact h c (by rw [hc, hb]; rfl)
theorem u64_to_le (x : U64) : bytes (core.num.U64.to_le_bytes x).val = le 8 x.val := by
  simpa [core.num.U64.to_le_bytes] using toLE_bytes 8 x.bv
/-- The whole words of T stand after the bytes o, and held keeps the rest of its t bits. -/
def Put (o : Bytes) (T t : ℕ) (s : alloc.vec.Vec U8 × U128 × U32) : Prop :=
  T < 2 ^ t ∧ s.2.2.val = t % 64 ∧ bytes s.1.val = o ++ le (8 * (t / 64)) T ∧ s.2.1.val = T / 2 ^ (64 * (t / 64))
theorem put_word (B : Bits I n) (x : Slice _) (v : Usize) (hv : v.val < x.length) {y} (hy : big x.val[v.val] = (y : ℕ)) (lt : y < 2 ^ n) (o : Bytes) (T t : ℕ)
    (room : o.length + (t + n) / 8 + 16 ≤ Usize.max) (c : U32) (hc : c.val = (n + 63) / 64) (s) (hs : Put o T t s) :
    samples.pack_loop0_loop0 I ⟨0#u32, c⟩ x s.1 s.2.1 s.2.2 v ⦃ r => Put o (T + 2 ^ t * y) (t + n) r ⦄ := by
  have := B.1; have := B.2.1
  unfold samples.pack_loop0_loop0
  refine span_loop steps32 _ (fun w r => Put o (T + 2 ^ t * (y % 2 ^ (64 * w))) (t + min n (64 * w)) r) _ _ _ _ (by simpa [Nat.mod_one] using hs) ?_ ?_
  · rintro w it it' ⟨out, held, bits⟩ - hw e ⟨p1, p2, p3, p4⟩
    have hw : 64 * w.val < n := by omega
    rw [min_eq_right hw.le] at p1 p2 p3 p4
    dsimp only at p2 p3 p4
    simp only [samples.pack_loop0_loop0.body, e, bind_tc_ok, lift]
    have cw : (UScalar.cast .Usize w).val = w.val := by simp
    step as ⟨a, ha⟩
    step as ⟨u, hu⟩
    have eu : u.val = y / 2 ^ (64 * w.val) % 2 ^ 64 := by
      rw [← words_of a y (ha ▸ hy) w.val (by omega), hu, getElem!_pos a.val _ (by simp; omega)]; simp
    have ul := word_lt lt hw
    rw [← eu] at ul
    generalize hz : min (n - 64 * w.val) 64 = z at ul
    have z64 : z ≤ 64 := by omega
    have nx : T + 2 ^ t * (y % 2 ^ (64 * (w.val + 1))) = T + 2 ^ t * (y % 2 ^ (64 * w.val)) + 2 ^ (t + 64 * w.val) * u.val := by
      rw [word_next, ← eu, pow_add]; ring
    have mn : t + min n (64 * (w.val + 1)) = t + 64 * w.val + z := by omega
    rw [nx, mn]
    generalize T + 2 ^ t * (y % 2 ^ (64 * w.val)) = A at *
    generalize t + 64 * w.val = τ at *
    have ht : τ = 64 * (τ / 64) + bits.val := by omega
    have b64 : bits.val < 64 := by omega
    have hl : held.val < 2 ^ bits.val := by
      rw [p4, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show bits.val + 64 * (τ / 64) = τ by omega]; exact p1
    have u64 : u.val < 2 ^ 64 := MoulinUnaided.Ring.lt64 u
    have pt : 2 ^ τ = 2 ^ (64 * (τ / 64)) * 2 ^ bits.val := by rw [← pow_add, ← ht]
    have sh : u.val * 2 ^ bits.val < 2 ^ 128 := by
      calc u.val * 2 ^ bits.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' u64 (Nat.pow_lt_pow_right (by norm_num) b64)
        _ = 2 ^ 128 := by norm_num
    step as ⟨m, hm⟩
    have em : m.val = u.val * 2 ^ bits.val := by
      rw [hm, Nat.shiftLeft_eq, show (UScalar.cast .U128 u).val = u.val by simp, GlazeLasting.Arith.Own.size128, Nat.mod_eq_of_lt sh]
    have eh : (held ||| m).val = (A + 2 ^ τ * u.val) / 2 ^ (64 * (τ / 64)) := by
      rw [UScalar.val_or, em, Nat.or_comm, mul_comm, ← Nat.two_pow_add_eq_or_of_lt hl, p4]
      rw [pt, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), add_comm]
    have top : A + 2 ^ τ * u.val < 2 ^ (τ + z) := by rw [pow_add]; nlinarith [show 0 < 2 ^ τ by positivity]
    have keep : le (8 * (τ / 64)) (A + 2 ^ τ * u.val) = le (8 * (τ / 64)) A := le_congr _ (by
      rw [pow8, show 8 * (8 * (τ / 64)) = 64 * (τ / 64) by omega]
      rw [pt, mul_assoc, Nat.add_mul_mod_self_left])
    refine spec_bind (width_spec B w hw) fun d hd => ?_
    rw [hz] at hd
    step as ⟨b1, h1⟩
    have lo : out.val.length = o.length + 8 * (τ / 64) := by simpa using congrArg List.length p3
    split
    · next c1 =>
      have c1 : 64 ≤ b1.val := c1
      have q : (τ + z) / 64 = τ / 64 + 1 := by omega
      step as ⟨o1, e1⟩
      step as ⟨h2, e2⟩
      step as ⟨b2, e3⟩
      refine .inl ⟨_, rfl, top, by show b2.val = _; omega, ?_, ?_⟩
      · dsimp only
        rw [e1, bytes_append, p3, Array.val_to_slice, u64_to_le, q, Nat.mul_succ, le_add, keep, List.append_assoc, pow8, show 8 * (8 * (τ / 64)) = 64 * (τ / 64) by omega, ← eh]
        exact congrArg (fun z => o ++ (le (8 * (τ / 64)) A ++ z)) (le_congr _ (by rw [UScalar.cast_val_eq, pow8]; exact Nat.mod_mod _ _))
      · dsimp only
        rw [e2, Nat.shiftRight_eq_div_pow, eh, Nat.div_div_eq_div_mul, ← pow_add, q, Nat.mul_succ]
    · next c1 =>
      have c1 : b1.val < 64 := Nat.lt_of_not_le c1
      have q : (τ + z) / 64 = τ / 64 := by omega
      exact (spec_ok _).2 (.inl ⟨_, rfl, top, by show b1.val = _; omega, by rw [q, keep]; exact p3, by rw [q]; exact eh⟩)
  · rintro it it' ⟨out, held, bits⟩ e h
    simp only [samples.pack_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have m : max (0#u32).val c.val = (n + 63) / 64 := by simp [hc]
    rw [m, min_eq_left (by omega), Nat.mod_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact h
theorem hold_get {x v} (h : Hold x v) (i : ℕ) (h1 : i < x.length) (h2 : i < v.length) : big x[i] = (v[i] : ℕ) := by
  have := congrArg (·[i]?) h
  simpa only [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.map_some, Option.some.injEq] using this
theorem pack_spec (w : Glaze.Words64) (B : Bits I n) (x : Slice _) (out : alloc.vec.Vec U8) (v) (hx : Hold x.val v) (lt : ∀ y ∈ v, y < 2 ^ n) (lx : x.length < 2 ^ 32)
    (lo : out.length < 2 ^ 40) : samples.pack I x out ⦃ r => bytes r.val = bytes out.val ++ samples n v ⦄ := by
  have big' := w.max; have := B.1; have := B.2.1
  have lv : x.val.length = v.length := by simpa using congrArg List.length hx
  have nv : n * v.length ≤ 176 * 2 ^ 32 := Nat.mul_le_mul B.2.1 (by rw [← lv]; exact lx.le)
  unfold samples.pack
  refine spec_bind (size_spec w B _ (by simpa using lx)) fun m hm => ?_
  have hm : m.val = (n * v.length + 7) / 8 := by simpa [lv] using hm
  step as ⟨o, ho⟩
  subst ho
  refine spec_bind (Pₘ := Put (bytes o.val) (Nat.ofDigits (2 ^ n) v) (n * v.length)) ?_ ?_
  · unfold samples.pack_loop0
    refine index_loop _ (fun j r => Put (bytes o.val) (Nat.ofDigits (2 ^ n) (v.take j)) (n * j) r) _ _ _ _ (by simp) (by simp [Put, le]) ?_ ?_
    · rintro i it it' ⟨q, held, bits⟩ hi e h
      have hi : i.val < v.length := by simpa [lv] using hi
      simp only [samples.pack_loop0.body, e, bind_tc_ok]
      refine count_spec B _ _ fun c hc => ?_
      have hy : big (x.val[i.val]'(lv ▸ hi)) = (v[i.val] : ℕ) := hold_get hx i.val (lv ▸ hi) hi
      have : n * i.val + n ≤ n * v.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      refine spec_bind (put_word B x i (by simpa [lv] using hi) hy (lt _ (List.getElem_mem hi)) _ _ _ (by simp at lo ⊢; omega) c hc (q, held, bits) h) ?_
      rintro ⟨q1, h1, b1⟩ p
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [List.take_succ_eq_append_getElem hi, Nat.ofDigits_append, Nat.ofDigits_singleton, List.length_take, min_eq_left hi.le, ← pow_mul, Nat.mul_succ]
    · rintro it it' ⟨q, held, bits⟩ e h
      simp only [samples.pack_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simpa [lv] using h
  · rintro ⟨q, held, bits⟩ ⟨p1, p2, p3, p4⟩
    dsimp only at p2 p3 p4
    simp only [lift, bind_tc_ok]
    have lq : q.val.length = o.val.length + 8 * (n * v.length / 64) := by simpa using congrArg List.length p3
    step as ⟨c, hc⟩
    have cc : (UScalar.cast .Usize c).val = (bits.val + 7) / 8 := by simp [hc]
    step as ⟨s, hs, hs'⟩
    step as ⟨r, hr⟩
    rw [hr, bytes_append, p3, hs, samples, show (n * v.length + 7) / 8 = 8 * (n * v.length / 64) + (bits.val + 7) / 8 by omega, le_add, List.append_assoc]
    congr 2
    simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes_take, Array.val_to_slice, GlazeLasting.Arith.Own.u128_to_le, cc]
    rw [show 16 = (bits.val + 7) / 8 + (16 - (bits.val + 7) / 8) by omega, le_add, List.take_left' (le_length ..), p4, pow8, show 8 * (8 * (n * v.length / 64)) = 64 * (n * v.length / 64) by omega]

end Refine.GlazeSamples.Packed.Own
