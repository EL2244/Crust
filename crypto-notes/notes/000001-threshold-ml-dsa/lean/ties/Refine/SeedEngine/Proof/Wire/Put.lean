import Refine.SeedEngine.Statement.Bytes
import Refine.SeedEngine.Proof.Fields
import Refine.Mldsa.Proof.Scalar
/-! # Writers of byte forms -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

namespace Put
theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
theorem le_add (m n k : ℕ) : le (m + n) k = le m k ++ le n (k / 256 ^ m) := by
  simp only [le, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, pow_add, Nat.div_div_eq_div_mul]
theorem le_congr {n a b : ℕ} (h : ∀ i < n, a / 256 ^ i % 256 = b / 256 ^ i % 256) : le n a = le n b :=
  List.map_congr_left fun i hi => Fin.ext (h i (List.mem_range.1 hi))
theorem le_high (m a c : ℕ) : le m (a + 256 ^ m * c) = le m a := by
  refine le_congr fun i hi => ?_
  obtain ⟨d, rfl⟩ : ∃ d, m = i + (d + 1) := ⟨m - i - 1, by omega⟩
  rw [pow_add, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), pow_succ', mul_assoc, Nat.add_mul_mod_self_left]
theorem wide_byte (l : List U64) (j : ℕ) : wide l / 256 ^ j % 256 = (l[j / 8]!).val / 256 ^ (j % 8) % 256 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, ← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · have := bit_eq l (i + 8 * j)
    rw [bit, show (i + 8 * j) / 64 = j / 8 by omega, show (i + 8 * j) % 64 = i + 8 * (j % 8) by omega] at this
    rw [this]
  · simp [hi]
theorem le_push (m k : ℕ) (x : U8) (h : x.val = k / 256 ^ m % 256) : le (m + 1) k = le m k ++ [byte x] := by
  rw [le_add]; congr 1
  simp only [le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one, List.cons.injEq, and_true]
  exact Fin.ext h.symm
theorem low_byte (x : U64) : (UScalar.cast .U8 x).val = x.val % 256 := by rw [UScalar.cast_val_eq]; rfl

/-- The bytes after base are the m low bytes of n, held is the rest, and m bytes with left bits make T bits. -/
def Pending (base : Common.Bytes) (n T : ℕ) (s : alloc.vec.Vec U8 × U64 × Usize) : Prop :=
  ∃ m, bytes s.1.val = base ++ le m n ∧ s.2.1.val = n / 256 ^ m ∧ 8 * m + s.2.2.val = T

theorem flush_spec (W : Words64) {base n T} (out : alloc.vec.Vec U8) (held : U64) (left : Usize) (hb : base.length + T / 8 < 2 ^ 63)
    (h : Pending base n T (out, held, left)) :
    wire.put_values_loop0_loop0 out held left ⦃ r => Pending base n T r ∧ r.2.2.val < 8 ⦄ := by
  have M := usize_max W
  unfold wire.put_values_loop0_loop0
  refine loop.spec_decr_nat (fun s => s.2.2.val) (Pending base n T) _ _ _ ?_ h
  rintro ⟨o, x, k⟩ ⟨m, h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have hl : o.val.length = base.length + m := by simpa using congrArg List.length h1
  simp only [wire.put_values_loop0_loop0.body]
  split
  · rename_i c
    have c : 8 ≤ k.val := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨o1, ho⟩
    step as ⟨x1, hx⟩
    step as ⟨k1, hk⟩
    refine ⟨⟨m + 1, ?_, ?_, by dsimp only; omega⟩, by omega⟩
    · dsimp only
      rw [ho, bytes_append, h1, le_push m n i (by rw [hi, low_byte, h2]), List.append_assoc]; rfl
    · dsimp only
      rw [hx, h2, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ 256]
  · rename_i c
    have c : k.val < 8 := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨⟨m, h1, h2, h3⟩, c⟩

theorem ofDigits_lt {w : ℕ} {l : List ℕ} (h : ∀ x ∈ l, x < 2 ^ w) : Nat.ofDigits (2 ^ w) l < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have a := h x (by simp)
    have b := ih fun y hy => h y (by simp [hy])
    rw [Nat.ofDigits_cons, List.length_cons, mul_add, pow_add, mul_one]; nlinarith

theorem values_spec (W : Words64) (out : alloc.vec.Vec U8) (values : Slice U32) (bits : Usize) (ho : out.val.length < 2 ^ 62)
    (h : values.val.length < 2 ^ 56) (hb : bits.val ≤ 32) (hv : ∀ x ∈ values.val, x.val < 2 ^ bits.val) :
    wire.put_values out values bits ⦃ r => bytes r.val = bytes out.val ++ pack bits.val (nats values.val) ⦄ := by
  have M := usize_max W
  have hn : ∀ k, ∀ x ∈ (nats values.val).take k, x < 2 ^ bits.val := fun k x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hx); exact hv y hy
  have hT : ∀ k ≤ values.val.length, bits.val * k ≤ 32 * 2 ^ 56 := fun k hk => Nat.mul_le_mul hb (by omega)
  unfold wire.put_values
  apply WP.spec_bind (Pₘ := fun r => Pending (bytes out.val) (Nat.ofDigits (2 ^ bits.val) (nats values.val))
    (bits.val * values.val.length) r ∧ r.2.2.val < 8)
  · unfold wire.put_values_loop0
    refine index_loop _ (fun k r => Pending (bytes out.val) (Nat.ofDigits (2 ^ bits.val) ((nats values.val).take k)) (bits.val * k) r ∧
      r.2.2.val < 8) _ _ _ _ (by simp) ⟨⟨0, by simp [le], by simp, by simp⟩, by simp⟩ ?_ ?_
    · rintro i it it' ⟨o, x, k⟩ hi e ⟨⟨m, h1, h2, h3⟩, h4⟩
      dsimp only at h1 h2 h3 h4
      have hi : i.val < values.val.length := by simpa using hi
      simp only [wire.put_values_loop0.body, e, bind_tc_ok]
      step as ⟨v, hv1⟩
      step as ⟨v2, hv2⟩
      step as ⟨v3, hv3⟩
      step as ⟨x1, hx1⟩
      step as ⟨k1, hk1⟩
      have a1 : v.val < 2 ^ bits.val := hv v (by rw [hv1]; exact List.getElem_mem _)
      have a2 : v.val < 2 ^ 32 := v.hBounds
      have a3 : 2 ^ k.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) h4.le
      have a4 : v3.val = v.val * 2 ^ k.val := by
        have : v2.val = v.val := by rw [hv2]; simp
        rw [hv3, this, Nat.shiftLeft_eq]
        refine Nat.mod_eq_of_lt (lt_of_lt_of_le (show _ < 2 ^ 32 * 2 ^ 8 by nlinarith [Nat.two_pow_pos k.val]) ?_)
        simp [U64.size, U64.numBits]
      have a5 := ofDigits_lt (hn i.val)
      rw [List.length_take, nats_length, min_eq_left hi.le, ← h3, pow_add, pow_mul] at a5
      have a6 : x.val < 2 ^ k.val := by rw [h2]; exact Nat.div_lt_of_lt_mul a5
      have a7 : x1.val = x.val + v.val * 2 ^ k.val := hx1.trans (Scalar.or_high a6 a4)
      have a8 : Nat.ofDigits (2 ^ bits.val) ((nats values.val).take (i.val + 1)) =
          Nat.ofDigits (2 ^ bits.val) ((nats values.val).take i.val) + 256 ^ m * (v.val * 2 ^ k.val) := by
        rw [List.take_add_one, Nat.ofDigits_append, List.length_take, nats_length, min_eq_left hi.le, ← pow_mul, ← h3, pow_add, pow_mul,
          show (nats values.val)[i.val]? = some v.val by simp [nats, hv1, hi]]
        simp only [Option.toList_some, Nat.ofDigits_singleton]; ring
      have := hT (i.val + 1) hi
      step with flush_spec W (base := bytes out.val) (n := Nat.ofDigits (2 ^ bits.val) ((nats values.val).take (i.val + 1)))
        (T := bits.val * (i.val + 1)) o x1 k1 (by rw [bytes_length]; omega)
        ⟨m, by rw [h1, a8, le_high], by rw [a8, Nat.add_mul_div_left _ _ (by positivity), a7, h2], by
          dsimp only; rw [hk1, mul_add]; omega⟩ as ⟨r, y, z, hr1, hr2⟩
      exact ⟨_, rfl, hr1, hr2⟩
    · rintro it it' ⟨o, x, k⟩ e hs
      simp only [wire.put_values_loop0.body, e, bind_tc_ok]
      refine ⟨_, rfl, ?_⟩
      rwa [List.take_of_length_le (by simp), Slice.len_val] at hs
  · rintro ⟨o, x, k⟩ ⟨⟨m, h1, h2, h3⟩, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    have hl : o.val.length = out.val.length + m := by simpa using congrArg List.length h1
    have := hT _ le_rfl
    rw [pack, nats_length, mul_comm values.val.length, ← h3]
    change (if _ then _ else _) ⦃ _ ⦄
    split
    · rename_i c
      have c : 0 < k.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨o1, ho⟩
      rw [ho, bytes_append, h1, show (8 * m + k.val + 7) / 8 = m + 1 by omega, le_push m _ i (by rw [hi, low_byte, h2]), List.append_assoc]; rfl
    · rename_i c
      have c : k.val = 0 := by scalar_tac
      rw [WP.spec_ok, h1, show (8 * m + k.val + 7) / 8 = m by omega]
end Put
open Put

variable (W : Words64)
include W
@[step] theorem put_bits_spec (out : alloc.vec.Vec U8) (words : Slice U64) (count : Usize) (ho : out.val.length < 2 ^ 60)
    (h : count.val ≤ 64 * words.val.length) (hc : count.val < 2 ^ 60) :
    wire.put_bits out words count ⦃ r => bytes r.val = bytes out.val ++ le ((count.val + 7) / 8) (wide words.val) ⦄ := by
  have M := usize_max W
  unfold wire.put_bits
  step as ⟨n, hn⟩
  apply WP.spec_bind (Pₘ := fun r => bytes r.val = bytes out.val ++ le (8 * n.val) (wide words.val))
  · unfold wire.put_bits_loop0
    refine index_loop _ (fun k r => bytes r.val = bytes out.val ++ le (8 * k) (wide words.val)) _ _ _ _ (by simp) (by simp [le]) ?_ ?_
    · intro i it it' s hi e hs
      have hl : s.val.length = out.val.length + 8 * i.val := by simpa using congrArg List.length hs
      simp only [wire.put_bits_loop0.body, e, bind_tc_ok]
      step as ⟨x, hx⟩
      simp only [lift, bind_tc_ok]
      have hb : bytes (core.num.U64.to_le_bytes x).to_slice.val = le 8 x.val := by rw [to_slice_val, u64_to_le]
      have : (core.num.U64.to_le_bytes x).to_slice.val.length = 8 := by simp
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, bytes_append, hs, hb, mul_add, le_add, List.append_assoc]
      congr 2
      refine le_congr fun j hj => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_add, wide_byte, show (8 * i.val + j) / 8 = i.val by omega, show (8 * i.val + j) % 8 = j by omega, hx]
      simp_lists
    · intro it it' s e hs
      simp [wire.put_bits_loop0.body, e, hs]
  · intro o1 h1
    step as ⟨n1, hn1⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    unfold wire.put_bits_loop1
    refine index_loop _ (fun k r => bytes r.val = bytes out.val ++ le k (wide words.val)) _ _ _ _ (by omega) (by rw [h1, ha, hn1, hn]) ?_ ?_
    · intro i it it' s hi e hs
      have hl : s.val.length = out.val.length + i.val := by simpa using congrArg List.length hs
      simp only [wire.put_bits_loop1.body, e, bind_tc_ok]
      step as ⟨i1, h1⟩
      step as ⟨x, hx⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨o, ho⟩
      refine ⟨_, rfl, ?_⟩
      rw [ho, bytes_append, hs, le_push i.val _ i6, List.append_assoc]; · rfl
      rw [h6, low_byte, h5, wide_byte, h4, h3, Nat.shiftRight_eq_div_pow, pow_mul, hx, ← h1, getElem!_pos words.val _ (by omega)]
      rfl
    · intro it it' s e hs
      simp [wire.put_bits_loop1.body, e, hs, hb]
@[step] theorem put_values_spec (out : alloc.vec.Vec U8) (values : Slice U32) (bits : Usize) (ho : out.val.length < 2 ^ 60)
    (h : values.val.length < 2 ^ 56) (hb : bits.val ≤ 32) (hv : ∀ x ∈ values.val, x.val < 2 ^ bits.val) :
    wire.put_values out values bits ⦃ r => bytes r.val = bytes out.val ++ pack bits.val (nats values.val) ⦄ :=
  values_spec W out values bits (by omega) h hb hv
@[step] theorem put_f_spec (out : alloc.vec.Vec U8) (x : fq.F) (ho : out.val.length < 2 ^ 60) (h : Red x.val) :
    wire.put_f out x ⦃ r => bytes r.val = bytes out.val ++ fBytes (elF x) ⦄ := by
  unfold wire.put_f
  simp only [lift, bind_tc_ok]
  rw [fBytes, fCoeffs_elF x h, ← to_slice_val]
  exact values_spec W out _ 23#usize (by omega) (by simp) (by simp) fun y hy =>
    lt_trans (h y (by simpa using hy)) (by show _ < 2 ^ 23; norm_num)
@[step] theorem put_ring_spec (out : alloc.vec.Vec U8) (values : Slice U32) (whole : Bool) (ho : out.val.length < 2 ^ 60)
    (h : values.val.length < 2 ^ 56) (hv : Red values.val) :
    wire.put_ring out values whole ⦃ r => bytes r.val = bytes out.val ++ packRing whole (nats values.val) ⦄ := by
  have M := usize_max W
  have D : fq.DEGREE.val = 11 := by simp [fq.DEGREE]
  have small : ∀ y ∈ values.val, y.val < 2 ^ (23#usize).val := fun y hy => lt_trans (hv y hy) (by show _ < 2 ^ 23; norm_num)
  unfold wire.put_ring packRing
  split
  · step as ⟨n, hn⟩
    rw [D, Slice.len_val] at hn
    unfold wire.put_ring_loop
    refine index_loop _ (fun k r => r.val.length = out.val.length + 32 * k ∧ bytes r.val = bytes out.val ++
      (List.range k).flatMap fun i => pack 23 (((nats values.val).drop (11 * i)).take 11)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e ⟨hl, hs⟩
      have hn' : n.val = values.val.length / 11 := hn
      simp only [wire.put_ring_loop.body, e, bind_tc_ok]
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      rw [D] at h1 h3
      step as ⟨t, ht, ht'⟩
      have et : t.val = (values.val.drop (11 * i.val)).take 11 := by
        rw [ht, List.slice, h1, h3, h2, show 11 * (i.val + 1) - 11 * i.val = 11 by omega]
      have lt : t.val.length = 11 := by rw [et, List.length_take, List.length_drop]; omega
      step with values_spec W s t 23#usize (by omega) (by omega) (by simp) (fun y hy => small y (by
        rw [et] at hy; exact List.mem_of_mem_drop (List.mem_of_mem_take hy))) as ⟨o, ho⟩
      refine ⟨_, rfl, ?_, ?_⟩
      · have := congrArg List.length ho
        simp [pack, lt] at this; omega
      · rw [ho, hs, List.range_succ, List.flatMap_append, List.append_assoc, et]
        simp [nats, List.map_take, List.map_drop]
    · rintro it it' s e ⟨-, hs⟩
      simp [wire.put_ring_loop.body, e, hs, hn]
  · exact values_spec W out values 23#usize (by omega) h (by simp) small
omit W
theorem puts : Puts := fun W out ho => ⟨fun w c h hc => put_bits_spec W out w c ho h hc, fun v b h hb hv => put_values_spec W out v b ho h hb hv,
  fun x h => put_f_spec W out x ho h, fun v w h hv => put_ring_spec W out v w ho h hv⟩

end Refine.SeedEngine.Proof
