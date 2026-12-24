import Refine.GyreHelped.Proof.Base
import Refine.GyreHelped.Proof.Digits
/-! # Messages -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

/-- The reader `r` has the bytes `rest` before it. -/
def At (r : wire.Reader) (rest : Bytes) : Prop :=
  r.bytes.val.length < 2 ^ 40 ∧ r.at.val ≤ r.bytes.val.length ∧ bytes (r.bytes.val.drop r.at.val) = rest
/-- A read gives a value `a` whose meaning `x` has its encoding at the head of `rest`, or refuses since no such `x` exists. -/
def Reads {α β : Type} (R : α → β → Prop) (ok : β → Prop) (enc : β → Bytes) (rest : Bytes) :
    core.result.Result α Abort → wire.Reader → Prop
  | .Ok a, r => ∃ x rest', R a x ∧ ok x ∧ rest = enc x ++ rest' ∧ At r rest'
  | .Err e, _ => e = .Malformed ∧ ∀ x rest', ok x → rest ≠ enc x ++ rest'

theorem branch_Ok {T E : Type} (v : T) : core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
    ok (.Continue v) := rfl
theorem branch_Err {T E : Type} (e : E) : core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) =
    ok (.Break (.Err e)) := rfl
theorem residual_Err (T : Type) {E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E) (.Err e) =
      ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

/-- The number whose digits of 23 bits are the values. -/
def packed (v : List Fq) : ℕ := Nat.ofDigits (2 ^ 23) (v.map ZMod.val)
theorem val_lt_23 (v : List Fq) : ∀ x ∈ v.map ZMod.val, x < 2 ^ 23 := by
  simp only [List.mem_map]
  rintro _ ⟨x, -, rfl⟩
  have := ZMod.val_lt x
  unfold q at this; omega
theorem packed_lt (v : List Fq) : packed v < 2 ^ (23 * v.length) := by
  have := ofDigits_lt (val_lt_23 v)
  rwa [List.length_map, ← pow_mul] at this
theorem packed_lt' (v : List Fq) : packed v < 256 ^ ((23 * v.length + 7) / 8) :=
  (packed_lt v).trans_le (by rw [show 256 = 2 ^ 8 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
theorem packed_digit (v : List Fq) {k : ℕ} (hk : k < v.length) : packed v / 2 ^ (23 * k) % 2 ^ 23 = v[k].val := by
  have := digit_ofDigits (val_lt_23 v) (k := k) (by simpa using hk)
  rwa [← pow_mul, List.getElem_map] at this
theorem packed_inj {x y : List Fq} (hl : x.length = y.length) (h : packed x = packed y) : x = y :=
  List.ext_getElem hl fun i h1 h2 => ZMod.val_injective q (by rw [← packed_digit x h1, ← packed_digit y h2, h])
theorem wire_eq (v : List Fq) : wire v = le 4 v.length ++ le ((23 * v.length + 7) / 8) (packed v) := rfl

theorem wire_length (v : List Fq) : (wire v).length = 4 + (23 * v.length + 7) / 8 := by
  simp [wire]
theorem le4_append_inj {m n : ℕ} {a b : Bytes} (hm : m < 2 ^ 32) (hn : n < 2 ^ 32) (h : le 4 m ++ a = le 4 n ++ b) :
    m = n ∧ a = b := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨le_inj hm hn h1, h2⟩
theorem wire_append_inj {x y : List Fq} {a b : Bytes} (hx : Small x) (hy : Small y) (h : wire x ++ a = wire y ++ b) :
    x = y ∧ a = b := by
  rw [wire_eq, wire_eq, List.append_assoc, List.append_assoc] at h
  obtain ⟨hl, h⟩ := le4_append_inj hx hy h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hl])
  rw [← hl] at h1
  exact ⟨packed_inj hl (le_inj (packed_lt' x) (hl ▸ packed_lt' y) h1), h2⟩

/-- One more byte at the top of the bits held. -/
theorem take_byte {x : Bytes} {a m : ℕ} {acc z : U64} {u : U8} {s : I32} (hm : m < x.length) (hu : u.val = x[m].val) (ha : a ≤ 8 * m)
    (hs : s.val = (8 * m - a : ℕ)) (hb : 8 * m - a < 32) (hacc : acc.val = window (number x) a (8 * m))
    (hz : z.val = (UScalar.cast .U64 u).val <<< s.val.toNat % U64.size) : (acc ||| z).val = window (number x) a (8 * (m + 1)) := by
  have h1 : u.val < 2 ^ 8 := by scalar_tac
  have h2 : 2 ^ (8 * m - a) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) hb.le
  have e : (UScalar.cast .U64 u).val = u.val := by simp
  rw [e, hs, Int.toNat_natCast, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]; nlinarith)] at hz
  rw [UScalar.val_or, hz, hacc, or_shift (window_lt _ ha), mul_add, window_grow _ _ ha, byte_number x hm, hu]

theorem unpack_spec (b : Slice U8) (n : Usize) (h : b.val.length = (23 * n.val + 7) / 8) : wire.unpack b n ⦃ r => match r with
    | .Ok v => ∃ x : List Fq, x.length = n.val ∧ Holds v.val x ∧ bytes b.val = le b.val.length (packed x)
    | .Err e => e = .Malformed ∧ ∀ x : List Fq, x.length = n.val → bytes b.val ≠ le b.val.length (packed x) ⦄ := by
  set T := number (bytes b.val) with hT
  have cell (i : ℕ) (hi : i < b.val.length) : b.val[i]!.val = ((bytes b.val)[i]'(by simpa using hi)).val := by
    simp [bytes, getElem!_pos b.val i hi]
  unfold wire.unpack wire.unpack_loop
  refine WP.spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × U64 × I32 × Usize × Bool) =>
      nats s.1.val = (List.range k).map (fun i => T / (2 ^ 23) ^ i % 2 ^ 23) ∧ 23 * k ≤ 8 * s.2.2.2.1.val ∧
      8 * s.2.2.2.1.val < 23 * k + 8 ∧ s.2.2.1.val = (8 * s.2.2.2.1.val - 23 * k : ℕ) ∧
      s.2.1.val = window T (23 * k) (8 * s.2.2.2.1.val) ∧ (s.2.2.2.2 = true ↔ ∀ a ∈ s.1.val, a.val < q))
    (fun s : alloc.vec.Vec U32 × U64 × Bool => nats s.1.val = (List.range n.val).map (fun i => T / (2 ^ 23) ^ i % 2 ^ 23) ∧
      s.2.1.val = T / 2 ^ (23 * n.val) ∧ (s.2.2 = true ↔ ∀ a ∈ s.1.val, a.val < q)) _ _ _ (by simp)
    (by simp [nats, window, Nat.mod_one]) ?_ ?_) ?_
  · rintro k it it' ⟨out, acc, bits, p, good⟩ hk e ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    have hl : out.val.length = k.val := by simpa using congrArg List.length h1
    simp only [wire.unpack_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with slice_get as ⟨u, hu⟩
    step as ⟨z, hz, _⟩
    have a1 := take_byte (x := bytes b.val) (by simp; omega) (hu ▸ cell _ (by omega)) h2 h4 (by omega) h5 hz
    step as ⟨p1, hp1⟩
    step with slice_get as ⟨u1, hu1⟩
    step as ⟨s1, hs1⟩
    step as ⟨z1, hz1, _⟩
    have a2 := take_byte (x := bytes b.val) (m := p.val + 1) (s := s1) (by simp; omega) (by rw [hu1, hp1]; exact cell _ (by omega)) (by omega)
      (by omega) (by omega) a1 hz1
    step as ⟨p2, hp2⟩
    step as ⟨s2, hs2⟩
    refine WP.spec_bind (Pₘ := fun s : U64 × I32 × Usize => 23 * (k.val + 1) ≤ 8 * s.2.2.val ∧ 8 * s.2.2.val < 23 * (k.val + 1) + 8 ∧
      s.2.1.val = (8 * s.2.2.val - 23 * k.val : ℕ) ∧ s.1.val = window T (23 * k.val) (8 * s.2.2.val)) ?_ ?_
    · split
      · step with slice_get as ⟨u2, hu2⟩
        step as ⟨z2, hz2, _⟩
        have a3 := take_byte (x := bytes b.val) (m := p.val + 1 + 1) (s := s2) (by simp; scalar_tac)
          (by rw [hu2, hp2]; exact cell _ (by scalar_tac)) (by omega) (by omega) (by omega) a2 hz2
        step as ⟨p3, hp3⟩
        step as ⟨s3, hs3⟩
        exact ⟨by omega, by scalar_tac, by omega, by rw [a3, hp3, hp2]⟩
      · exact (WP.spec_ok _).2 ⟨by scalar_tac, by dsimp only; omega, by dsimp only; omega, by rw [a2, hp2]⟩
    rintro ⟨acc3, s3, p3⟩ ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [Std.uncurry_apply_pair]
    have v : (UScalar.cast .U32 (acc3 &&& 8388607#u64)).val = T / (2 ^ 23) ^ k.val % 2 ^ 23 := by
      rw [UScalar.cast_val_eq, UScalar.val_and, show (8388607#u64 : U64).val = 2 ^ 23 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        g4, window_low _ (by omega), ← pow_mul]
      exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by norm_num)).trans (by norm_num))
    generalize UScalar.cast .U32 (acc3 &&& 8388607#u64) = w at v
    step as ⟨acc4, h7, _⟩
    step as ⟨s4, h8⟩
    have hQ : mldsa.ring.Q.val = q := Mldsa.Q_val
    refine WP.spec_bind (Pₘ := fun g : Bool => g = true ↔ good = true ∧ w.val < q) ?_ fun g hg => ?_
    · split
      · simp; scalar_tac
      · simp; scalar_tac
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_, g1, g2, by dsimp only; omega, ?_, ?_⟩
    · rw [ho, nats_append, h1, List.range_succ, List.map_append, List.map_singleton, ← v]; rfl
    · rw [h7, Nat.shiftRight_eq_div_pow, g4, window_high, mul_add]
    · simp only [ho, hg, h6, List.forall_mem_append, List.forall_mem_singleton]
  · rintro it it' ⟨out, acc, bits, p, good⟩ e ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6
    simp only [wire.unpack_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, h1, ?_, h6⟩
    have := number_lt (bytes b.val)
    rw [bytes_length, show 256 = 2 ^ 8 from rfl, ← pow_mul] at this
    rw [h5, window, show p.val = b.val.length by omega, Nat.mod_eq_of_lt this]
  rintro ⟨out, acc, good⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  have back (x : List Fq) (hx : x.length = n.val) (e : bytes b.val = le b.val.length (packed x)) : T = packed x := by
    rw [hT, e, number_le, h, ← hx, Nat.mod_eq_of_lt (packed_lt' x)]
  simp only [Std.uncurry_apply_pair]
  split
  · refine ⟨rfl, fun x hx e => ?_⟩
    rw [back x hx e, ← hx, Nat.div_eq_of_lt (packed_lt x)] at h2
    scalar_tac
  · have small : T < 2 ^ (23 * n.val) := (Nat.div_eq_zero_iff_lt (by positivity)).1 (by rw [← h2]; scalar_tac)
    split
    · have hv := exists_holds (h3.1 ‹_›)
      refine ⟨_, by simpa using congrArg List.length h1, hv, ?_⟩
      rw [packed, ← hv, h1, ofDigits_digits, ← pow_mul, Nat.mod_eq_of_lt small, ← bytes_length, le_number]
    · refine ⟨rfl, fun x hx e => ‹¬ _› (h3.2 fun a ha => ?_)⟩
      have : a.val ∈ nats out.val := List.mem_map_of_mem ha
      rw [h1, back x hx e] at this
      obtain ⟨i, hi, e⟩ := List.mem_map.1 this
      rw [← e, ← pow_mul, packed_digit x (hx ▸ List.mem_range.1 hi)]
      exact ZMod.val_lt _

variable [Wide]
theorem bytes_spec' {rest} (r : wire.Reader) (n : Usize) (h : At r rest) (hn : n.val < 2 ^ 40) : wire.Reader.impl.bytes r n ⦃ x r' =>
    match x with
    | .Ok s => bytes s.val = rest.take n.val ∧ n.val ≤ rest.length ∧ At r' (rest.drop n.val)
    | .Err e => e = .Malformed ∧ rest.length < n.val ⦄ := by
  obtain ⟨h1, h2, rfl⟩ := h
  have := Wide.max
  unfold wire.Reader.impl.bytes
  step as ⟨i, hi⟩
  split
  · exact ⟨rfl, by simp; scalar_tac⟩
  · step as ⟨j, hj⟩
    step as ⟨s, hs, _⟩
    step as ⟨k, hk⟩
    refine ⟨?_, by simp; scalar_tac, h1, by scalar_tac, ?_⟩
    · rw [hs, ← bytes_take, List.slice, hj, Nat.add_sub_cancel_left]
    · rw [← bytes_drop, List.drop_drop, hk]
theorem number_spec' {rest} (r : wire.Reader) (limit : Usize) (h : At r rest) : r.number limit ⦃ x r' => r'.bytes = r.bytes ∧
    Reads (·.val = ·) (fun n => n ≤ limit.val ∧ n < 2 ^ 32) (le 4) rest x r' ⦄ := by
  obtain ⟨h1, h2, rfl⟩ := h
  have := Wide.max
  unfold wire.Reader.number
  step as ⟨i, hi⟩
  split
  · refine ⟨rfl, rfl, fun n rest' _ e => ?_⟩
    have := congrArg List.length e
    simp at this; scalar_tac
  · step as ⟨s, back, hs, hb⟩
    step as ⟨j, hj⟩
    step as ⟨t, ht, ht'⟩
    step as ⟨s2, hs2⟩
    step as ⟨k, hk⟩
    simp only [Std.lift, bind_tc_ok]
    have e1 : (back s2).val = (r.bytes.val.drop r.at.val).take 4 := by
      rw [hb, hs2, Array.from_slice_val _ _ (by simp; scalar_tac), ht, List.slice, hj, Nat.add_sub_cancel_left]
    have e2 : (UScalar.cast .Usize (core.num.U32.from_le_bytes (back s2))).val = number (bytes (back s2).val) := by
      rw [← u32_from_le]; simp
    have e3 : bytes (r.bytes.val.drop r.at.val) = le 4 (number (bytes (back s2).val)) ++ bytes (r.bytes.val.drop k.val) := by
      have := le_number (bytes (back s2).val)
      rw [bytes_length, (back s2).property] at this
      rw [show le 4 _ = _ from this, e1, hk, ← bytes_append, ← List.drop_drop, List.take_append_drop]
    have e4 : number (bytes (back s2).val) < 2 ^ 32 := by rw [← u32_from_le]; scalar_tac
    split
    · refine ⟨rfl, rfl, fun n rest' hn e => ?_⟩
      have := (le4_append_inj e4 hn.2 (e3.symm.trans e)).1
      scalar_tac
    · exact ⟨rfl, _, _, e2, ⟨by scalar_tac, e4⟩, e3, h1, by scalar_tac, rfl⟩
theorem new_long (b : Slice U8) (h : b.val.length < 2 ^ 40) : wire.Reader.new b ⦃ r => At r (bytes b.val) ⦄ := by
  exact ⟨h, by simp, rfl⟩
@[step] theorem new_spec (b : Slice U8) (h : Small b.val) : wire.Reader.new b ⦃ r => At r (bytes b.val) ⦄ :=
  new_long b (lt_trans h (by norm_num))
theorem number_spec {rest} (r : wire.Reader) (limit : Usize) (h : At r rest) : r.number limit ⦃ x r' =>
    Reads (·.val = ·) (fun n => n ≤ limit.val ∧ n < 2 ^ 32) (le 4) rest x r' ⦄ := by
  exact WP.spec_mono (number_spec' r limit h) fun ⟨_, _⟩ h => h.2
theorem bytes_spec {rest} (r : wire.Reader) (n : Usize) (h : At r rest) (hn : n.val < 2 ^ 40) : wire.Reader.impl.bytes r n ⦃ x r' =>
    Reads (fun s y => bytes s.val = y) (·.length = n.val) id rest x r' ⦄ := by
  refine WP.spec_mono (bytes_spec' r n h hn) ?_
  rintro ⟨_ | _, r'⟩ h
  · exact ⟨_, _, h.1, by simpa using h.2.1, (List.take_append_drop _ _).symm, h.2.2⟩
  · refine ⟨h.1, fun x rest' hx e => ?_⟩
    have := congrArg List.length e
    have := h.2
    simp at *; omega
theorem digest_spec {rest} (r : wire.Reader) (h : At r rest) : r.digest ⦃ x r' =>
    Reads (fun s y => bytes s.val = y) (·.length = 64) id rest x r' ⦄ := by
  unfold wire.Reader.digest
  step with bytes_spec r 64#usize h (by simp) as ⟨x, r', hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (WP.spec_ok _).2 ⟨hx.1, hx.2⟩
  | Ok s =>
    obtain ⟨y, rest', e1, e2, e3, e4⟩ := hx
    have hl : s.val.length = 64 := by rw [← bytes_length, e1]; exact e2
    simp only [branch_Ok, bind_tc_ok]
    step as ⟨t, back, ht, hb⟩
    step as ⟨u, hu⟩
    exact ⟨y, rest', by beta_reduce; rw [hb, hu, Array.from_slice_val _ _ hl, e1], e2, e3, e4⟩
theorem short_spec {rest} (r : wire.Reader) (h : At r rest) : r.short ⦃ x r' =>
    Reads (fun s y => bytes s.val = y) (·.length = 32) id rest x r' ⦄ := by
  unfold wire.Reader.short
  step with bytes_spec r 32#usize h (by simp) as ⟨x, r', hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact (WP.spec_ok _).2 ⟨hx.1, hx.2⟩
  | Ok s =>
    obtain ⟨y, rest', e1, e2, e3, e4⟩ := hx
    have hl : s.val.length = 32 := by rw [← bytes_length, e1]; exact e2
    simp only [branch_Ok, bind_tc_ok]
    step as ⟨t, back, ht, hb⟩
    step as ⟨u, hu⟩
    exact ⟨y, rest', by beta_reduce; rw [hb, hu, Array.from_slice_val _ _ hl, e1], e2, e3, e4⟩
theorem values_spec {rest} (r : wire.Reader) (n : Usize) (h : At r rest) (hn : n.val < 2 ^ 32) : r.values n ⦃ x r' =>
    Reads (fun v y => Holds v.val y) (·.length = n.val) wire rest x r' ⦄ := by
  have := Wide.max
  unfold wire.Reader.values
  step with number_spec r n h as ⟨x, r1, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact ⟨hx.1, fun y rest' hy e => hx.2 y.length _ ⟨hy.le, hy ▸ hn⟩ (by rw [e, wire_eq, List.append_assoc])⟩
  | Ok m =>
    obtain ⟨_, rest1, rfl, ⟨-, e2⟩, rfl, e4⟩ := hx
    simp only [branch_Ok, bind_tc_ok]
    have cut (y : List Fq) (rest') (hy : y.length = n.val) (e : le 4 m.val ++ rest1 = wire y ++ rest') :
        m.val = n.val ∧ rest1 = le ((23 * n.val + 7) / 8) (packed y) ++ rest' := by
      rw [wire_eq, List.append_assoc, hy] at e
      exact le4_append_inj e2 hn e
    split
    · exact ⟨rfl, fun y rest' hy e => by have := (cut y rest' hy e).1; scalar_tac⟩
    · have hm : m.val = n.val := by scalar_tac
      step as ⟨i, hi⟩
      step as ⟨k, hk⟩
      have hk : k.val = (23 * n.val + 7) / 8 := by scalar_tac
      step with bytes_spec' r1 k e4 (by omega) as ⟨x, r2, hx⟩
      cases x with
      | Err e =>
        simp only [branch_Err, bind_tc_ok, residual_Err]
        refine ⟨hx.1, fun y rest' hy e => ?_⟩
        have := congrArg List.length (cut y rest' hy e).2
        have := hx.2
        simp at *; omega
      | Ok s =>
        obtain ⟨g1, g2, g3⟩ := hx
        have hs : s.val.length = (23 * n.val + 7) / 8 := by rw [← bytes_length, g1, List.length_take]; omega
        simp only [branch_Ok, bind_tc_ok]
        step with unpack_spec s n hs as ⟨v, hv⟩
        cases v with
        | Err e =>
          refine ⟨hv.1, fun y rest' hy e => hv.2 y hy ?_⟩
          rw [g1, (cut y rest' hy e).2, hs, hk, List.take_left' (by simp)]
        | Ok v =>
          obtain ⟨y, hy, e1, e2⟩ := hv
          refine ⟨y, _, e1, hy, ?_, g3⟩
          rw [wire_eq, List.append_assoc, hy, ← hs, ← e2, g1, List.take_append_drop, hm]
theorem list_spec {rest} (r : wire.Reader) (limit : Usize) (h : At r rest) (hn : limit.val < 2 ^ 32) : r.list limit ⦃ x r' =>
    Reads (fun v y => Holds v.val y) (·.length ≤ limit.val) wire rest x r' ⦄ := by
  unfold wire.Reader.list
  step with number_spec' r limit h as ⟨x, r1, hb, hx⟩
  cases x with
  | Err e =>
    simp only [branch_Err, bind_tc_ok, residual_Err]
    exact ⟨hx.1, fun y rest' hy e => hx.2 y.length _ ⟨hy, by omega⟩ (by rw [e, wire_eq, List.append_assoc])⟩
  | Ok m =>
    obtain ⟨_, rest1, rfl, ⟨e1, e2⟩, e3, -⟩ := hx
    simp only [branch_Ok, bind_tc_ok, hb]
    refine WP.spec_mono (values_spec r m h e2) ?_
    rintro ⟨_ | _, r'⟩ g
    · obtain ⟨y, rest', g1, g2, g3⟩ := g
      exact ⟨y, rest', g1, by omega, g3⟩
    · refine ⟨g.1, fun y rest' hy e => g.2 y rest' ?_ e⟩
      rw [e, wire_eq, List.append_assoc] at e3
      exact (le4_append_inj (by omega) e2 e3).1
theorem end_spec {rest} (r : wire.Reader) (h : At r rest) : r.end ⦃ x => x = if rest = [] then .Ok () else .Err .Malformed ⦄ := by
  obtain ⟨-, h2, rfl⟩ := h
  unfold wire.Reader.end
  have e : bytes (r.bytes.val.drop r.at.val) = [] ↔ r.bytes.val.length ≤ r.at.val := by
    rw [← List.length_eq_zero_iff]; simp; omega
  dsimp only
  split
  · rw [WP.spec_ok, if_pos (e.2 (by scalar_tac))]
  · rw [WP.spec_ok, if_neg (fun c => by have := e.1 c; scalar_tac)]

@[step] theorem writer_new_spec : wire.Writer.new ⦃ w => w.out.val = [] ⦄ := by
  exact (WP.spec_ok _).2 rfl
@[step] theorem put_number_spec (w : wire.Writer) (n : Usize) (h : w.out.val.length < 2 ^ 50) :
    w.number n ⦃ w' => bytes w'.out.val = bytes w.out.val ++ le 4 n.val ⦄ := by
  have := Wide.max
  unfold wire.Writer.number
  simp only [Std.lift, bind_tc_ok]
  step as ⟨v, hv⟩
  rw [hv, bytes_append, to_slice_val, u32_to_le, UScalar.cast_val_eq, ← le_mod 4 n.val]
  rfl
@[step] theorem put_bytes_spec (w : wire.Writer) (b : Slice U8) (h : w.out.val.length < 2 ^ 50) (hb : b.val.length < 2 ^ 50) :
    w.bytes b ⦃ w' => bytes w'.out.val = bytes w.out.val ++ bytes b.val ⦄ := by
  have := Wide.max
  unfold wire.Writer.bytes
  step as ⟨v, hv⟩
  rw [hv, bytes_append]
/-- The inner loop of `values` writes the whole bytes among the bits held. -/
theorem flush_spec {pre : Bytes} {T b m : ℕ} (w : wire.Writer) (acc : U64) (bits : I32) (hp : pre.length < 2 ^ 51) (hb : b < 2 ^ 40)
    (h1 : bytes w.out.val = pre ++ le m T) (h2 : 8 * m ≤ b) (h3 : bits.val = (b - 8 * m : ℕ)) (h4 : acc.val = window T (8 * m) b) :
    wire.Writer.values_loop0_loop0 w acc bits ⦃ w' acc' bits' => ∃ m, bytes w'.out.val = pre ++ le m T ∧ 8 * m ≤ b ∧ b < 8 * m + 8 ∧
      bits'.val = (b - 8 * m : ℕ) ∧ acc'.val = window T (8 * m) b ⦄ := by
  have := Wide.max
  unfold wire.Writer.values_loop0_loop0
  refine loop.spec_decr_nat (fun s : wire.Writer × U64 × I32 => s.2.2.val.toNat) (fun s : wire.Writer × U64 × I32 =>
    ∃ m, bytes s.1.out.val = pre ++ le m T ∧ 8 * m ≤ b ∧ s.2.2.val = (b - 8 * m : ℕ) ∧ s.2.1.val = window T (8 * m) b) _ _ _ ?_
    ⟨m, h1, h2, h3, h4⟩
  rintro ⟨w, acc, bits⟩ ⟨m, h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  have hl : w.out.val.length = pre.length + m := by simpa using congrArg List.length h1
  unfold wire.Writer.values_loop0_loop0.body
  split
  · have h5 : 8 * m + 8 ≤ b := by scalar_tac
    simp only [Std.lift, bind_tc_ok]
    step with alloc.vec.Vec.push_spec w.out _ (by omega) as ⟨v, hv⟩
    step as ⟨a, ha, _⟩
    step as ⟨s, hs⟩
    refine ⟨⟨m + 1, ?_, by omega, by omega, ?_⟩, by omega⟩
    · rw [hv, bytes_append, h1, le_concat, List.append_assoc]
      refine congrArg _ (congrArg _ (congrArg (· :: []) (Fin.ext ?_)))
      rw [byte_val, UScalar.cast_val_eq, h4]
      exact (window_low T h5).trans (by rw [pow_mul]; rfl)
    · rw [ha, Nat.shiftRight_eq_div_pow, h4, window_high, mul_add]
  · exact (WP.spec_ok _).2 ⟨m, h1, h2, by scalar_tac, h3, h4⟩
theorem put_values_spec {x} (w : wire.Writer) (v : Slice U32) (h : w.out.val.length < 2 ^ 50) (hv : Holds v.val x) (hx : Small x) :
    w.values v ⦃ w' => bytes w'.out.val = bytes w.out.val ++ wire x ⦄ := by
  have := Wide.max
  have hl := hv.length
  unfold Small at hx
  unfold wire.Writer.values wire.Writer.values_loop0
  step as ⟨w1, h1⟩
  rw [Slice.len_val, Slice.length, hl] at h1
  have hp : (bytes w.out.val ++ le 4 x.length).length < 2 ^ 51 := by simp; omega
  refine WP.spec_bind (index_loop _ (fun k (s : wire.Writer × U64 × I32) => ∃ m,
      bytes s.1.out.val = bytes w.out.val ++ le 4 x.length ++ le m (packed x) ∧ 8 * m ≤ 23 * k ∧ 23 * k < 8 * m + 8 ∧
      s.2.2.val = (23 * k - 8 * m : ℕ) ∧ s.2.1.val = window (packed x) (8 * m) (23 * k))
    (fun s : wire.Writer × U64 × I32 => ∃ m,
      bytes s.1.out.val = bytes w.out.val ++ le 4 x.length ++ le m (packed x) ∧ 8 * m ≤ 23 * x.length ∧ 23 * x.length < 8 * m + 8 ∧
      s.2.2.val = (23 * x.length - 8 * m : ℕ) ∧ s.2.1.val = window (packed x) (8 * m) (23 * x.length)) _ _ _ (by simp)
    ⟨0, by simpa [le] using h1, by simp, by simp, by simp, by simp [window, Nat.mod_one]⟩ ?_ ?_) ?_
  · rintro k it it' ⟨o, acc, bits⟩ hk e ⟨m, g1, g2, g3, g4, g5⟩
    dsimp only at g1 g4 g5
    have hk : k.val < v.val.length := by simpa using hk
    simp only [wire.Writer.values_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with slice_get as ⟨u, hu⟩
    step as ⟨z, hz, _⟩
    step as ⟨s, hs⟩
    have e0 : u.val = x[k.val].val := hu ▸ hv.get (hl ▸ hk)
    have e1 : (acc ||| z).val = window (packed x) (8 * m) (23 * (k.val + 1)) := by
      have b1 : u.val < 2 ^ 32 := by scalar_tac
      have b2 : 2 ^ (23 * k.val - 8 * m) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [show (UScalar.cast .U64 u).val = u.val by simp, g4, Int.toNat_natCast, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]; nlinarith)] at hz
      rw [UScalar.val_or, hz, g5, or_shift (window_lt _ g2), mul_add, window_grow _ _ g2, packed_digit x (hl ▸ hk), e0]
    step with flush_spec (m := m) (b := 23 * (k.val + 1)) o _ s hp (by omega) g1 (by omega) (by omega) e1 as ⟨o', acc', bits', m', f1, f2, f3, f4, f5⟩
    exact ⟨_, rfl, m', f1, f2, f3, f4, f5⟩
  · rintro it it' ⟨o, acc, bits⟩ e g
    simp only [wire.Writer.values_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    rw [Slice.len_val, Slice.length, hl] at g
    exact ⟨_, rfl, g⟩
  rintro ⟨o, acc, bits⟩ ⟨m, g1, g2, g3, g4, g5⟩
  dsimp only at g1 g4 g5
  have ho : o.out.val.length < 2 ^ 52 := by
    have := congrArg List.length g1
    simp at this hp; omega
  simp only [Std.uncurry_apply_pair, Std.lift, bind_tc_ok]
  split
  · step with alloc.vec.Vec.push_spec o.out _ (by omega) as ⟨u, hu⟩
    rw [hu, bytes_append, g1, wire_eq, show (23 * x.length + 7) / 8 = m + 1 by scalar_tac, le_concat m]
    simp only [List.append_assoc]
    refine congrArg _ (congrArg _ (congrArg _ (congrArg (· :: []) (Fin.ext ?_))))
    rw [byte_val, UScalar.cast_val_eq, g5, window, Nat.mod_eq_of_lt (packed_lt x), pow_mul]
    rfl
  · rw [WP.spec_ok, g1, wire_eq, show (23 * x.length + 7) / 8 = m by scalar_tac, List.append_assoc]
@[step] theorem finish_spec (w : wire.Writer) : w.finish ⦃ b => b = w.out ⦄ := by
  exact (WP.spec_ok _).2 rfl
theorem bytes_of_spec {x} (v : Slice U32) (hv : Holds v.val x) (hx : Small x) : hash.bytes_of v ⦃ b => bytes b.val = three x ⦄ := by
  have := Wide.max
  have hl := hv.length
  unfold Small at hx
  unfold hash.bytes_of hash.bytes_of_loop
  step as ⟨c, hc⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = three (x.take k) ∧ o.val.length = 3 * k) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [hash.bytes_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with slice_get as ⟨u, hu⟩
    step with alloc.vec.Vec.push_spec o _ (by omega) as ⟨o1, ho1⟩
    step with slice_get as ⟨u1, hu1⟩
    step as ⟨s1, hs1, _⟩
    step with alloc.vec.Vec.push_spec o1 _ (by simp [ho1]; omega) as ⟨o2, ho2⟩
    step with slice_get as ⟨u2, hu2⟩
    step as ⟨s2, hs2, _⟩
    step with alloc.vec.Vec.push_spec o2 _ (by simp [ho2, ho1]; omega) as ⟨o3, ho3⟩
    refine ⟨_, rfl, ?_, by simp [ho3, ho2, ho1, h2]; omega⟩
    have e0 : v.val[i.val]!.val = x[i.val].val := hv.get (hl ▸ hi)
    rw [List.take_succ_eq_append_getElem (hl ▸ hi), three, List.flatMap_append, ← three, ← h1, ho3, ho2, ho1]
    simp only [bytes_append, List.append_assoc, List.flatMap_singleton, bytes_cons, bytes_nil, List.cons_append, List.nil_append,
      le, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq,
      and_true, Fin.ext_iff, byte_val, UScalar.cast_val_eq, hs1, hs2, hu, hu1, hu2, e0, Nat.shiftRight_eq_div_pow]
    simp
  · rintro it it' o e ⟨h1, -⟩
    simp only [hash.bytes_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, by rw [h1, List.take_of_length_le (by simp [hl])]⟩
end Refine.GyreHelped
