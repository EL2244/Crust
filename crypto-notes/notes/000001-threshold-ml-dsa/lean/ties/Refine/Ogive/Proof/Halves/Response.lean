import Refine.Ogive.Proof.Halves.Shapes
import Refine.Mldsa.Proof.Keccak
/-! # Responses modulo p' -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part)
open Refine.Mldsa (Poly Gives read)
open AllLive.Tie (word fqs)
variable [X : ogive.Ext] {φ : Fns} {x : params.Row} {ρ : Row}

theorem third_val : response.THIRD.val = 699049 := by unfold response.THIRD; rfl
theorem p_val : params.P.val = P := by unfold params.P; rfl
omit X in
theorem fold_mod (y : ℕ) : (y / 2 ^ 20 * 3 + y % 2 ^ 20) % P = y % P := by
  conv_rhs => rw [show y = y / 2 ^ 20 * 3 + y % 2 ^ 20 + P * (y / 2 ^ 20) by show y = _ + 1048573 * _; omega, Nat.add_mul_mod_self_left]
omit X in
theorem fold_word (y i : U64) (h : y.val < 2 ^ 44) (hi : i.val = y.val >>> 20) :
    (core.num.U64.wrapping_add (core.num.U64.wrapping_mul i 3#u64) (y &&& 1048575#u64)).val = y.val / 2 ^ 20 * 3 + y.val % 2 ^ 20 := by
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, size_eq, hi, Nat.shiftRight_eq_div_pow,
    and_low (k := 20) (m := 1048575#u64) rfl]
  show (y.val / 2 ^ 20 * 3 % 2 ^ 64 + _) % 2 ^ 64 = _
  omega
theorem reduce_spec (y : U64) (h : y.val < 2 ^ 44) : response.reduce y ⦃ r => r.val = y.val % P ⦄ := by
  unfold response.reduce
  step as ⟨i, hi⟩
  simp only [lift, bind_tc_ok]
  have e := fold_word y i h hi
  generalize core.num.U64.wrapping_add _ _ = z at e
  step as ⟨j, hj⟩
  have e' := fold_word z j (by omega) hj
  generalize core.num.U64.wrapping_add _ _ = w at e'
  have c : (UScalar.cast .U32 w).val = w.val := by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)]
  refine spec_mono (add_spec _ _ _ (by rw [c, p_val]; show _ + 0 < 2 * 1048573; omega) (by rw [p_val]; decide)) fun r hr => ?_
  rw [hr, c, p_val, e', show (0#u32).val = 0 from rfl, Nat.add_zero, fold_mod, e, fold_mod]
theorem residue_spec (y : I64) (h : y.val.natAbs < 2 ^ 39) : response.residue y ⦃ r => r.val = (y.val % P).toNat ⦄ := by
  unfold response.residue
  step as ⟨i, hi⟩
  rw [p_val] at hi
  step as ⟨j, hj⟩
  have hj : j.val = 1048573 * 2 ^ 20 := by rw [hj, hi]; simp [I64.size, I64.numBits]; decide
  simp only [lift, bind_tc_ok]
  have e : (core.num.I64.wrapping_add y j).val = y.val + 1048573 * 2 ^ 20 := by
    rw [core.num.I64.wrapping_add_val_eq, hj]
    exact Int.bmod_eq_of_le (by simp [IScalar.size]; omega) (by simp [IScalar.size]; omega)
  generalize core.num.I64.wrapping_add y j = z at e
  have c : ((IScalar.hcast .U64 z).val : ℤ) = z.val := by
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega), Int.toNat_of_nonneg (by omega)]
  refine spec_mono (reduce_spec _ (by omega)) fun r hr => ?_
  show r.val = (y.val % (1048573 : ℕ)).toNat
  have hr : r.val = (IScalar.hcast .U64 z).val % 1048573 := hr
  omega
omit X in
theorem IsVec.first {b : ℕ} {y : rime.arith.Pair} {Y : Pair} (h : IsVec b y Y) (p : ℕ) (hp : p < 1280) :
    ((y.one.val[p / 256]!).val[p % 256]!).val = Y.1 ⟨p, hp⟩ ∧ (Y.1 ⟨p, hp⟩).natAbs ≤ b := by
  obtain ⟨⟨l, -⟩, rfl, hb, -⟩ := h
  refine ⟨rfl, ?_⟩
  have := hb y.one.val[p / 256]! (by rw [getElem!_pos _ _ (by omega)]; exact List.getElem_mem _) (p % 256) (by omega)
  show (Rime.Tie.co1 y.one.val[p / 256]! (p % 256)).natAbs ≤ b
  omega
theorem vector_first_spec {β : Type} {b : ℕ} {y : rime.parts.Vector} {Y : Pair} (h : IsVec b y Y) (p : Usize) (hp : p.val < 1280)
    (k : I32 → Result β) (post : β → Prop) (hk : ∀ v : I32, v.val = Y.1 ⟨p.val, hp⟩ → k v ⦃ post ⦄) :
    (do let s ← rime.parts.Vector.one y; let i ← p / 256#usize; let j ← p % 256#usize; let a ← Slice.index_usize s i
        let v ← Array.index_usize a j; k v) ⦃ post ⦄ := by
  have l := h.1.1
  step as ⟨s, hs⟩
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have ls : s.val.length = 5 := hs ▸ l
  step as ⟨a, ha⟩
  step as ⟨v, hv⟩
  refine hk v ?_
  rw [← (h.first p.val hp).1, ← hs, ← hi, ← hj, hv, ha, getElem!_pos s.val i.val (by omega), getElem!_pos _ j.val (by simp; omega)]
omit X in
theorem upTo_self {l : List ℕ} {n : ℕ} (h : l.length = n) : upTo n (fun i => l[i]!) = l :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by simp only [upTo, List.getElem_map, List.getElem_range]; exact getElem!_pos _ i h2
theorem respond_spec (y w : rime.parts.Vector) (u : I64) {A B : ℕ} {Y W : Pair} (hy : IsVec A y Y) (hw : IsVec B w W)
    (h : A + B * u.val.natAbs < 2 ^ 39) : response.respond y w u ⦃ r => nats r.val = respond Y W u.val ⦄ := by
  have := usize_big
  have sh := (respond_shape Y W u.val).1
  unfold response.respond response.respond_loop
  simp only [half_z, bind_tc_ok, wiped_new]
  step as ⟨n, hn⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  have lz : z.val.length = 1280 := by rw [show z.val.length = n.val from lz, hn]
  step as ⟨n', hn'⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec U32) => Filled s.val 1280 k fun i => (respond Y W u.val)[i]!) _ _ _ _ (by simp)
    ⟨lz, by simp⟩ ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < 1280 := by omega
    simp only [response.respond_loop.body, e, bind_tc_ok, lift]
    refine vector_first_spec hw i hi _ _ fun a ha => vector_first_spec hy i hi _ _ fun b hb => ?_
    have ba := (hw.first i.val hi).2
    have bb := (hy.first i.val hi).2
    have pr : (a.val * u.val).natAbs ≤ B * u.val.natAbs := by rw [Int.natAbs_mul, ha]; exact Nat.mul_le_mul_right _ ba
    have e1 : (core.num.I64.wrapping_mul (core.convert.num.FromI64I32.from a) u).val = a.val * u.val := by
      rw [core.num.I64.wrapping_mul_val_eq, show (core.convert.num.FromI64I32.from a).val = a.val by simp]
      exact Int.bmod_eq_of_le (by simp [IScalar.size]; omega) (by simp [IScalar.size]; omega)
    generalize core.num.I64.wrapping_mul _ u = t at e1
    have e2 : (core.num.I64.wrapping_add t (core.convert.num.FromI64I32.from b)).val = a.val * u.val + b.val := by
      rw [core.num.I64.wrapping_add_val_eq, show (core.convert.num.FromI64I32.from b).val = b.val by simp, e1]
      exact Int.bmod_eq_of_le (by simp [IScalar.size]; omega) (by simp [IScalar.size]; omega)
    refine spec_bind (residue_spec _ (by rw [e2]; omega)) fun r hr => ?_
    have l := hs.1
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine hs.set hi ?_
    rw [hr, e2, ha, hb, getElem!_pos _ i.val (by omega)]
    simp only [respond, List.getElem_ofFn]
    rw [add_comm, mul_comm (W.1 ⟨i.val, hi⟩)]
  · intro it it' s e hs
    simp only [response.respond_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hn'] at hs
    rw [Filled.nats hs]
    exact upTo_self sh
theorem fed_stream (hX : Computes φ) (f : frame.Framed) {M : Bytes} (hf : Fed f M) (n : Usize) :
    frame.Framed.stream f n ⦃ r => bytes r.val = read (φ.h M) 0 n.val ⦄ := by
  unfold frame.Framed.stream
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  simp only [wiped_new, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind (hX.open f M hf) fun s hs => spec_bind (Refine.Mldsa.squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨-, h, -⟩
  exact (spec_ok _).2 (lz ▸ h)
omit X in
theorem number_append (a b : Bytes) : number (a ++ b) = number a + 256 ^ a.length * number b := by
  rw [number, List.map_append, Nat.ofDigits_append, List.length_map, number, number]
omit X in
theorem part_add (b : Bytes) (a m n : ℕ) : part b a (m + n) = part b a m ++ part b (a + m) n := by
  rw [part, part, part, List.take_add, List.drop_drop]
omit X in
theorem num_add (b : Bytes) (a m n : ℕ) (h : a + m ≤ b.length) : num b a (m + n) = num b a m + 256 ^ m * num b (a + m) n := by
  rw [num, num, num, part_add, number_append, part_length _ h]
omit X in
theorem nine (a c : ℕ) : (a + c * 9) % P = (a + 256 ^ 5 * c) % P := by
  rw [show a + 256 ^ 5 * c = a + c * 9 + P * (1048579 * c) by show a + 1099511627776 * c = _ + 1048573 * _; omega,
    Nat.add_mul_mod_self_left]
omit X in
theorem ten_bytes (b : Bytes) (p : ℕ) (h : 10 * p + 10 ≤ b.length) :
    (field b (80 * p) 40 + field b (80 * p + 40) 40 * 9) % P = num b (10 * p) 10 % P := by
  have e1 := field_bytes b (10 * p) 5
  have e2 := field_bytes b (10 * p + 5) 5
  rw [show 8 * (10 * p) = 80 * p by omega] at e1
  rw [show 8 * (10 * p + 5) = 80 * p + 40 by omega] at e2
  rw [show field b (80 * p) 40 = _ from e1, show field b (80 * p + 40) 40 = _ from e2, nine, ← num_add b _ 5 5 (by omega)]
theorem mask_spec (hX : Computes φ) (f : frame.Framed) {M : Bytes} (hf : Fed f M) :
    response.mask f ⦃ r => nats r.val = mask (φ.h M) ⦄ := by
  have := usize_big
  unfold response.mask response.mask_loop
  simp only [half_z, bind_tc_ok, wiped_new]
  step as ⟨n, hn⟩
  refine spec_bind (fed_stream hX f hf n) fun b hb => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun z ⟨_, lz⟩ => ?_
  have lb : b.val.length = 6400 := by rw [← bytes_length, hb, read_length, hn]
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × alloc.vec.Vec U32) => s.1 = b ∧
    Filled s.2.val 640 k fun p => number (read (φ.h M) (10 * p) 10) % P) _ _ _ _ (by simp) ⟨rfl, lz, by simp⟩ ?_ ?_
  · rintro i it it' ⟨_, s⟩ hi e ⟨rfl, hs⟩
    have hi : i.val < 640 := hi
    simp only [response.mask_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    step as ⟨a', ha'⟩
    refine spec_bind (bits_at_spec _ _ _ (by simp) (by simp [lb]; omega) (by simp; omega)) fun u hu => ?_
    step as ⟨c, hc⟩
    refine spec_bind (bits_at_spec _ _ _ (by simp) (by simp [lb]; omega) (by simp; omega)) fun v hv => ?_
    rw [deref_val] at hu hv
    have lu := hu ▸ field_lt ..
    have lv := hv ▸ field_lt ..
    have lu : u.val < 2 ^ 40 := lu
    have lv : v.val < 2 ^ 40 := lv
    have e1 : (core.num.U64.wrapping_add v (core.num.U64.wrapping_mul u 9#u64)).val = v.val + u.val * 9 := by
      rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, size_eq]
      show (v.val + u.val * 9 % 2 ^ 64) % 2 ^ 64 = _
      omega
    refine spec_bind (reduce_spec _ (by omega)) fun r hr => ?_
    have l := hs.1
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine hs.set hi ?_
    rw [hr, e1, hu, hv, ha', ha, hc]
    refine (ten_bytes _ i.val (by rw [bytes_length, lb]; omega)).trans ?_
    rw [num, hb, part_read _ _ _ _ _ (by omega), Nat.zero_add]
  · rintro it it' ⟨_, s⟩ e ⟨-, hs⟩
    simp only [response.mask_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, Filled.nats hs⟩
omit X in
theorem take_bits (w : ℕ) (v : List ℕ) {k : ℕ} (h : k < v.length) :
    (v.take (k + 1)).flatMap (lowBits w) = (v.take k).flatMap (lowBits w) ++ lowBits w v[k]! := by
  rw [List.take_succ, List.flatMap_append, List.getElem?_eq_getElem h, getElem!_pos v k h]; simp
omit X in
theorem bits_length (w : ℕ) (v : List ℕ) : (v.flatMap (lowBits w)).length = w * v.length := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [List.flatMap_cons, List.length_append, ih, lowBits_length, List.length_cons]; ring
theorem packed_spec (v : Slice U32) (hl : v.length = 640) : response.packed v ⦃ r => bytes r.val = pack 20 (nats v.val) ⦄ := by
  have := usize_big
  have hl' : v.val.length = 640 := hl
  unfold response.packed response.packed_loop
  simp only [half_z, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨b, hb⟩
  refine spec_bind (index_loop _ (fun k (s : pack.Bits) => IsBits s n.val (((nats v.val).take k).flatMap (lowBits 20)))
    (fun s : pack.Bits => IsBits s n.val ((nats v.val).flatMap (lowBits 20))) _ _ _ (by simp) hb ?_ ?_) fun s hs =>
    (spec_ok _).2 (hs.full (by rw [bits_length, nats_length]; omega))
  · intro i it it' s hi e hs
    have hi : i.val < 640 := hi
    simp only [response.packed_loop.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    refine spec_bind (put_spec hs _ _ (by simp) (by rw [bits_length, List.length_take, nats_length]; simp; omega)) fun t ht =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [take_bits _ _ (by rw [nats_length]; omega), nats_get, getElem!_pos v.val i.val (by omega), ← hy]
    simpa using ht
  · intro it it' s e hs
    simp only [response.packed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hl'])] at hs⟩
theorem unpack20_spec (b : Slice U8) (hb : 1600 ≤ b.length) :
    response.unpacked b ⦃ r => r.map (nats ·.val) = unpack20 (bytes b.val) ⦄ := by
  have := usize_big
  have hb : 1600 ≤ b.val.length := hb
  unfold response.unpacked response.unpacked_loop
  simp only [half_z, bind_tc_ok]
  let I (k : ℕ) (s : alloc.vec.Vec U32 × Bool) := nats s.1.val = upTo k (fun p => field (bytes b.val) (20 * p) 20) ∧
    (s.2 = true ↔ ∀ y ∈ nats s.1.val, y < P)
  refine spec_bind (index_loop _ I (I 640) _ _ _ (by simp) ⟨rfl, by simp [nats]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, fine⟩ hi e ⟨hs, hf⟩
    have hi : i.val < 640 := hi
    have l : s.val.length = i.val := by simpa using congrArg List.length hs
    simp only [response.unpacked_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    refine spec_bind (bits_at_spec _ _ _ (by simp) (by simp; omega) (by simp; omega)) fun u hu => ?_
    have lu : u.val < 2 ^ 20 := hu ▸ field_lt ..
    have c : (UScalar.cast .U32 u).val = u.val := by rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)]
    step as ⟨t, ht⟩
    step as ⟨y, hy⟩
    have ey : y.val = u.val := by rw [← c, hy]; simp [ht, ← l]
    have et : nats t.val = nats s.val ++ [u.val] := by rw [ht, nats_append, ← c]; rfl
    refine ⟨_, rfl, by rw [et, hs, upTo_succ, hu, ha]; rfl, ?_⟩
    dsimp only at hf ⊢
    rw [et, List.forall_mem_append, ← hf, Bool.and_eq_true, decide_eq_true_eq, ← p_val, ← ey]
    simp
  · rintro it it' ⟨s, fine⟩ e hs
    simp only [response.unpacked_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
  rintro ⟨s, fine⟩ ⟨hs, hf⟩
  dsimp only at hs hf ⊢
  simp only [unpack20, ← hs]
  show spec (if fine = true then ok (some s) else ok none) _
  by_cases k : fine = true
  · rw [if_pos k, if_pos (hf.1 k)]; exact (spec_ok _).2 rfl
  · rw [if_neg k, if_neg fun c => k (hf.2 c)]; exact (spec_ok _).2 rfl
end Refine.Ogive
