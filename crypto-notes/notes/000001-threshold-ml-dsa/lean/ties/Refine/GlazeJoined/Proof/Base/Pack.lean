import Refine.GlazeJoined.Proof.Writer
import Refine.GlazeJoined.Proof.Soft
import Rust.GlazeJoinedSign.Funs.Wire
import Refine.Glaze.Proof.Pack
import Refine.Glaze.Proof.Draw.Stream
/-! # Packed values on the wire -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Fips204.Pack (joined)

theorem shift64 {x b n : ℕ} (hx : x < 2 ^ b) (h : n + b ≤ 64) : x <<< n % U64.size = x <<< n :=
  Nat.mod_eq_of_lt ((Fips204.Pack.shift_lt hx).trans_le ((Nat.pow_le_pow_right (by norm_num) h).trans (by simp [U64.size, U64.numBits])))
/-- The writer, after the bytes of out, has taken m values. -/
def Packing (b : ℕ) (v : ℕ → ℕ) (out : alloc.vec.Vec U8) (m : ℕ) (s : alloc.vec.Vec U8 × U64 × U32) : Prop :=
  ∃ x, text s.1 = text out ++ x ∧ Fips204.Pack.Wrote b v m x s.2.1.val s.2.2.val
theorem pack_bytes (w64 : Words64) {b m : ℕ} {v : ℕ → ℕ} {out : alloc.vec.Vec U8} (hm : out.length + b * m / 8 < 2 ^ 60)
    (z : alloc.vec.Vec U8) (acc : U64) (n : U32) (h : Packing b v out m (z, acc, n)) :
    wire.pack_bits_loop0_loop0 z acc n ⦃ r => r.2.2.val < 8 ∧ Packing b v out m r ⦄ := by
  have big := w64.max
  unfold wire.pack_bits_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.2.2.val) (Packing b v out m) _ _ _ _ h
  rintro ⟨z, acc, n⟩ h
  dsimp only
  unfold wire.pack_bits_loop0_loop0.body
  split
  · obtain ⟨x, h1, ht⟩ := h
    dsimp only at h1 ht
    have c : 8 ≤ n.val := by scalar_tac
    have hc := ht.count
    have hl : z.val.length = out.val.length + x.length := by simpa [text] using congrArg List.length h1
    step as ⟨y, ey⟩; step as ⟨z1, ez⟩; step as ⟨acc1, ea⟩; step as ⟨n1, en⟩
    refine ⟨⟨x ++ [byte y], ?_, ?_⟩, by omega⟩ <;> dsimp only
    · rw [text, ez, bytes_append, ← text, h1, List.append_assoc]; rfl
    · rw [ea, en]; exact ht.send_byte _ c (by rw [byte_val, ey]; exact UScalar.cast_val_eq .U8 acc)
  · exact (spec_ok _).2 ⟨by scalar_tac, h⟩
theorem pack_bits_spec (w64 : Words64) (v : Slice U32) (w : U32) (hw : 1 ≤ w.val ∧ w.val ≤ 24) (hv : ∀ x ∈ v.val, x.val < 2 ^ w.val)
    (out : alloc.vec.Vec U8) (ho : out.length + 4 * v.length < 2 ^ 40) : wire.pack_bits v w out ⦃ r =>
      text r = text out ++ Glaze.pack w.val (nats v.val) ∧ r.length = out.length + (v.length * w.val + 7) / 8 ⦄ := by
  have big := w64.max
  have hv' : ∀ x ∈ nats v.val, x < 2 ^ w.val := fun x m => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m; exact hv y hy
  have room (m : ℕ) (hm : m ≤ v.val.length) : out.length + w.val * m / 8 < 2 ^ 60 := by
    have : w.val * m ≤ 24 * v.val.length := Nat.mul_le_mul hw.2 hm
    scalar_tac
  have loop : wire.pack_bits_loop0 ⟨0#usize, v.len⟩ v w out 0#u64 0#u32 ⦃ r => r.2.2.val < 8 ∧
      Packing w.val ((nats v.val).getD · 0) out v.val.length r ⦄ := by
    unfold wire.pack_bits_loop0
    refine index_loop _ (fun k s => s.2.2.val < 8 ∧ Packing w.val ((nats v.val).getD · 0) out k s) _ _ _ _ (by simp)
      ⟨by simp, [], by simp, Fips204.Pack.Wrote.start⟩ ?_ ?_
    · rintro i it it' ⟨z, acc, n⟩ hi e ⟨hn, y, a1, a2⟩
      have hi : i.val < v.val.length := by simpa using hi
      dsimp only at hn a1 a2 ⊢
      unfold wire.pack_bits_loop0.body
      simp only [e, bind_tc_ok]
      step as ⟨x, hx0⟩
      have ex : (nats v.val).getD i.val 0 = x.val := by simp [nats, hx0, hi]
      have hx : x.val < 2 ^ w.val := hx0 ▸ hv _ (List.getElem_mem hi)
      step as ⟨x1, e1⟩; step as ⟨x2, e2⟩; step as ⟨acc1, ea⟩; step as ⟨n1, en⟩
      rw [show x1.val = x.val by scalar_tac, shift64 hx (by omega)] at e2
      have ht := a2.take (ex ▸ hx)
      rw [ex, ← e2, ← en, ← UScalar.val_or, ← ea] at ht
      apply spec_bind (pack_bytes w64 (room _ hi) z acc1 n1 ⟨y, a1, ht⟩)
      rintro ⟨z1, acc2, n2⟩ h
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro it it' ⟨z, acc, n⟩ e hs
      simp only [wire.pack_bits_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
  have close (r : alloc.vec.Vec U8) (e : text r = text out ++ Glaze.pack w.val (nats v.val)) :
      text r = text out ++ Glaze.pack w.val (nats v.val) ∧ r.length = out.length + (v.length * w.val + 7) / 8 :=
    ⟨e, by simpa [text, Glaze.pack_length] using congrArg List.length e⟩
  unfold wire.pack_bits
  step with loop as ⟨z, acc, n, hn, hp⟩
  obtain ⟨y, a1, a2⟩ := hp
  dsimp only at a1 a2
  have hc := a2.count
  have hl : z.val.length = out.val.length + y.length := by simpa [text] using congrArg List.length a1
  have hr := room _ le_rfl
  have fin (t : Bytes) (l : t.length = (w.val * v.val.length + 7) / 8)
      (e : Fips204.Pack.number t = joined w.val ((nats v.val).getD · 0) v.val.length) : t = Glaze.pack w.val (nats v.val) :=
    Fips204.eq_of_number (by rw [l, Glaze.pack_length, nats_length, Nat.mul_comm])
      (e.trans ((Glaze.Rd.number_pack _ _ hv').trans (by rw [nats_length])).symm)
  split
  · step as ⟨x, ex⟩
    step as ⟨u, ev⟩
    have c : 0 < n.val := by scalar_tac
    have s : acc.val < 256 := a2.small.trans_le (Nat.pow_le_pow_right (by norm_num) hn.le)
    have : x.val = acc.val := by rw [ex, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt s
    refine close _ ?_
    rw [text, ev, bytes_append, ← text, a1, List.append_assoc, fin (y ++ bytes [x]) (by simp; omega)]
    rw [Fips204.Pack.number_append, ← a2.value, bytes_cons, Fips204.Pack.number_cons, byte_val, this]; rfl
  · have c : n.val = 0 := by scalar_tac
    rw [c] at a2
    exact (spec_ok _).2 (close _ (by rw [a1, fin y (by omega) a2.done]))

theorem unpack_bytes {m cnt : ℕ} (b : Slice U8) (w : U32) (h24 : w.val ≤ 24) (hm : m < cnt) (hb : 8 * b.val.length = cnt * w.val) (acc : U64) (n : U32)
    (k : Usize) (hn : n.val < w.val + 8) (h : Fips204.Pack.Took w.val (bytes b.val) m k.val acc.val n.val) :
    wire.unpack_bits_loop0_loop0 b w acc n k ⦃ r => w.val ≤ r.2.1.val ∧ r.2.1.val < w.val + 8 ∧
      Fips204.Pack.Took w.val (bytes b.val) m r.2.2.val r.1.val r.2.1.val ⦄ := by
  unfold wire.unpack_bits_loop0_loop0
  apply loop.spec_decr_nat (fun x => 40 - x.2.1.val) (fun x => x.2.1.val < w.val + 8 ∧
    Fips204.Pack.Took w.val (bytes b.val) m x.2.2.val x.1.val x.2.1.val) _ _ _ _ ⟨hn, h⟩
  rintro ⟨acc, n, k⟩ ⟨hn, ht⟩
  dsimp only at hn ht ⊢
  unfold wire.unpack_bits_loop0_loop0.body
  split
  · have c : n.val < w.val := by scalar_tac
    have hc := ht.count
    have hm' : w.val * (m + 1) ≤ w.val * cnt := Nat.mul_le_mul_left _ hm
    rw [mul_add, Nat.mul_comm _ cnt] at hm'
    have hk : k.val < b.val.length := by omega
    have ht' := ht.fill (by simpa using hk)
    step as ⟨x, ex⟩; step as ⟨x1, e1⟩; step as ⟨x2, e2⟩; step as ⟨acc1, ea⟩; step as ⟨k1, ek⟩; step as ⟨n1, en⟩
    have e0 : ((bytes b.val)[k.val]'(by simpa using hk)).val = x1.val := by
      rw [show x1.val = x.val by scalar_tac, ex]; simp [bytes]
    rw [shift64 (b := 8) (by scalar_tac) (by omega)] at e2
    rw [e0, ← e2, ← en, ← UScalar.val_or, ← ea, ← ek] at ht'
    exact ⟨by omega, ht', by omega⟩
  · exact (spec_ok _).2 ⟨by scalar_tac, hn, ht⟩
theorem unpack_bits_spec (w64 : Words64) (b : Slice U8) (w : U32) (hw : 1 ≤ w.val ∧ w.val ≤ 24) (n : Usize) (hn : n.val < 2 ^ 32 ∧ 8 ∣ n.val * w.val)
    (hb : b.length < 2 ^ 56) : wire.unpack_bits b w n ⦃ r => r.map (nats ·.val) = Glaze.unpack w.val n.val (bytes b.val) ⦄ := by
  have big := w64.max
  obtain ⟨c, hc⟩ := hn.2
  unfold wire.unpack_bits
  step as ⟨i, hi⟩
  step as ⟨u, eu⟩
  have eu' : u.val = w.val := by scalar_tac
  have : n.val * u.val ≤ 2 ^ 32 * 24 := Nat.mul_le_mul hn.1.le (by omega)
  step as ⟨m, em⟩
  rw [eu'] at em
  split
  · rename_i d
    rw [spec_ok, Glaze.unpack, if_neg fun x => ?_]; · rfl
    have := x.1
    rw [bytes_length] at this
    scalar_tac
  rename_i d
  have hl : 8 * b.val.length = n.val * w.val := by scalar_tac
  have loop : wire.unpack_bits_loop0 ⟨0#usize, n⟩ b w (alloc.vec.Vec.with_capacity U32 n) 0#u64 0#u32 0#usize ⦃ r =>
      nats r.val = (List.range n.val).map fun i => number (bytes b.val) / 2 ^ (w.val * i) % 2 ^ w.val ⦄ := by
    unfold wire.unpack_bits_loop0
    refine index_loop _ (fun m (s : alloc.vec.Vec U32 × U64 × U32 × Usize) => s.2.2.1.val < 8 ∧
      Fips204.Pack.Took w.val (bytes b.val) m s.2.2.2.val s.2.1.val s.2.2.1.val ∧
      nats s.1.val = (List.range m).map fun i => number (bytes b.val) / 2 ^ (w.val * i) % 2 ^ w.val)
      _ _ _ _ (by simp) ⟨by simp, Fips204.Pack.Took.start, rfl⟩ ?_ ?_
    · rintro j it it' ⟨v, acc, h, k⟩ hj e ⟨hh, ht, hv⟩
      dsimp only at hh ht hv ⊢
      unfold wire.unpack_bits_loop0.body
      simp only [e, bind_tc_ok]
      have hl' : v.val.length = j.val := by simpa using congrArg List.length hv
      apply spec_bind (unpack_bytes b w hw.2 hj hl acc h k (by omega) ht)
      rintro ⟨acc1, n1, k1⟩ ⟨a1, a2, a4⟩
      dsimp only at a1 a2 a4 ⊢
      have p1 := Nat.one_le_two_pow (n := w.val)
      step as ⟨o, eo⟩
      rw [shift64 (b := 1) (by simp) (by omega), Nat.one_shiftLeft] at eo
      step as ⟨mask, em⟩; step as ⟨x, ex⟩; step as ⟨x1, e1⟩; step as ⟨v1, ev⟩; step as ⟨acc2, ea⟩; step as ⟨n2, en⟩
      refine ⟨_, rfl, by dsimp only; omega, by dsimp only; rw [ea, en]; exact a4.give a1, ?_⟩
      dsimp only
      have p : 2 ^ w.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have l := Nat.mod_lt acc1.val (show 0 < 2 ^ w.val by omega)
      have : x1.val = number (bytes b.val) / 2 ^ (w.val * j.val) % 2 ^ w.val := by
        refine Eq.trans ?_ (a4.low a1)
        rw [e1, UScalar.cast_val_eq, ex, Scalar.and_low (by rw [em, eo])]
        exact Nat.mod_eq_of_lt (l.trans_le p)
      rw [ev, nats_append, hv, List.range_succ, List.map_append, List.map_singleton, ← this]; rfl
    · rintro it it' ⟨v, acc, h, k⟩ e ⟨-, -, hv⟩
      unfold wire.unpack_bits_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hv⟩
  step with loop as ⟨v, q1⟩
  have lt := number_lt (bytes b.val)
  rw [bytes_length, show 256 = 2 ^ 8 by norm_num, ← pow_mul, hl] at lt
  rw [Glaze.unpack, if_pos ⟨by rw [bytes_length]; omega, lt⟩, ← q1]; rfl
theorem unpack_good {w n b v} (h : Glaze.unpack w n b = some v) : v.length = n ∧ ∀ x ∈ v, x < 2 ^ w := Glaze.unpack_shape h

theorem packF_eq (X : List F) : packF X = Fips204.bitsToBytes (bitsF X) := by simp [packF, Glaze.pack, bitsF, List.flatMap_map]
theorem put_fps_spec (x : Slice Fp) (X : List F) (h : Holds x.val X) (hl : x.length < 2 ^ 26) :
    wire.put_fps x ⦃ r => text r = packF X ∧ r.length = (44 * X.length + 7) / 8 ⦄ := by
  have e : X.length = x.val.length := by rw [← h.2]; simp
  have := usize_big
  unfold wire.put_fps glaze_joined.glaze_proof.pack.fp_bytes
  simp only [bind_assoc]
  step as ⟨i, hi⟩
  have ei : i.val = 44 := by simp only [hi, glaze_proof.field.BITS]; scalar_tac
  have : x.len.val * i.val ≤ Usize.max := by rw [ei]; scalar_tac
  step as ⟨j, hj⟩; step as ⟨k, hk⟩
  step with writer_new k as ⟨w, hw⟩
  step with writer_fps w hw x X h (by scalar_tac) as ⟨w1, h1⟩
  refine spec_mono (writer_finish w1 h1 (by rw [List.nil_append, bitsF_length]; scalar_tac)) fun r hr => ?_
  rwa [List.nil_append, ← packF_eq, bitsF_length] at hr
/-- The reader of n elements from the start of B. -/
theorem many_elements (B : Bytes) (n : ℕ) : Glaze.Argument.many n (Glaze.Argument.element B) 0 =
    if 44 * n ≤ 8 * B.length ∧ ∀ i < n, number B / 2 ^ (44 * i) % 2 ^ 44 < Moulin.P then
      some ((List.range n).map fun i => ((number B / 2 ^ (44 * i) % 2 ^ 44 : ℕ) : F), 44 * n) else none := by
  induction n with
  | zero => simp [Glaze.Argument.many, Glaze.draws]
  | succ n ih =>
    have e : Glaze.Argument.element B (44 * n) = if 44 * n + 44 ≤ 8 * B.length ∧ number B / 2 ^ (44 * n) % 2 ^ 44 < Moulin.P then
        some (((number B / 2 ^ (44 * n) % 2 ^ 44 : ℕ) : F), 44 * n + 44) else none := by
      rw [Glaze.Argument.element, Glaze.Argument.reads_bind, Glaze.Argument.bits]
      by_cases a : 44 * n + 44 ≤ 8 * B.length
      · by_cases c : number B / 2 ^ (44 * n) % 2 ^ 44 < Moulin.P
        · rw [if_pos a, if_pos ⟨a, c⟩, Option.bind_some, if_pos c]; rfl
        · rw [if_pos a, if_neg fun x => c x.2, Option.bind_some, if_neg c]; rfl
      · rw [if_neg a, if_neg fun x => a x.1]; rfl
    rw [Glaze.Argument.many, Glaze.draws, ← Glaze.Argument.many, ih]
    by_cases a : 44 * n ≤ 8 * B.length ∧ ∀ i < n, number B / 2 ^ (44 * i) % 2 ^ 44 < Moulin.P
    · rw [if_pos a]
      simp only [Option.bind_eq_bind, Option.bind_some, e]
      by_cases c : 44 * n + 44 ≤ 8 * B.length ∧ number B / 2 ^ (44 * n) % 2 ^ 44 < Moulin.P
      · rw [if_pos c, if_pos ⟨by omega, fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (a.2 i) fun z => z ▸ c.2⟩]
        simp [List.range_succ, Nat.mul_succ]
      · rw [if_neg c, if_neg fun x => c ⟨by omega, x.2 n (by omega)⟩]; rfl
    · rw [if_neg a, if_neg fun x => a ⟨by omega, fun i hi => x.2 i (by omega)⟩]; rfl
theorem unpackF_eq (B : Bytes) (n : ℕ) : unpackF n B =
    (Glaze.Argument.many n (Glaze.Argument.element B) 0).bind fun x => if Ended B (some x.2) then some x.1 else none := by
  have d : number B / 2 ^ (44 * n) = 0 ↔ number B < 2 ^ (n * 44) := by rw [Nat.div_eq_zero_iff_lt (by positivity), Nat.mul_comm]
  rw [many_elements, unpackF, Glaze.unpack]
  by_cases a : B.length = (n * 44 + 7) / 8 ∧ number B < 2 ^ (n * 44)
  · rw [if_pos a]
    by_cases c : ∀ i < n, number B / 2 ^ (44 * i) % 2 ^ 44 < Moulin.P
    · rw [if_pos ⟨by omega, c⟩, Option.bind_some, if_pos ⟨_, rfl, by dsimp only; omega, d.2 a.2⟩]
      have : ∀ x ∈ (List.range n).map fun i => number B / 2 ^ (44 * i) % 2 ^ 44, x < Moulin.P := by simpa using c
      simp only [Option.bind_eq_bind, Option.bind_some, guard, if_pos this, List.map_map]; rfl
    · rw [if_neg fun x => c x.2]
      have : ¬ ∀ x ∈ (List.range n).map fun i => number B / 2 ^ (44 * i) % 2 ^ 44, x < Moulin.P := by simpa using c
      simp only [Option.bind_eq_bind, Option.bind_some, guard, if_neg this]; rfl
  · rw [if_neg a]
    split
    · rw [Option.bind_some, if_neg]; · rfl
      rintro ⟨_, ⟨⟩, x, y⟩
      exact a ⟨by dsimp only at x; omega, d.1 y⟩
    · rfl
theorem unpackF_length {n B v} (h : unpackF n B = some v) : v.length = n := by
  rw [unpackF_eq, Option.bind_eq_some_iff] at h
  obtain ⟨x, e, h⟩ := h
  split at h <;> cases h
  exact Glaze.draws_length e
theorem get_fps_spec (w64 : Words64) (b : Slice U8) (hb : b.length < 2 ^ 32) (n : Usize) : wire.get_fps b n ⦃ r =>
    r.map (·.val.map fp) = unpackF n.val (bytes b.val) ∧ ∀ x ∈ r, Words x.val ∧ x.length = n.val ⦄ := by
  have hB : (bytes b.val).length < 2 ^ 32 := by simpa using hb
  unfold wire.get_fps glaze_proof.pack.Reader.new
  simp only [bind_tc_ok]
  step with Glaze.Argument.fps_spec w64 hB (s := some 0) ⟨b, 0#usize, true⟩ ⟨rfl, rfl, rfl, by simp⟩ n as ⟨x, r, g⟩
  step with Glaze.Argument.end_spec' w64 hB r g.1 as ⟨c, r', hc⟩
  rw [unpackF_eq]
  rw [Option.bind_some] at g hc
  cases e : Glaze.Argument.many n.val (Glaze.Argument.element (bytes b.val)) 0 with
  | none => rw [e] at hc; rw [if_neg (by rw [hc]; simp)]; simp
  | some y =>
    rw [e] at hc g
    have hc : c = true ↔ Ended (bytes b.val) (some y.2) := hc
    have H := g.2 y rfl
    have l : x.val.length = n.val := by rw [← Glaze.draws_length e, ← H.2]; simp
    split
    · rename_i k; rw [spec_ok, Option.bind_some, if_pos (hc.1 k), Option.map_some, H.2]; exact ⟨rfl, by rintro _ ⟨⟩; exact ⟨H.1, l⟩⟩
    · rename_i k; rw [spec_ok, Option.bind_some, if_neg fun z => k (hc.2 z)]; simp
theorem arrays_spec (b : Slice U8) : wire.arrays 64#usize b ⦃ r => strs r.val = cut 64 (b.length / 64) (bytes b.val) ⦄ := by
  unfold wire.arrays
  step as ⟨i, hi⟩; step as ⟨n, hn⟩
  have hn : n.val = b.length / 64 := by simpa using hn
  unfold wire.arrays_loop
  refine index_loop _ (fun k v => strs v.val = cut 64 k (bytes b.val)) _ _ _ _ (by simp) (by simp [strs, cut]) ?_ ?_
  · intro j it it' v hj e hv
    have hl : v.val.length = j.val := by simpa [strs, cut] using congrArg List.length hv
    have : (j.val + 1) * 64 ≤ b.val.length := by scalar_tac
    simp only [wire.arrays_loop.body, e, bind_tc_ok]
    step as ⟨s, back, hs, hback⟩
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
    step as ⟨s1, g1, g2⟩
    have : s.length = s1.length := by rw [g2, Slice.length, hs]; simp; omega
    step as ⟨s2, f2⟩
    step as ⟨v1, ev⟩
    refine ⟨_, rfl, ?_⟩
    rw [ev, strs, List.map_append, ← strs, hv, cut, cut, List.range_succ, List.map_append, List.map_singleton, List.map_singleton, hback,
      Glaze.back_val _ _ (by rw [f2]; scalar_tac), f2, g1, ← bytes_drop, ← bytes_take, List.slice, e1, e3, e2]
    rw [show (j.val + 1) * 64 - j.val * 64 = 64 by omega, Nat.mul_comm]
  · intro it it' v e hv
    simp only [wire.arrays_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, by rw [hv, hn]⟩

end Refine.GlazeJoined
