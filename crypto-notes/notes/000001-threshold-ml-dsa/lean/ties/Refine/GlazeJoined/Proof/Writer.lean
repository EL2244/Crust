import Refine.GlazeJoined.Proof.Defs
import Fips204.Proof.Bits
import Rust.Std.Spec
/-! # The writer of bits -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Fips204 (integerToBits bytesToBits bitsToBytes)

theorem bits_split (x a b : ℕ) : integerToBits x (a + b) = integerToBits x a ++ integerToBits (x / 2 ^ a) b := by
  simp only [integerToBits, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.div_div_eq_div_mul, ← pow_add]
theorem bits_mod (x a : ℕ) : integerToBits (x % 2 ^ a) a = integerToBits x a := by
  rewrite [Fips204.integerToBits_fun]
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.1 hi
  rw [← Nat.testBit_eq_decide_div_mod_eq, ← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_mod_two_pow]; simp [this]
theorem bits_join {x h : ℕ} (hx : x < 2 ^ h) (v n : ℕ) : integerToBits (x + v * 2 ^ h) (h + n) = integerToBits x h ++ integerToBits v n := by
  rw [bits_split, ← bits_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hx, Nat.zero_add]
theorem bytesToBits_append (a b : Bytes) : bytesToBits (a ++ b) = bytesToBits a ++ bytesToBits b := by
  rewrite [Fips204.bytesToBits_fun]; exact List.flatMap_append
theorem bitsF_length (V : List F) : (bitsF V).length = 44 * V.length := by
  induction V with
  | nil => rfl
  | cons x V ih => rw [bitsF, List.flatMap_cons, List.length_append, ← bitsF, ih, Fips204.integerToBits_length, List.length_cons]; ring

theorem writer_new (n : Usize) : argument.Writer.new n ⦃ w => Wrote w [] ⦄ := by
  unfold argument.Writer.new
  step as ⟨z, hz⟩
  simp [Wrote, hz, text, bytesToBits, integerToBits]
theorem bits_loop {b : List Bool} (hb : b.length < 2 ^ 35) (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (acc : U128) (n : U32)
    (h : acc.val < 2 ^ n.val ∧ bytesToBits (text z.val) ++ integerToBits acc.val n.val = b) :
    argument.Writer.bits_loop z acc n ⦃ r => Wrote ⟨r.1, r.2.1, r.2.2⟩ b ⦄ := by
  have := usize_big
  unfold argument.Writer.bits_loop
  apply loop.spec_decr_nat (fun x => x.2.2.val) (fun x => x.2.1.val < 2 ^ x.2.2.val ∧
    bytesToBits (text x.1.val) ++ integerToBits x.2.1.val x.2.2.val = b) _ _ _ _ h
  rintro ⟨z, acc, n⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold argument.Writer.bits_loop.body
  split
  · have c : 8 ≤ n.val := by scalar_tac
    have l := congrArg List.length h2
    rw [List.length_append, Fips204.bytesToBits_length, Fips204.integerToBits_length, text, bytes_length] at l
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok]
    step as ⟨y, ey⟩; step as ⟨z1, ez⟩; step as ⟨a, ea⟩; step as ⟨m, em⟩
    have ey' : y.val = acc.val % 2 ^ 8 := by rw [ey]; exact UScalar.cast_val_eq .U8 acc
    obtain ⟨k, hk⟩ : ∃ k, n.val = 8 + k := ⟨n.val - 8, by omega⟩
    have mk : m.val = k := by omega
    refine ⟨?_, ?_, by omega⟩
    · rw [ea, mk, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by norm_num), ← pow_add, Nat.add_comm, ← hk]; exact h1
    · rw [← h2, hk, bits_split, text, ez, bytes_append, bytesToBits_append, ea, mk, Nat.shiftRight_eq_div_pow, List.append_assoc, ← bits_mod acc.val 8,
        ← ey']
      simp [bytesToBits, text]
  · exact (spec_ok _).2 ⟨by scalar_tac, h1, h2⟩
variable {b : List Bool} (w : argument.Writer) (h : Wrote w b)
include h
theorem writer_bits (v : U64) (n : U32) (hn : n.val ≤ 64) (hv : v.val < 2 ^ n.val) (hb : b.length < 2 ^ 34) :
    w.bits v n ⦃ w' => Wrote w' (b ++ Fips204.integerToBits v.val n.val) ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold argument.Writer.bits
  step as ⟨i, hi⟩; step as ⟨j, hj⟩; step as ⟨k, hk⟩; step as ⟨m, hm⟩
  have ei : i.val = v.val := by scalar_tac
  have p : v.val * 2 ^ w.held.val < 2 ^ (w.held.val + n.val) := by rw [pow_add, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hv (by positivity)
  have q : 2 ^ (w.held.val + n.val) ≤ U128.size := (Nat.pow_le_pow_right (by norm_num) (show _ ≤ 128 by omega)).trans (by simp [U128.size, U128.numBits])
  rw [ei, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at hj
  have ek : k.val = w.acc.val + v.val * 2 ^ w.held.val := by rw [hk]; exact Scalar.or_high h2 hj
  step with bits_loop (b := b ++ integerToBits v.val n.val) (by rw [List.length_append, Fips204.integerToBits_length]; omega) w.out k m
    ⟨by rw [ek, hm, pow_add]; nlinarith, by rw [ek, hm, bits_join h2, ← h3, List.append_assoc]⟩ as ⟨z, a, c, hw⟩
  exact hw
theorem writer_fps (v : Slice Fp) (V : List F) (hv : Holds v.val V) (hb : b.length + 44 * V.length < 2 ^ 34) :
    w.fps v ⦃ w' => Wrote w' (b ++ bitsF V) ⦄ := by
  have hl : V.length = v.val.length := by rw [← hv.2]; simp
  unfold argument.Writer.fps argument.Writer.fps_loop
  refine index_loop _ (fun k w => Wrote w (b ++ bitsF (V.take k))) _ _ _ _ (by simp) (by simpa [bitsF] using h) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < v.val.length := by simpa using hi
    unfold argument.Writer.fps_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨f, hf⟩
    have c : Canon f := hf ▸ hv.1 _ (List.getElem_mem hi)
    have ef : V[i.val] = fp f := by simp only [← hv.2, List.getElem_map, hf]
    step as ⟨u, hu⟩
    have eu : u.val = (fp f).val := hu
    have p := (fp f).val_lt
    step with writer_bits _ hw u glaze_proof.field.BITS (by simp [glaze_proof.field.BITS]) (by rw [eu]; simp [glaze_proof.field.BITS, Moulin.P] at p ⊢; omega)
      (by rw [List.length_append, bitsF_length, List.length_take]; omega) as ⟨w', hw'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), ef, bitsF, List.flatMap_append, ← List.append_assoc]
    simpa [glaze_proof.field.BITS, eu, bitsF] using hw'
  · intro it it' w e hw
    unfold argument.Writer.fps_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [← hl] using hw⟩
theorem writer_bytes (v : Slice U8) (hb : b.length + 8 * v.length < 2 ^ 34) :
    w.bytes v ⦃ w' => Wrote w' (b ++ Fips204.bytesToBits (bytes v.val)) ⦄ := by
  unfold argument.Writer.bytes argument.Writer.bytes_loop
  refine index_loop _ (fun k w => Wrote w (b ++ bytesToBits (bytes (v.val.take k)))) _ _ _ _ (by simp) (by simpa [bytesToBits] using h) ?_ ?_
  · intro i it it' w hi e hw
    have hi : i.val < v.val.length := by simpa using hi
    unfold argument.Writer.bytes_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨f, hf⟩; step as ⟨u, hu⟩
    have eu : u.val = f.val := by scalar_tac
    step with writer_bits _ hw u 8#u32 (by simp) (by scalar_tac)
      (by rw [List.length_append, Fips204.bytesToBits_length, bytes_length, List.length_take]; scalar_tac) as ⟨w', hw'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, bytes_append, bytesToBits_append, ← List.append_assoc, ← hf]
    simpa [eu, bytesToBits] using hw'
  · intro it it' w e hw
    unfold argument.Writer.bytes_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hw⟩
theorem writer_finish (hb : b.length < 2 ^ 34) : w.finish ⦃ v => text v = Fips204.bitsToBytes b ∧ v.length = (b.length + 7) / 8 ⦄ := by
  obtain ⟨h1, h2, h3⟩ := h
  have := usize_big
  have l := congrArg List.length h3
  rw [List.length_append, Fips204.bytesToBits_length, Fips204.integerToBits_length, text, bytes_length] at l
  have n : Fips204.bitsToInteger b = Fips204.Pack.number (text w.out.val) + 2 ^ (8 * w.out.val.val.length) * w.acc.val := by
    rw [← h3, Fips204.bitsToInteger_append, Fips204.bitsToInteger_bytesToBits, Fips204.bitsToInteger_integerToBits, Nat.mod_eq_of_lt h2,
      Fips204.bytesToBits_length, text, bytes_length]
  have fin (t : alloc.vec.Vec U8) (hl : t.val.length = (b.length + 7) / 8) (e : Fips204.Pack.number (text t) = Fips204.bitsToInteger b) :
      text t = bitsToBytes b ∧ t.length = (b.length + 7) / 8 :=
    ⟨Fips204.eq_of_number (by rw [Fips204.bitsToBytes_length, text, bytes_length, hl]) (e.trans (Fips204.number_bitsToBytes b).symm), hl⟩
  unfold argument.Writer.finish
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  split
  · step as ⟨x, ex⟩; step as ⟨v, ev⟩
    have c : 0 < w.held.val := by scalar_tac
    have s : w.acc.val < 256 := h2.trans_le (Nat.pow_le_pow_right (by norm_num) h1.le)
    have : x.val = w.acc.val := by rw [ex, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt s
    refine fin v (by rw [ev]; simp; omega) ?_
    rw [n, text, ev, bytes_append, Fips204.Pack.number_append, bytes_cons, Fips204.Pack.number_cons, byte_val, this, bytes_length, pow_mul]; rfl
  · have c : w.held.val = 0 := by scalar_tac
    simp only [bind_tc_ok, spec_ok]
    refine (spec_ok _).2 (fin w.out.val (by omega) ?_)
    rw [n, show w.acc.val = 0 by rw [c] at h2; omega]; simp

end Refine.GlazeJoined
