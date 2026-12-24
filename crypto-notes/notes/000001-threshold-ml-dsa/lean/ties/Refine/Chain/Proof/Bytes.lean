import Refine.Chain.Statement
import Rust.Std.Spec
/-! # Fixed-width fields -/
namespace Refine.Chain
open Aeneas Aeneas.Std Aeneas.Std.WP Classical chain_core
open _root_.Consensus (Suite Header Term Member Cert Subject Proposal Setting Log Call Reason Allowed Accepted Link ascii
  be faults quorum digest message Passes Evidence Conflict Follows IsLast epochOf)

theorem same_loop_spec (a b : Slice Std.U8) (equal : Bool) (i : Std.Usize) (hi : i.val ≤ a.val.length)
    (he : equal = true ↔ a.val.length = b.val.length ∧ ∀ j < i.val, a.val[j]! = b.val[j]!) :
    bytes.same_loop a b equal i ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold bytes.same_loop
  apply loop.spec_decr_nat (fun x => a.val.length - x.2.val)
    (fun x => x.2.val ≤ a.val.length ∧ (x.1 = true ↔ a.val.length = b.val.length ∧ ∀ j < x.2.val, a.val[j]! = b.val[j]!))
  · rintro ⟨e, k⟩ ⟨hk, hek⟩
    simp only at hk hek
    simp only [bytes.same_loop.body]
    cases e
    · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      constructor
      · intro h; cases h
      · intro h; exact absurd (hek.2 ⟨by rw [h], fun _ _ => by rw [h]⟩) (by simp)
    · simp only [↓reduceIte]
      have hl := (hek.1 rfl).1
      have hp := (hek.1 rfl).2
      split
      · rename_i hlt
        step*
        have hk' : k.val < a.val.length := by scalar_tac
        have hkb : k.val < b.val.length := by omega
        refine ⟨by omega, ?_, by omega⟩
        rw [decide_eq_true_iff, i4_post, i2_post, i3_post]
        constructor
        · intro h
          refine ⟨hl, fun j hj => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
          · exact hp j c
          · subst c; rw [getElem!_pos a.val k.val hk', getElem!_pos b.val k.val hkb]; exact h
        · rintro ⟨-, h⟩
          have := h k.val (by omega)
          rwa [getElem!_pos a.val k.val hk', getElem!_pos b.val k.val hkb] at this
      · rename_i hge
        simp only [WP.spec_ok, true_iff]
        apply List.ext_getElem hl
        intro j h1 h2
        have := hp j (by scalar_tac)
        simpa [getElem!_pos, h1, h2] using this
  · exact ⟨hi, he⟩

@[step] theorem same_spec (a b : Slice Std.U8) : bytes.same a b ⦃ r => r = true ↔ a.val = b.val ⦄ := by
  unfold bytes.same
  apply same_loop_spec
  · simp
  · simp [UScalar.eq_equiv]

theorem get_u64_loop_spec (input : Slice Std.U8) (pos : Std.Usize) (value : Std.U64) (i : Std.Usize)
    (h : pos.val + 8 ≤ input.val.length) (hi : i.val ≤ 8) (hv : value.val < 256 ^ i.val)
    (hb : be i.val value.val = Rust.bytes ((input.val.drop pos.val).take i.val)) :
    bytes.get_u64_loop input pos value i ⦃ v => be 8 v.val = Rust.bytes ((input.val.drop pos.val).take 8) ⦄ := by
  unfold bytes.get_u64_loop
  apply loop.spec_decr_nat (fun x => 8 - x.2.val)
    (fun x => x.2.val ≤ 8 ∧ x.1.val < 256 ^ x.2.val ∧ be x.2.val x.1.val = Rust.bytes ((input.val.drop pos.val).take x.2.val))
  · rintro ⟨v, k⟩ ⟨hk, hkv, hkb⟩
    simp only at hk hkv hkb
    simp only [bytes.get_u64_loop.body]
    split
    · step*
      have hk8 : k.val < 8 := by scalar_tac
      have hpow : 256 ^ k.val ≤ 2 ^ 56 := by
        calc 256 ^ k.val ≤ 256 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ 56 := by norm_num
      have hs : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
      have hi1 : i1.val = v.val * 256 := by
        rw [i1_post, Nat.shiftLeft_eq, hs]; exact Nat.mod_eq_of_lt (by omega)
      have h3 : i3.val < 256 := by have := i3.hBounds; simpa using this
      have hi4 : i4.val = i3.val := by rw [i4_post, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      have ho := Rust.Scalar.or_high (x := i4) (y := i1) (k := 8) (v := v.val) (by rw [hi4]; simpa using h3) (by rw [hi1]; norm_num)
      have hval : value1.val = i3.val + v.val * 256 := by
        rw [value1_post, UScalar.val_or, Nat.or_comm, ← UScalar.val_or, ho, hi4]; norm_num
      have hp : pos.val + k.val < input.val.length := by omega
      have hv1 : value1.val / 256 = v.val ∧ value1.val % 256 = i3.val := by rw [hval]; omega
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [i5_post, hval, pow_succ]; omega
      · rw [i5_post, show be (k.val + 1) value1.val = be k.val (value1.val / 256) ++ [.ofNat 256 value1.val] from rfl,
          hv1.1, hkb, List.take_add_one, Rust.bytes_append]
        congr 1
        rw [List.getElem?_drop, List.getElem?_eq_getElem (h := by omega)]
        simp only [Option.toList_some, Rust.bytes, List.map_cons, List.map_nil, List.cons.injEq, and_true]
        apply Fin.ext
        simp only [Fin.val_ofNat, Rust.byte_val, hv1.2, i3_post, i2_post]
    · simp only [WP.spec_ok]
      have : k.val = 8 := by scalar_tac
      rw [← this]; exact hkb
  · exact ⟨hi, hv, hb⟩

/-- The k base-256 digits of n, the least significant first. -/
def digitsLE : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 256 :: digitsLE k (n / 256)

theorem be_eq_digits (k n : ℕ) : be k n = ((digitsLE k n).reverse).map (fun d => (Fin.ofNat 256 d)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show be (k + 1) n = be k (n / 256) ++ [Fin.ofNat 256 n] from rfl, ih, digitsLE, List.reverse_cons,
      List.map_append]
    congr 2
    apply Fin.ext
    simp

theorem toLEBytes_digits (w : ℕ) (b : BitVec w) : b.toLEBytes.map (·.toNat) = digitsLE ((w + 7) / 8) b.toNat := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rw [BitVec.toLEBytes.eq_1]
    split
    · rename_i hw
      have e : (w + 7) / 8 = (w - 8 + 7) / 8 + 1 := by omega
      rw [e, List.map_cons, digitsLE, ih (w - 8) (by omega)]
      congr 1
      · simp [BitVec.toNat_setWidth]
      · congr 1
        rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        apply Nat.mod_eq_of_lt
        have hb := b.isLt
        apply Nat.div_lt_of_lt_mul
        calc b.toNat < 2 ^ w := hb
          _ ≤ 2 ^ (w - 8 + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 ^ 8 * 2 ^ (w - 8) := by rw [pow_add, mul_comm]
    · have : w = 0 := by omega
      subst this; simp [digitsLE]

theorem bytes_to_be_bytes (v : Std.U64) :
    Rust.bytes (List.map UScalar.mk v.bv.toBEBytes) = be 8 v.val := by
  rw [be_eq_digits, show (8 : ℕ) = (64 + 7) / 8 from rfl, ← UScalar.bv_toNat, ← toLEBytes_digits]
  simp only [BitVec.toBEBytes, Rust.bytes, List.map_map, List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro x _
  apply Fin.ext
  simp only [Function.comp_apply, Rust.byte, Fin.val_ofNat]
  have hx : x.toNat < 256 := by have := x.isLt; simpa using this
  rw [Nat.mod_eq_of_lt hx]; rfl

theorem DIGEST_val : DIGEST.val = 48 := by simp [DIGEST]

@[step] theorem put_u64_spec (out : alloc.vec.Vec Std.U8) (v : Std.U64) (h : out.val.length + 8 ≤ Usize.max) :
    bytes.put_u64 out v ⦃ o => Rust.bytes o.val = Rust.bytes out.val ++ be 8 v.val ⦄ := by
  unfold bytes.put_u64
  step*
  rw [o_post, Rust.bytes_append, s_post, Rust.to_slice_val, a_post, bytes_to_be_bytes]

@[step] theorem get_u64_spec (input : Slice Std.U8) (pos : Std.Usize) (h : pos.val + 8 ≤ input.val.length) :
    bytes.get_u64 input pos ⦃ v => be 8 v.val = Rust.bytes ((input.val.drop pos.val).take 8) ⦄ :=
  get_u64_loop_spec input pos 0#u64 0#usize h (by simp) (by simp) (by simp [be])

theorem take_two {α : Type} (l : List α) (h : 2 ≤ l.length) : l.take 2 = [l[0], l[1]] := by
  match l, h with
  | a :: b :: _, _ => rfl

theorem byte_cast_u8_usize (x : Std.Usize) : Rust.byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := by
  apply Fin.ext; simp [Rust.byte, UScalar.cast_val_eq]

@[step] theorem put_u16_spec (out : alloc.vec.Vec Std.U8) (v : Std.Usize) (h : out.val.length + 2 ≤ Usize.max) :
    bytes.put_u16 out v ⦃ o => Rust.bytes o.val = Rust.bytes out.val ++ be 2 v.val ⦄ := by
  unfold bytes.put_u16
  step*
  all_goals try (rcases System.Platform.numBits_eq with e | e <;> simp [e])
  all_goals try (simp only [out1_post, List.length_append, List.length_singleton]; omega)
  rw [o_post, out1_post, i2_post, i1_post, Rust.bytes_append, Rust.bytes_append, List.append_assoc]
  congr 1
  simp only [Rust.bytes_cons, Rust.bytes_nil, byte_cast_u8_usize, be, List.nil_append, List.singleton_append,
    i_post, Nat.shiftRight_eq_div_pow]

@[step] theorem get_u16_spec (input : Slice Std.U8) (h : 2 ≤ input.val.length) :
    bytes.get_u16 input ⦃ v => v.val < 2 ^ 16 ∧ be 2 v.val = Rust.bytes (input.val.take 2) ⦄ := by
  unfold bytes.get_u16
  step*
  have h0 : i.val < 256 := by have := i.hBounds; simpa using this
  have h3' : i3.val < 256 := by have := i3.hBounds; simpa using this
  have e1 : i1.val = i.val := by rw [i1_post]; scalar_tac
  have e4 : i4.val = i3.val := by rw [i4_post]; scalar_tac
  have hv : v.val = i.val * 256 + i3.val := by rw [v_post, i2_post, e1, e4]
  refine ⟨by omega, ?_⟩
  have ht : input.val.take 2 = [input.val[0], input.val[1]] := take_two input.val h
  rw [ht, ← i_post, ← i3_post]
  simp only [Rust.bytes_cons, Rust.bytes_nil, be, List.nil_append, List.cons_append]
  congr 1
  · apply Fin.ext; simp [Rust.byte, hv]; try omega
  · congr 1; apply Fin.ext; simp [Rust.byte, hv]; try omega

@[step] theorem get_digest_spec (input : Slice Std.U8) (pos : Std.Usize) (h : pos.val + 48 ≤ input.val.length) :
    bytes.get_digest input pos ⦃ d => Rust.bytes d.val = Rust.bytes ((input.val.drop pos.val).take 48) ⦄ := by
  unfold bytes.get_digest
  step*
  all_goals try simp only [DIGEST_val] at *
  all_goals try scalar_tac
  rw [to_slice_mut_back_post, s2_post, Array.from_slice, dif_pos (by rw [s1_post]; simp [List.slice]; omega)]
  simp [s1_post, List.slice, i_post]

theorem fields : Fields :=
  ⟨same_spec, put_u64_spec, get_u64_spec, put_u16_spec, get_u16_spec, get_digest_spec⟩

end Refine.Chain
