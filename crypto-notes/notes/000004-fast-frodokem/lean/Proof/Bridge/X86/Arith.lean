import Proof.Bridge.Aes
import Proof.Bridge.X86.Three

/-! # Arithmetic, logic, shifts and AES rounds on vectors -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Vec FrodoAsm.X86

/-- An expression from the values of its two operands. -/
local macro "by_op" t:term : term =>
  `(fun _ _ _ _ _ _ _ hA hB => by
      simp only [E.add, E.sub, E.or, E.xor, E.op2, E.eval, hA, hB]; exact $t)

theorem sim_VPADDW {a b c i} (h : tr (VPADDW a b c) = some i)
    (cl : wide_class (VPADDW a b c) = true) : Sim (VPADDW a b c) i :=
  sim_map2 (w := 16) (k := 8) (· + ·) paddw h cl (by decide) rfl (fun _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun x y _ => el_both8 _ x y (by decide))
    (by_op add_el (by decide) ..)

theorem sim_VPSUBW {a b c i} (h : tr (VPSUBW a b c) = some i)
    (cl : wide_class (VPSUBW a b c) = true) : Sim (VPSUBW a b c) i :=
  sim_map2' (w := 16) (k := 8) (· - ·) psubw h cl (by decide) rfl (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun x y _ => el_both8 _ x y (by decide))
    (by_op sub_el (by decide) ..) BitVec.sub_self

theorem sim_VPMULLW {a b c i} (h : tr (VPMULLW a b c) = some i)
    (cl : wide_class (VPMULLW a b c) = true) : Sim (VPMULLW a b c) i :=
  sim_map2 (w := 16) (k := 8) (· * ·) pmullw h cl (by decide) rfl
    (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun x y _ => el_both8 _ x y (by decide))
    (by_op mul_el (by decide) ..)

theorem sim_VPCMPGTW {a b c i} (h : tr (VPCMPGTW a b c) = some i)
    (cl : wide_class (VPCMPGTW a b c) = true) : Sim (VPCMPGTW a b c) i :=
  sim_map2' (w := 16) (k := 8) (F := fun a b => mask (lt 16 true b a))
    (fun a b => if a.toInt > b.toInt then 0xffff else 0) pcmpgtw h cl (by decide) rfl
    (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun x y _ hq => by simpa only [bits_at, BitVec.setWidth_eq] using bits_at_pcmpgtw x y hq)
    (fun _ _ _ _ _ _ _ hA hB => by
      simp only [mask, lt, zero, E.c, E.sub, E.sext, E.op1, E.op2, E.eval, Src.eval, ite_true, Nat.reduceLT,
        hA, hB, sext_el (show 16 ≤ 64 by decide)]
      exact gt_el (by decide) ..)
    fun _ => ite_eq_right (Int.lt_irrefl _)

theorem sim_VPOR {a b c i} (h : tr (VPOR a b c) = some i)
    (cl : wide_class (VPOR a b c) = true) : Sim (VPOR a b c) i :=
  sim_map2 (w := 64) (k := 2) (· ||| ·) por h cl (by decide) rfl (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => BitVec.extractLsb'_or) (by_op by simp [Op.eval])

theorem sim_VPXOR {a b c i} (h : tr (VPXOR a b c) = some i)
    (cl : wide_class (VPXOR a b c) = true) : Sim (VPXOR a b c) i :=
  sim_map2' (w := 64) (k := 2) (· ^^^ ·) pxor h cl (by decide) rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => BitVec.extractLsb'_xor) (by_op by simp [Op.eval]) fun _ => BitVec.xor_self

theorem sim_VPXORQ {a b c i} (h : tr (VPXORQ a b c) = some i)
    (cl : wide_class (VPXORQ a b c) = true) : Sim (VPXORQ a b c) i :=
  sim_map2' (w := 64) (k := 2) (· ^^^ ·) pxor h cl (by decide) rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => BitVec.extractLsb'_xor) (by_op by simp [Op.eval]) fun _ => BitVec.xor_self

theorem sim_VPANDN {a b c i} (h : tr (VPANDN a b c) = some i)
    (cl : wide_class (VPANDN a b c) = true) : Sim (VPANDN a b c) i :=
  sim_map2' (w := 64) (k := 2) (~~~· &&& ·) pandn h cl (by decide) rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun _ _ q hq => by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp [-BitVec.getLsbD_eq_getElem, pandn, hj, show 64 * q + j < 128 by omega])
    (fun _ _ _ _ _ _ _ hA hB => by
      simp only [andn, E.and, E.not, E.xor, E.op2, E.c, E.eval, Src.eval, Op.eval, hA, hB,
        BitVec.setWidth_eq, BitVec.xor_allOnes])
    fun _ => BitVec.not_and_self _

private theorem el_move {w q : Nat} (m : bit_move) (c : Nat → Nat) (x : BitVec 128) (h : q < 128 / w) :
    (move_elements w m c x).extractLsb' (w * q) w = m.apply (x.extractLsb' (w * q) w) (c q) := by
  simpa only [bits_at, BitVec.setWidth_eq] using bits_at_move_elements w m c x h

theorem sim_VPROLVQ {a b c i} (h : tr (VPROLVQ a b c) = some i)
    (cl : wide_class (VPROLVQ a b c) = true) : Sim (VPROLVQ a b c) i :=
  sim_map2 (w := 64) (k := 2) (fun x y => x.rotateLeft (y.toNat % 64)) prolvq h cl
    (by decide) rfl (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun x _ _ hq => (el_move _ _ x hq).trans (by simp only [count64, bits_at, BitVec.setWidth_eq]; rfl))
    (by_op by simp only [Op.eval, BitVec.setWidth_eq])

theorem sim_VPSLLVQ {a b c i} (h : tr (VPSLLVQ a b c) = some i)
    (cl : wide_class (VPSLLVQ a b c) = true) : Sim (VPSLLVQ a b c) i :=
  sim_map2 (w := 64) (k := 2) (F := .op2 .shl) (fun x y => if y.toNat < 64 then x <<< y.toNat else 0#64) psllvq h cl
    (by decide) rfl (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun x _ _ hq => (el_move _ _ x hq).trans (by simp only [count64, bits_at, BitVec.setWidth_eq]; rfl))
    (by_op by
      simp only [Op.eval, BitVec.setWidth_eq]
      rfl)

theorem sim_VPSRLVQ {a b c i} (h : tr (VPSRLVQ a b c) = some i)
    (cl : wide_class (VPSRLVQ a b c) = true) : Sim (VPSRLVQ a b c) i :=
  sim_map2 (w := 64) (k := 2) (F := .op2 .shr) (fun x y => if y.toNat < 64 then x >>> y.toNat else 0#64) psrlvq h cl
    (by decide) rfl (fun _ => rfl) (fun _ _ _ _ _ => rfl)
    (fun x _ _ hq => (el_move _ _ x hq).trans (by simp only [count64, bits_at, BitVec.setWidth_eq]; rfl))
    (by_op by
      simp only [Op.eval, BitVec.setWidth_eq]
      rfl)

private theorem count {k : Nat} (h : k < 256) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat]; omega

theorem sim_VPSLLW {a b c i} (h : tr (VPSLLW a b c) = some i)
    (cl : wide_class (VPSLLW a b c) = true) : Sim (VPSLLW a b c) i :=
  sim_shift (w := 16) (k := 8) (F := fun a k => .op2 .shl a (.nat k)) (fun k x => x <<< k)
    psllw h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun _ x _ hq => (el_move _ _ x hq).trans (bit_move.apply_up ..))
    fun _ _ _ _ _ k hk hA => by
      simp only [E.op2, E.nat, E.eval, Src.eval, hA, shl_el (show 16 ≤ 64 by decide), count hk]

theorem sim_VPSLLD {a b c i} (h : tr (VPSLLD a b c) = some i)
    (cl : wide_class (VPSLLD a b c) = true) : Sim (VPSLLD a b c) i :=
  sim_shift (w := 32) (k := 4) (F := fun a k => .op2 .shl a (.nat k)) (fun k x => x <<< k)
    pslld h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun _ x _ hq => (el_move _ _ x hq).trans (bit_move.apply_up ..))
    fun _ _ _ _ _ k hk hA => by
      simp only [E.op2, E.nat, E.eval, Src.eval, hA, shl_el (show 32 ≤ 64 by decide), count hk]

theorem sim_VPSLLQ {a b c i} (h : tr (VPSLLQ a b c) = some i)
    (cl : wide_class (VPSLLQ a b c) = true) : Sim (VPSLLQ a b c) i :=
  sim_shift (w := 64) (k := 2) (F := fun a k => .op2 .shl a (.nat k)) (fun k x => x <<< k)
    psllq h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun _ x _ hq => (el_move _ _ x hq).trans (bit_move.apply_up ..))
    fun _ _ _ _ _ k hk hA => by
      simp only [E.op2, E.nat, E.eval, Src.eval, hA, shl_el (show 64 ≤ 64 by decide), count hk]

theorem sim_VPSRLW {a b c i} (h : tr (VPSRLW a b c) = some i)
    (cl : wide_class (VPSRLW a b c) = true) : Sim (VPSRLW a b c) i :=
  sim_shift (w := 16) (k := 8) (F := fun a k => .op2 .shr a (.nat k)) (fun k x => x >>> k)
    psrlw h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun _ x _ hq => (el_move _ _ x hq).trans (bit_move.apply_down ..))
    fun _ _ _ _ _ k hk hA => by
      simp only [E.op2, E.nat, E.eval, Src.eval, hA, shr_el (show 16 ≤ 64 by decide), count hk]

theorem sim_VPSRLD {a b c i} (h : tr (VPSRLD a b c) = some i)
    (cl : wide_class (VPSRLD a b c) = true) : Sim (VPSRLD a b c) i :=
  sim_shift (w := 32) (k := 4) (F := fun a k => .op2 .shr a (.nat k)) (fun k x => x >>> k)
    psrld h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun _ x _ hq => (el_move _ _ x hq).trans (bit_move.apply_down ..))
    fun _ _ _ _ _ k hk hA => by
      simp only [E.op2, E.nat, E.eval, Src.eval, hA, shr_el (show 32 ≤ 64 by decide), count hk]

theorem sim_VPSRLQ {a b c i} (h : tr (VPSRLQ a b c) = some i)
    (cl : wide_class (VPSRLQ a b c) = true) : Sim (VPSRLQ a b c) i :=
  sim_shift (w := 64) (k := 2) (F := fun a k => .op2 .shr a (.nat k)) (fun k x => x >>> k)
    psrlq h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun _ x _ hq => (el_move _ _ x hq).trans (bit_move.apply_down ..))
    fun _ _ _ _ _ k hk hA => by
      simp only [E.op2, E.nat, E.eval, Src.eval, hA, shr_el (show 64 ≤ 64 by decide), count hk]

theorem sim_VPSRAW {a b c i} (h : tr (VPSRAW a b c) = some i)
    (cl : wide_class (VPSRAW a b c) = true) : Sim (VPSRAW a b c) i :=
  sim_shift (w := 16) (k := 8) (F := fun a k => .op2 .sar (a.sext 16) (.nat k)) (fun k x => x.sshiftRight k)
    psraw h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun k x _ hq => el_move (w := 16) .down_signed (fun _ => k) x hq)
    fun _ _ _ _ _ k hk hA => by
      simp only [E.sext, E.op1, E.op2, E.nat, E.eval, Src.eval, hA, ite_true, Nat.reduceLT,
        sext_el (show 16 ≤ 64 by decide), sar_el (show 16 ≤ 64 by decide), count hk]

theorem sim_VPROLQ {a b c i} (h : tr (VPROLQ a b c) = some i)
    (cl : wide_class (VPROLQ a b c) = true) : Sim (VPROLQ a b c) i :=
  sim_shift (w := 64) (k := 2) (F := fun a k => .op2 .rol a (.nat k)) (fun k x => x.rotateLeft (k % 64))
    (fun k => prolq (k % 64)) h cl (by decide) rfl (fun l => by split <;> rfl) (fun _ _ _ _ _ => rfl)
    (fun k x _ hq => el_move (w := 64) .around (fun _ => k % 64) x hq)
    fun _ _ _ _ _ k hk hA => by
      simp only [E.op2, E.nat, E.eval, Src.eval, Op.eval, hA, BitVec.setWidth_eq, count hk]

theorem sim_VPDPWSSD {a b c i} (h : tr (VPDPWSSD a b c) = some i)
    (cl : wide_class (VPDPWSSD a b c) = true) : Sim (VPDPWSSD a b c) i :=
  sim_bin (w := 32) (f := fun d a b j => (el d 32 j).add (dot a b 16 32 j (smul 16)))
    pdpwssd h cl (by decide) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ u x y hD hA hB _ q hq => by
      rw [el_wmap3 (k := 4) rfl _ _ _ _ hq, pdpwssd, paddd, pmaddwd, el_both4 _ _ _ (by decide) (by omega),
        el_both4 _ _ _ (by decide) (by omega), ← el_of_lane u (k := 4) rfl, ← el_of_lane x (k := 4) rfl,
        ← el_of_lane y (k := 4) rfl, ← madd_el]
      have e (v : BitVec 32) (p) (hp : p + 16 ≤ 32) (c d e f : W) : Op.eval (.sext 16)
          (Op.eval (.ext p 16) (v.setWidth 64) c d) e f = (v.extractLsb' p 16).signExtend 64 := by
        rw [Op.eval.eq_def (.ext ..)]
        simp only [ext_eq, field_zx v (show p + 16 ≤ 64 by omega), sext_el (show 16 ≤ 64 by decide)]
      simp (disch := decide) only [dot, smul, List.range, List.range.loop, List.foldl, Nat.reduceDiv, Nat.reduceSub,
        Nat.reduceMul, Nat.reduceAdd, E.add, E.ext, E.sext, E.op1, E.op2, E.eval, ite_true, Nat.reduceLT,
        hD 32 q (by decide) hq, hA 32 q (by decide) hq, hB 32 q (by decide) hq, e]
      simp only [Op.eval, BitVec.setWidth_add _ _ (show 32 ≤ 64 by decide),
        back (show 32 ≤ 64 by decide)]

private theorem aes_round {nx reg ld z q A B} {last : Bool} {u x y : BitVec 512}
    (hA : Els nx reg ld A (vbits z) x) (hB : Els nx reg ld B (vbits z) y) (hq : 32 * q < vbits z) :
    (wmap3 z (fun _ => if last then aesenclast else aesenc) u x y).extractLsb' (32 * q) 32 =
      (ev nx reg ld (let c := E.aesColumn false (fun k => el A 8 (q / 4 * 16 + k)) (q % 4)
        .xor (if last then c else .op1 (.mixColumn false) c) (el B 32 q))).setWidth 32 := by
  have := vbits_ok z
  have c := aes_column_eval (x.extractLsb' (128 * (q / 4)) 128) (fun k => el A 8 (q / 4 * 16 + k))
    (fun k hk => by
      rw [field_field _ (by omega)]
      exact (hA 8 _ (by decide) (by omega)).trans (by congr 2; omega)) (q % 4) (by omega)
  rw [el_wmap3 (k := 4) rfl _ _ _ _ hq]
  cases last <;>
    simp only [E.xor, E.op1, E.op2, E.eval, c, hB 32 q (by decide) hq, Bool.false_eq_true, ite_true, ite_false,
      mix_column_eval _ _ (show q % 4 < 4 by omega), aesenc, aesenclast, Fips197.ADDROUNDKEY, BitVec.extractLsb'_xor,
      ← el_of_lane y (w := 32) (k := 4) rfl] <;>
    simp only [Op.eval, BitVec.setWidth_xor, back (show 32 ≤ 64 by decide)]

theorem sim_VAESENC {a b c i} (h : tr (VAESENC a b c) = some i)
    (cl : wide_class (VAESENC a b c) = true) : Sim (VAESENC a b c) i :=
  sim_bin (w := 32) (fun _ => aesenc) h cl (by decide)
    (fun _ _ _ k => ite_eq_right (by simp [Dec.vI, show isBcast (.v _ _ :: _) = false from k]))
    (fun _ _ _ _ _ => rfl)
    fun _ _ _ _ _ _ _ _ _ _ _ _ hA hB _ _ => aes_round (last := false) hA hB

theorem sim_VAESENCLAST {a b c i} (h : tr (VAESENCLAST a b c) = some i)
    (cl : wide_class (VAESENCLAST a b c) = true) : Sim (VAESENCLAST a b c) i :=
  sim_bin (w := 32) (fun _ => aesenclast) h cl (by decide)
    (fun _ _ _ k => ite_eq_right (by simp [Dec.vI, show isBcast (.v _ _ :: _) = false from k]))
    (fun _ _ _ _ _ => rfl)
    fun _ _ _ _ _ _ _ _ _ _ _ _ hA hB _ _ => aes_round (last := true) hA hB

private theorem tern_eval {nx reg ld} (k : BitVec 8) (A B C : E) (i : Nat) (hi : i < 64) :
    (ev nx reg ld (tern k.toNat A B C)).getLsbD i = k.getLsbD (4 * ((ev nx reg ld A).getLsbD i).toNat +
      2 * ((ev nx reg ld B).getLsbD i).toNat + ((ev nx reg ld C).getLsbD i).toNat) := by
  have z (c : Prop) [Decidable c] (X : E) : (ev nx reg ld (if c then zero else X)).getLsbD i =
      (!decide c && (ev nx reg ld X).getLsbD i) := by
    split <;> simp [*, zero, E.c, E.eval, Src.eval]
  rw [tern, ev, E.eval, tern_bit _ _ _ _ _ hi, z, z, z]
  generalize (ev nx reg ld A).getLsbD i = a
  generalize (ev nx reg ld B).getLsbD i = b
  generalize (ev nx reg ld C).getLsbD i = c
  revert k a b c
  exact all_bytes (by decide +kernel)

theorem sim_VPTERNLOGQ {a b c d i} (h : tr (VPTERNLOGQ a b c d) = some i)
    (cl : wide_class (VPTERNLOGQ a b c d) = true) : Sim (VPTERNLOGQ a b c d) i := by
  obtain ⟨r, x, z, O, k, -, rfl, rfl, rfl, src, n, rfl⟩ := v3i_inv h
  refine sim_three (w := 64) (d := r) (a := x) (wmap3 z (truth_table k)) cl src n (by decide)
    (f := fun j => tern k.toNat (el (.v r.toNat (vbits z)) 64 j) (el (.v x.toNat (vbits z)) 64 j) (el O 64 j))
    ?_ (fun _ => rfl) (fun _ _ _ => above_wjoin _ _)
    fun nx reg ld u v y hD hA hB _ q hq => ?_
  · have e (l) : (Dec.vI .vpternlogq l).effect = ternlog (Dec.vI .vpternlogq l) 64 := rfl
    rw [e, ternlog, src.binI r x n]
    simp only [bitW, ite_self, imm8_eq]; cases src <;> rfl
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.setWidth_eq, tern_eval _ _ _ _ _ hj, hD 64 q (by decide) hq, hA 64 q (by decide) hq,
      hB 64 q (by decide) hq, el_wmap3 (k := 2) rfl _ _ _ _ hq, el_of_lane u (w := 64) (k := 2) rfl q,
      el_of_lane v (w := 64) (k := 2) rfl q, el_of_lane y (w := 64) (k := 2) rfl q]
    generalize u.extractLsb' (128 * (q / 2)) 128 = u, v.extractLsb' (128 * (q / 2)) 128 = v,
      y.extractLsb' (128 * (q / 2)) 128 = y
    simp only [BitVec.setWidth_eq, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
      getLsbD_truth_table, show 64 * (q % 2) + j < 128 by omega]

end FrodoAsm.Bridge.X86
