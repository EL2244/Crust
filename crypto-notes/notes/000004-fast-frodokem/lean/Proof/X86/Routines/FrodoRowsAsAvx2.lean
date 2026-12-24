import Proof.X86.Step
import Proof.Common.MemoryWords
import Proof.Frodo.Contracts
import Proof.Frodo.Sums
import Proof.Model.X86Statements
import Proof.X86.Routines.FrodoRowsAsAvx2Laid
import Proof.X86.WideEval
import Proof.X86.WideLanes

/-!
# `frodo_rows_as_avx2`: the product of stored rows, and `_CORRECT` and `_SAFE`

For each stored row, register `k` sums the products with row `k` of the operand in sixteen elements,
which are then added. `as2_run` is that code in any routine.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-- Element `j` of the low 256 bits of register `k`. -/
private def el (z : BitVec 5 → BitVec 512) (k j : Nat) : BitVec 16 :=
  field 16 (zlane (z (BitVec.ofNat 5 k)) (j / 8)) (j % 8)

/-- The word at a byte offset. -/
private abbrev wd (a : BitVec 64) (m : Memory) (o : Nat) : BitVec 16 :=
  load16 (a + BitVec.ofNat 64 o) m

/-- The address of row `k` of the operand in a step. -/
private def addr (r : BitVec 4 → BitVec 64) (k : Nat) : BitVec 64 :=
  [r 6#4, r 6#4 + r 1#4, r 6#4 + 2#64 * r 1#4, r 6#4 + r 10#4, r 11#4, r 11#4 + r 1#4,
    r 11#4 + 2#64 * r 1#4, r 11#4 + r 10#4].getD k 0

private theorem addr_eq {r : BitVec 4 → BitVec 64} {s : BitVec 64} {n o : Nat}
    (h6 : r 6#4 = s + BitVec.ofNat 64 o) (h11 : r 11#4 = s + BitVec.ofNat 64 (8 * n + o))
    (h1 : r 1#4 = BitVec.ofNat 64 (2 * n)) (h10 : r 10#4 = BitVec.ofNat 64 (6 * n)) :
    ∀ k, k < 8 → addr r k = s + BitVec.ofNat 64 (2 * (k * n) + o) := by
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and, addr,
    List.getD_cons_zero, List.getD_cons_succ, h6, h11, h1, h10, ← BitVec.ofNat_mul,
    Arm.add_ofNat_add_ofNat]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact congrArg (fun o => s + BitVec.ofNat 64 o) (by omega)

private theorem head_run (v : wide_state) {k : Nat} (hk : k < 8) (j : Nat) :
    el (wide_run frodo_as2_head v).zmm k j = 0#16 := by
  have h : ∀ k, k < 8 → (wide_run frodo_as2_head v).zmm (BitVec.ofNat 5 k) = 0#512 := by
    obtain ⟨r, z, zf, m, ev⟩ := v
    rw [file16_eta r, file32_eta z]
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true]
    wide_eval frodo_as2_head [and_self]
  simp [el, h k hk, field, zlane, bits_at]

private theorem step_run (v : wide_state) :
    (wide_run frodo_as2_step v).ev = (((List.range 8).reverse.map fun k =>
        Loads (addr v.regs k) 32) ++ [Loads (v.regs 2#4) 32]) ++ v.ev ∧
      ∀ j, j < 16 → ∀ k, k < 8 → el (wide_run frodo_as2_step v).zmm k j =
        wd (v.regs 2#4) v.mem (2 * j) * wd (addr v.regs k) v.mem (2 * j) + el v.zmm k j := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  refine ⟨?_, fun j hj => ?_⟩
  · wide_eval frodo_as2_step []
    rfl
  · have hl : j / 8 < wlanes V256 := Nat.div_lt_of_lt_mul hj
    have he : j % 8 < 8 := Nat.mod_lt _ (by decide)
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, el, addr,
      List.getD_cons_zero, List.getD_cons_succ]
    wide_eval frodo_as2_step [zlane_wmap2 hl, zlane_wlow hl, zlane_read256 hl, field16_read128 he,
      field_paddw he, field_pmullw he, Arm.add_ofNat_add_ofNat,
      show 16 * (j / 8) + 2 * (j % 8) = 2 * j by omega, and_self]

private theorem field_of {w k : Nat} (hw : w = 16 * k) (hk : 0 < k) (x : BitVec 128) (j : Nat) :
    field 16 x j = field 16 (field w x (j / k)) (j % k) := by
  rw [field_field hw _ _ (Nat.mod_lt _ hk), Nat.div_add_mod]

private theorem unpacks (x y : BitVec 128) {j : Nat} (hj : j < 8) :
    field 16 (punpckdq 0 x y) j = field 16 (if j / 2 % 2 = 0 then x else y) (2 * (j / 4) + j % 2) ∧
    field 16 (punpckdq 64 x y) j =
      field 16 (if j / 2 % 2 = 0 then x else y) (2 * (2 + j / 4) + j % 2) ∧
    field 16 (punpckqdq 0 x y) j = field 16 (if j / 4 = 0 then x else y) (4 * 0 + j % 4) ∧
    field 16 (punpckqdq 64 x y) j = field 16 (if j / 4 = 0 then x else y) (4 * 1 + j % 4) := by
  have h2 : j % 2 < 2 := Nat.mod_lt _ (by decide)
  have h4 : j % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [field_of (w := 32) (k := 2) rfl (by decide), field_punpckldq (by omega),
      Nat.div_div_eq_div_mul]
    split <;> rw [field_field (k := 2) rfl _ _ h2]
  · rw [field_of (w := 32) (k := 2) rfl (by decide), field_punpckhdq (by omega),
      Nat.div_div_eq_div_mul]
    split <;> rw [field_field (k := 2) rfl _ _ h2]
  · rw [field_of (w := 64) (k := 4) rfl (by decide), field_punpcklqdq (by omega)]
    split <;> rw [field_field (k := 4) rfl _ _ h4]
  · rw [field_of (w := 64) (k := 4) rfl (by decide), field_punpckhqdq (by omega)]
    split <;> rw [field_field (k := 4) rfl _ _ h4]

private theorem end_run (v : wide_state) :
    (wide_run frodo_as2_end v).ev = [Stores (v.regs 7#4) 16] ++ v.ev ∧
      ∃ X : BitVec 128, (wide_run frodo_as2_end v).mem = store128 (v.regs 7#4) X v.mem ∧
        ∀ k, k < 8 → field 16 X k = bsum 16 (el v.zmm k) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  generalize hz : el z = E
  rw [file16_eta r, file32_eta z]
  wide_eval frodo_as2_end [List.cons_append, List.nil_append, true_and]
  refine ⟨_, rfl, ?_⟩
  subst hz
  simp (disch := decide) only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff,
    implies_true, true_and, zlane_wmap2, zlane_wextract, field_paddw, unpacks, field_punpcklwd,
    field_punpckhwd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff,
    ite_true, ite_false, bsum, el, BitVec.zero_add]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> ac_rfl

private theorem step_regs (v : wide_state) :
    let w := wide_run frodo_as2_step v
    w.regs 1#4 = v.regs 1#4 ∧ w.regs 10#4 = v.regs 10#4 ∧ w.regs 8#4 = v.regs 8#4 ∧
      w.regs 9#4 = v.regs 9#4 ∧ w.regs 7#4 = v.regs 7#4 ∧ w.regs 0#4 = v.regs 0#4 ∧ w.mem = v.mem ∧
      w.regs 6#4 = v.regs 6#4 + 32#64 ∧ w.regs 11#4 = v.regs 11#4 + 32#64 ∧
      w.regs 2#4 = v.regs 2#4 + 32#64 ∧ w.zf = some (decide (v.regs 6#4 + 32#64 = v.regs 0#4)) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  wide_eval frodo_as2_step [and_self]

private theorem end_regs (v : wide_state) :
    let w := wide_run frodo_as2_end v
    w.regs 1#4 = v.regs 1#4 ∧ w.regs 10#4 = v.regs 10#4 ∧ w.regs 8#4 = v.regs 8#4 ∧
      w.regs 9#4 = v.regs 9#4 ∧ w.regs 6#4 = v.regs 6#4 - v.regs 1#4 ∧
      w.regs 2#4 = v.regs 2#4 - v.regs 1#4 + v.regs 8#4 ∧ w.regs 7#4 = v.regs 7#4 + 16#64 ∧
      w.zf = some (decide (v.regs 7#4 + 16#64 = v.regs 9#4)) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  wide_eval frodo_as2_end [and_self]

def as2_prog (o1 o2 o3 o4 : Nat) : prog :=
  .seq (.run frodo_as2_start) <| .loop o1 o2 <| .seq (.run frodo_as2_head) <|
    .seq (.loop o3 o4 <| .run frodo_as2_step) <| .run frodo_as2_end

private theorem ofNat_eq {a : BitVec 64} {i j : Nat} {p : Prop} [Decidable p] (hi : i < 2 ^ 64)
    (hj : j < 2 ^ 64) (h : i = j ↔ p) :
    some (decide (a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j)) = some (decide p) := by
  rw [Option.some.injEq, decide_eq_decide, BitVec.add_right_inj, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, h]

/-- The product of `count` stored rows with the operand, at any site. -/
theorem as2_run {c : site} {out s rows : BitVec 64} {n stride count o1 o2 o3 o4 : Nat}
    (hn : valid_n n) (hc : 0 < count ∧ count ≤ 1024) (hst : 2 * n ≤ stride)
    (hfr : no_overlap (c.base, 8 * c.size) (out, 16 * count))
    (hs : no_overlap (s, 16 * n) (out, 16 * count))
    (hrows : no_overlap (rows, count * stride) (out, 16 * count)) {v : wide_state}
    (h7 : v.regs 7#4 = out) (h6 : v.regs 6#4 = s) (h2 : v.regs 2#4 = rows)
    (h1 : v.regs 1#4 = BitVec.ofNat 64 n) (h8 : v.regs 8#4 = BitVec.ofNat 64 stride)
    (h9 : v.regs 9#4 = BitVec.ofNat 64 count) :
    reaches c [(s, 16 * n), (rows, count * stride)] [(out, 16 * count)] (as2_prog o1 o2 o3 o4) v
      fun w => ∀ r k, r < count → k < 8 →
        load16 (out + BitVec.ofNat 64 (2 * (8 * r + k))) w.mem = bsum n fun j =>
          load16 (rows + BitVec.ofNat 64 (r * stride + 2 * j)) v.mem *
            load16 (s + BitVec.ofNat 64 (2 * (k * n + j))) v.mem := by
  have hn' : 0 < n / 16 ∧ 16 * (n / 16) = n ∧ n ≤ 1344 := by unfold valid_n at hn; omega
  have quiet : ∀ {l x R}, (wide_run l x).ev = x.ev → R (wide_run l x) →
      reaches c [(s, 16 * n), (rows, count * stride)] [(out, 16 * count)] (.run l) x R :=
    fun h hR => reaches_run (evs := []) [] h (trace_within_nil _ _) nofun fun _ => hR
  let f (m : Memory) (r k j : Nat) := wd rows m (r * stride + 2 * j) * wd s m (2 * (k * n + j))
  let I (u : Nat) (r : BitVec 4 → BitVec 64) (_ : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    (r 1#4 = BitVec.ofNat 64 (2 * n) ∧ r 10#4 = BitVec.ofNat 64 (6 * n) ∧
      r 8#4 = BitVec.ofNat 64 stride ∧ r 9#4 = out + BitVec.ofNat 64 (16 * count)) ∧
    r 6#4 = s ∧ r 2#4 = rows + BitVec.ofNat 64 (u * stride) ∧
    r 7#4 = out + BitVec.ofNat 64 (16 * u) ∧ agrees_outside [(out, 16 * count)] v.mem m ∧
    ∀ r k, r < u → k < 8 → wd out m (2 * (8 * r + k)) = bsum n (f v.mem r k)
  refine reaches_seq (M := fun x => I 0 x.regs x.zmm x.mem) (quiet rfl ?_) fun x _ hx =>
    reaches_imp (reaches_loop I hc.1 ?_ hx) fun _ _ h => h.2.2.2.2.2
  · refine ⟨⟨?_, ?_, h8, ?_⟩, h6, by rw [Nat.zero_mul, BitVec.add_zero]; exact h2,
      h7.trans (BitVec.add_zero _).symm, agrees_outside_refl _ _, nofun⟩
    · show v.regs 1#4 + v.regs 1#4 = _
      rw [h1, ← BitVec.ofNat_add, Nat.two_mul]
    · show v.regs 1#4 + v.regs 1#4 + (2#64 * (v.regs 1#4 + v.regs 1#4) + 0#64) = _
      simp only [h1, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      exact congrArg _ (by omega)
    · show v.regs 9#4 <<< 4 + v.regs 7#4 = _
      rw [h9, h7, BitVec.add_comm, BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
      rfl
  rintro u y hu ⟨⟨y1, y10, y8, y9⟩, y6, y2, y7, ym, yv⟩
  have hrow : u * stride + stride ≤ count * stride :=
    Nat.succ_mul u stride ▸ Nat.mul_le_mul_right stride hu
  have hk8 : ∀ k, k < 8 → k * n + n ≤ 8 * n := fun k hk =>
    Nat.succ_mul k n ▸ Nat.mul_le_mul_right n hk
  let J (t : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    (r 1#4 = y.regs 1#4 ∧ r 10#4 = y.regs 10#4 ∧ r 8#4 = y.regs 8#4 ∧ r 9#4 = y.regs 9#4 ∧
      r 7#4 = y.regs 7#4 ∧ r 0#4 = s + BitVec.ofNat 64 (2 * n) ∧ m = y.mem) ∧
    r 6#4 = s + BitVec.ofNat 64 (32 * t) ∧ r 11#4 = s + BitVec.ofNat 64 (8 * n + 32 * t) ∧
    r 2#4 = rows + BitVec.ofNat 64 (u * stride + 32 * t) ∧
    ∀ j, j < 16 → ∀ k, k < 8 → el z k j = bsum t fun i => f y.mem u k (16 * i + j)
  refine reaches_seq (M := fun x => J 0 x.regs x.zmm x.mem) (quiet rfl ?_) fun x _ hx =>
    reaches_seq (reaches_loop J hn'.1 ?_ hx) ?_
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩, y6.trans (BitVec.add_zero _).symm, ?_, y2,
      fun j _ k hk => head_run y hk j⟩
    · show y.regs 6#4 + (1#64 * y.regs 1#4 + 0#64) = _
      rw [y6, y1, BitVec.one_mul, BitVec.add_zero]
    · show y.regs 6#4 + (4#64 * y.regs 1#4 + 0#64) = _
      rw [y6, y1, BitVec.add_zero, ← BitVec.ofNat_mul, ← Nat.mul_assoc]
      rfl
  · rintro t x ht ⟨hk, x6, x11, x2, xv⟩
    have ha := addr_eq x6 x11 (hk.1.trans y1) (hk.2.1.trans y10)
    have n6 : x.regs 6#4 + 32#64 = s + BitVec.ofNat 64 (32 * (t + 1)) := by
      rw [x6, Arm.add_ofNat_add_ofNat, Nat.mul_succ]
    refine reaches_run [] (step_run x).1 ((trace_within_append _ _ _ _).2
      ⟨inbounds_loads fun k hk => ?_, inbounds_load_iff.2 ⟨?_, trace_within_nil _ _⟩⟩)
      nofun fun _ => ⟨⟨by simpa only [step_regs x] using hk, by simpa only [step_regs x] using n6,
        ?_, ?_, fun j hj k hk8 => ?_⟩, ?_⟩
    · have hk := List.mem_range.1 (List.mem_reverse.1 hk)
      have := hk8 k hk
      rw [ha k hk]
      exact inside_offset (n := 16 * n) (by simp) (by omega)
    · rw [x2]
      exact inside_offset (n := count * stride) (by simp) (by omega)
    · simp only [step_regs x]
      rw [x11, Arm.add_ofNat_add_ofNat, Nat.mul_succ, Nat.add_assoc]
    · simp only [step_regs x]
      rw [x2, Arm.add_ofNat_add_ofNat, Nat.mul_succ, Nat.add_assoc]
    · rw [(step_run x).2 j hj k hk8, xv j hj k hk8, bsum_succ, BitVec.add_comm, ha k hk8, x2,
        hk.2.2.2.2.2.2, wd, wd, Arm.add_ofNat_add_ofNat, Arm.add_ofNat_add_ofNat,
        show u * stride + 32 * t + 2 * j = u * stride + 2 * (16 * t + j) by omega,
        show 2 * (k * n) + 32 * t + 2 * j = 2 * (k * n + (16 * t + j)) by omega]
    · rw [(step_regs x).2.2.2.2.2.2.2.2.2.2, n6, hk.2.2.2.2.2.1]
      exact ofNat_eq (by omega) (by omega) (by omega)
  rintro x - ⟨⟨x1, x10, x8, x9, x7, -, xm⟩, x6, -, x2, xv⟩
  obtain ⟨e1, X, m1, hX⟩ := end_run x
  obtain ⟨w1, w10, w8, w9, w6, w2, w7, wz⟩ := end_regs x
  rw [x7, y7] at e1 m1
  rw [show 32 * (n / 16) = 2 * n by omega] at x6 x2
  have n7 : x.regs 7#4 + 16#64 = out + BitVec.ofNat 64 (16 * (u + 1)) := by
    rw [x7, y7, Arm.add_ofNat_add_ofNat, Nat.mul_succ]
  refine reaches_run [(out, 16 * count)] e1 (inbounds_store_iff.2
    ⟨inside_offset List.mem_cons_self (by omega), trace_within_nil _ _⟩)
    (List.forall_mem_singleton.2 ⟨List.mem_cons_self, hfr⟩) fun hag =>
    ⟨⟨⟨w1.trans (x1.trans y1), w10.trans (x10.trans y10), w8.trans (x8.trans y8),
      w9.trans (x9.trans y9)⟩, ?_, ?_, w7.trans n7,
      agrees_outside_trans ym (xm ▸ hag), fun r k hr hk => ?_⟩, ?_⟩
  · rw [w6, x6, x1, y1, BitVec.add_sub_cancel]
  · rw [w2, x2, x1, y1, x8, y8, ← Arm.add_ofNat_add_ofNat, BitVec.add_sub_cancel,
      Arm.add_ofNat_add_ofNat, Nat.succ_mul]
  · rw [m1, xm]
    by_cases hru : r = u
    · subst hru
      have := hk8 k hk
      rw [wd, show 2 * (8 * r + k) = 16 * r + 2 * k by omega, ← Arm.add_ofNat_add_ofNat,
        read16_write128 hk, hX k hk, bsum_congr fun j hj => xv j hj k hk, ← bsum_lanes', hn'.2.1]
      have keep : ∀ {a l o}, no_overlap (a, l) (out, 16 * count) → o + 2 ≤ l →
          wd a y.mem o = wd a v.mem o := fun h ho => congrArg (BitVec.ofNat 16)
        (load_nat_of_agrees_outside_offset ym (List.forall_mem_singleton.2 h) _ 2 ho)
      exact bsum_congr fun j hj => by
        simp only [f, keep hs (by omega : 2 * (k * n + j) + 2 ≤ _),
          keep hrows (by omega : r * stride + 2 * j + 2 ≤ _)]
    · exact (load_write_outside (n := 16) (k := 2) (K := 16) out y.mem (by omega) (by omega)
        (by omega)).trans (yv r k (by omega) hk)
  · rw [wz, n7, x9, y9]
    exact ofNat_eq (by omega) (by omega) (by omega)

private theorem call {out s rows sp : BitVec 64} {n stride count len : Nat} (pc : Nat)
    (h : valid_n n ∧ (count = 4 ∨ count = 8) ∧ 2 * n ≤ stride ∧ stride ≤ 4096)
    (hs : separate pc len sp [(s, 16 * n), (rows, count * stride)] [(out, 16 * count)])
    (v : wide_state) (hc : called [out, s, rows, BitVec.ofNat 64 n, BitVec.ofNat 64 stride,
      BitVec.ofNat 64 count] sp v.regs) :
    reaches ⟨pc + 4, sp, 0⟩ [(s, 16 * n), (rows, count * stride)] [(out, 16 * count)]
      frodo_rows_as_avx2_prog v fun w => abi_kept v w ∧
        is_as n (stored (load_list rows (count * stride) v.mem) stride) 0 count
          (load_list s (16 * n) v.mem) (load_list out (16 * count) w.mem) := by
  have hc := hc.2
  simp only [arg_regs, List.length_cons, List.length_nil, List.take, List.map,
    List.cons.injEq] at hc
  obtain ⟨h7, h6, h2, h1, h8, h9, -⟩ := hc
  have hno := hs.2.2 _ List.mem_cons_self
  refine reaches_imp ?_ fun w hw h => ⟨runs_keeps_abi hw (by decide +kernel), h⟩
  refine reaches_seq (as2_run h.1 (by omega) h.2.2.1 (no_overlap_empty _ _) (hno _ (by simp))
    (hno _ (by simp)) h7 h6 h2 h1 h8 h9) fun w _ hw =>
    reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      is_as_of (ofInt_stored _ _) fun r k hr hk => ?_
  have h1 : r * stride + stride ≤ count * stride :=
    Nat.succ_mul r stride ▸ Nat.mul_le_mul_right stride hr
  have h2 : k * n + n ≤ 8 * n := Nat.succ_mul k n ▸ Nat.mul_le_mul_right n hk
  refine (w16_load_list out _ (by omega)).trans ((hw r k hr hk).trans
    (bsum_congr fun j hj => ?_))
  rw [Nat.zero_add, stored16_read _ _ (by omega), w16_load_list _ _ (by omega)]

/-- A call leaves the product of the stored rows. -/
theorem FRODO_ROWS_AS_AVX2_SUBROUTINE_CORRECT :
    rows_as_correct frodo_rows_as_avx2_mc fun _ => True :=
  fun out s rows n stride count _ _ pc _ _ h hs =>
    prog_correct frodo_rows_as_avx2_mc_bridge frodo_rows_as_avx2_ok rfl _ _
      (Post := fun m _ m' => is_as n (stored (load_list rows (count * stride) m) stride) 0
        count (load_list s (16 * n) m) (load_list out (16 * count) m'))
      hs.1 (call pc h hs) fun _ _ _ hp hq => ⟨trivial, hp.1 ▸ hp.2 ▸ hq⟩

theorem FRODO_ROWS_AS_AVX2_SUBROUTINE_SAFE : rows_as_safe frodo_rows_as_avx2_mc :=
  ⟨fun args pc sp ra => laid_events frodo_rows_as_avx2_prog 273 0 args pc sp sp ra,
    fun e out s rows n stride count pc _ _ _ h hs ha => ha ▸
      prog_safe frodo_rows_as_avx2_mc_bridge frodo_rows_as_avx2_ok rfl e
        (Post := fun m _ m' => is_as n (stored (load_list rows (count * stride) m) stride) 0
          count (load_list s (16 * n) m) (load_list out (16 * count) m'))
        hs.1 (call pc h hs)⟩

end FrodoAsm.X86
