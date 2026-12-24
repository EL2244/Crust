import Proof.Frodo.Contracts
import Proof.Frodo.Sums
import Proof.X86.Routines.FrodoParts
import Proof.X86.WideEval
import Proof.X86.WideLanes

/-!
# The group `sa2_*`: four rows of `A` added to `S A`

For each pair of rows of `S` the group repeats each of four words of each row across a register of
its own, and adds to sixteen words of each of the two rows of the output in a step.
-/

namespace FrodoAsm.X86

open Frodo trace_event

/-- The word at a byte offset. -/
private abbrev wd (a : BitVec 64) (m : Memory) (i : Nat) : BitVec 16 :=
  load16 (a + BitVec.ofNat 64 i) m

/-- Register `4 h + r` has `c h r` in each element of its two low lanes. -/
private def filled (c : Nat → Nat → BitVec 16) (z : BitVec 5 → BitVec 512) : Prop :=
  ∀ l e, l < 2 → e < 8 → ∀ h, h < 2 → ∀ r, r < 4 →
    field 16 (zlane (z (BitVec.ofNat 5 (4 * h + r))) l) e = c h r

/-- A multiple of an offset. -/
private theorem times (k i : Nat) :
    BitVec.ofNat 64 k * BitVec.ofNat 64 i = BitVec.ofNat 64 (k * i) := (BitVec.ofNat_mul ..).symm

/-- Word `q` of eight loaded bytes in every element. -/
private theorem spread {e q : Nat} (he : e < 8) (hq : q < 4) (a : BitVec 64) (m : Memory) :
    let x := pdup 64 (zlane (replicate_to (load64 a m)) 0)
    field 16 (pshufd (BitVec.ofNat 8 (85 * q)) (punpckwd 0 x x)) e = wd a m (2 * q) := by
  intro x
  have himm : ∀ q, q < 4 → ∀ j, j < 4 → (field 2 (BitVec.ofNat 8 (85 * q)) j).toNat = q := by
    decide +kernel
  have h1 := field_field (v := 16) (w := 32) (k := 2) rfl
    (pshufd (BitVec.ofNat 8 (85 * q)) (punpckwd 0 x x)) (e / 2) (j := e % 2) (by omega)
  have h2 := field_field (v := 16) (w := 64) (k := 4) rfl x 0 hq
  rw [field_pdup (by decide), zlane_duplicate _ rfl (by decide),
    field_duplicate_self _ (by decide), Nat.mul_zero, Nat.zero_add] at h2
  rw [Nat.div_add_mod, field_pshufd (by omega), himm q hq _ (by omega),
    field_field (k := 2) rfl _ _ (by omega), field_punpcklwd (by omega), ite_self,
    show (2 * q + e % 2) / 2 = q by omega, ← h2] at h1
  exact h1.symm.trans (field_load_nat_for (k := 2) a m (by omega))

/-- The head: eight words of `S` in the registers, and the end of the row. -/
private theorem sa2_head (v : wide_state) {s : BitVec 64} {b d : Nat}
    (h6 : v.regs 6#4 = s + BitVec.ofNat 64 b) (h1 : v.regs 1#4 = BitVec.ofNat 64 d) :
    (wide_run frodo_sa2_head v).ev =
        [Loads (s + BitVec.ofNat 64 (b + d)) 8, Loads (s + BitVec.ofNat 64 b) 8] ++ v.ev ∧
      (wide_run frodo_sa2_head v).mem = v.mem ∧
      (wide_run frodo_sa2_head v).regs = upd v.regs 0#4 (v.regs 7#4 + BitVec.ofNat 64 d) ∧
      filled (fun h r => wd s v.mem (b + d * h + 2 * r)) (wide_run frodo_sa2_head v).zmm := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z] at *
  simp only [file16_read] at h6 h1
  refine ⟨?_, rfl, ?_, fun l e hl he => ?_⟩
  · wide_eval frodo_sa2_head [h6, h1, Arm.add_ofNat_add_ofNat, List.cons_append, List.nil_append]
  · wide_eval frodo_sa2_head [h1]
  · have hs := fun q hq => spread he (q := q) hq
    simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true,
      Nat.reduceAdd, Nat.reduceMul, true_and, wd] at hs ⊢
    wide_eval frodo_sa2_head [zlane_wdup (sz := V256) hl, zlane_wmap1 (sz := V256) hl,
      zlane_wmap2 (sz := V256) hl, hs, h6, h1, Arm.add_ofNat_add_ofNat, Nat.mul_one,
      Nat.mul_zero, Nat.add_zero, and_self]

/-- A step: sixteen words of each of two rows. -/
private theorem sa2_step (v : wide_state) {c : Nat → Nat → BitVec 16} (hz : filled c v.zmm)
    {out rows : BitVec 64} {a b d st : Nat} (hd : 32 ≤ d ∧ a + d + 32 ≤ 2 ^ 64)
    (h7 : v.regs 7#4 = out + BitVec.ofNat 64 a) (h2 : v.regs 2#4 = rows + BitVec.ofNat 64 b)
    (h1 : v.regs 1#4 = BitVec.ofNat 64 d) (h8 : v.regs 8#4 = BitVec.ofNat 64 st)
    (h10 : v.regs 10#4 = BitVec.ofNat 64 (3 * st)) :
    (wide_run frodo_sa2_step v).ev =
        [Stores (out + BitVec.ofNat 64 (a + d)) 32, Stores (out + BitVec.ofNat 64 a) 32,
          Loads (rows + BitVec.ofNat 64 (b + 3 * st)) 32,
          Loads (rows + BitVec.ofNat 64 (b + 2 * st)) 32,
          Loads (rows + BitVec.ofNat 64 (b + st)) 32,
          Loads (out + BitVec.ofNat 64 (a + d)) 32, Loads (rows + BitVec.ofNat 64 b) 32,
          Loads (out + BitVec.ofNat 64 a) 32, Loads (rows + BitVec.ofNat 64 b) 32] ++
          v.ev ∧
      (wide_run frodo_sa2_step v).regs = upd (upd v.regs 7#4 (out + BitVec.ofNat 64 (a + 32))) 2#4
        (rows + BitVec.ofNat 64 (b + 32)) ∧
      (wide_run frodo_sa2_step v).zf =
        some (decide (out + BitVec.ofNat 64 (a + 32) = v.regs 0#4)) ∧
      (∀ h j, h < 2 → j < 16 → wd out (wide_run frodo_sa2_step v).mem (a + d * h + 2 * j) =
        wd out v.mem (a + d * h + 2 * j) +
          bsum 4 fun r => c h r * wd rows v.mem (b + r * st + 2 * j)) ∧
      ∀ i, i + 2 ≤ 2 ^ 64 → (i + 2 ≤ a ∨ a + 32 ≤ i) → (i + 2 ≤ a + d ∨ a + d + 32 ≤ i) →
        wd out (wide_run frodo_sa2_step v).mem i = wd out v.mem i := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z] at *
  simp only [file16_read] at h7 h2 h1 h8 h10
  wide_eval frodo_sa2_step [h7, h2, h1, h8, h10, times, Arm.add_ofNat_add_ofNat, true_and,
    List.cons_append, List.nil_append]
  refine ⟨fun h j hh hj => ?_, fun i hi ha hb =>
    (load_write_outside (n := 16) (k := 2) (K := 32) out _ hb hi hd.2).trans
      (load_write_outside (n := 16) (k := 2) (K := 32) out _ ha hi (by omega))⟩
  have hl : j / 8 < wlanes V256 := Nat.div_lt_of_lt_mul hj
  have he : j % 8 < 8 := Nat.mod_lt _ (by decide)
  have ht := hz _ _ hl he
  simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, Nat.reduceAdd,
    Nat.reduceMul, true_and, file32_read] at ht
  have hw := fun (i : Nat) x m => (Arm.add_ofNat_add_ofNat out i (2 * j)) ▸
    read16_write256 hj (out + BitVec.ofNat 64 i) x m
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  all_goals
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, wd]
    first
      | rw [hw]
      | refine ((load_write_outside (n := 16) (k := 2) (K := 32) out _ (by omega) (by omega)
          hd.2).trans (hw _ _ _)).trans ?_
    rw [field_zx _ (by omega), field_eq_zlane (k := 8) rfl]
    simp only [zlane_wmap2 hl, zlane_wlow hl, zlane_read256 hl, field16_read128 he,
      field_paddw he, field_pmullw he, ht, Arm.add_ofNat_add_ofNat, Nat.add_assoc, bsum_four,
      show 16 * (j / 8) + 2 * (j % 8) = 2 * j by omega, Nat.zero_mul, Nat.one_mul, Nat.zero_add]
    ac_rfl

/-- The regions of the group: the output, `S`, and a region of `len` bytes at `rows` that has the
four rows from the offset `ro`, `st` bytes apart. -/
structure sa2_regions (c : site) (rr ws : List (BitVec 64 × Nat)) (out s rows : BitVec 64)
    (n len ro st : Nat) : Prop where
  size : 0 < n ∧ n % 16 = 0 ∧ n < 2 ^ 32 ∧ ro + 3 * st + 2 * n ≤ len
  read : (out, 16 * n) ∈ rr ∧ (s, 16 * n) ∈ rr ∧
    ∀ i k, i + k ≤ len → inside (rows + BitVec.ofNat 64 i) k rr
  /-- The output is written, and is outside the frame. -/
  written : (out, 16 * n) ∈ ws ∧ no_overlap (c.base, 8 * c.size) (out, 16 * n)
  /-- The output is apart from the other two. -/
  apart : no_overlap (s, 16 * n) (out, 16 * n) ∧ no_overlap (rows, len) (out, 16 * n)

variable {c : site} {rr ws : List (BitVec 64 × Nat)} {out s rows : BitVec 64} {n len ro st : Nat}

/-- A word outside the output stays. -/
private theorem wd_kept {a : BitVec 64} {k i : Nat} {q : BitVec 64 × Nat} {m m' : Memory}
    (hm : agrees_outside [q] m m') (h : no_overlap (a, k) q) (hi : i + 2 ≤ k) :
    wd a m' i = wd a m i :=
  congrArg (BitVec.ofNat 16) (load_nat_of_agrees_outside_offset hm
    (fun _ hq => List.mem_singleton.1 hq ▸ h) i 2 hi)

/-- Two offsets give one address where they are equal, and only there. -/
private theorem same_offset (a : BitVec 64) {i j : Nat} {P : Prop} [Decidable P] (hi : i < 2 ^ 64)
    (hj : j < 2 ^ 64) (h : i = j ↔ P) :
    some (decide (a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j)) = some (decide P) := by
  simp only [BitVec.add_right_inj, Option.some.injEq, decide_eq_decide]
  rwa [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj]

/-- The steps over a pair of rows of the output, at the offset `a`. -/
private theorem sa2_columns (hg : sa2_regions c rr ws out s rows n len ro st) {o1 o2 a : Nat}
    (ha : a + 4 * n ≤ 16 * n) (v : wide_state) {k : Nat → Nat → BitVec 16} (hz : filled k v.zmm)
    (h7 : v.regs 7#4 = out + BitVec.ofNat 64 a) (h2 : v.regs 2#4 = rows + BitVec.ofNat 64 ro)
    (h1 : v.regs 1#4 = BitVec.ofNat 64 (2 * n)) (h8 : v.regs 8#4 = BitVec.ofNat 64 st)
    (h10 : v.regs 10#4 = BitVec.ofNat 64 (3 * st))
    (h0 : v.regs 0#4 = out + BitVec.ofNat 64 (a + 2 * n)) :
    reaches c rr ws (.loop o1 o2 (.run frodo_sa2_step)) v fun w =>
      w.regs 7#4 = out + BitVec.ofNat 64 (a + 2 * n) ∧
      w.regs 2#4 = rows + BitVec.ofNat 64 (ro + 2 * n) ∧
      agrees_outside [(out, 16 * n)] v.mem w.mem ∧
      (∀ h j, h < 2 → j < n → wd out w.mem (a + 2 * n * h + 2 * j) =
        wd out v.mem (a + 2 * n * h + 2 * j) +
          bsum 4 fun r => k h r * wd rows v.mem (ro + r * st + 2 * j)) ∧
      ∀ i, i + 2 ≤ 16 * n → i + 2 ≤ a ∨ a + 4 * n ≤ i → wd out w.mem i = wd out v.mem i := by
  obtain ⟨n0, n16, nlt, hlen⟩ := hg.size
  let I (t : Nat) (r : BitVec 4 → BitVec 64) (z : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    r 7#4 = out + BitVec.ofNat 64 (a + 32 * t) ∧ r 2#4 = rows + BitVec.ofNat 64 (ro + 32 * t) ∧
      r 1#4 = v.regs 1#4 ∧ r 8#4 = v.regs 8#4 ∧ r 10#4 = v.regs 10#4 ∧ r 0#4 = v.regs 0#4 ∧
      filled k z ∧ agrees_outside [(out, 16 * n)] v.mem m ∧
      (∀ h j, h < 2 → j < 16 * t → wd out m (a + 2 * n * h + 2 * j) =
        wd out v.mem (a + 2 * n * h + 2 * j) +
          bsum 4 fun r => k h r * wd rows v.mem (ro + r * st + 2 * j)) ∧
      ∀ i, i + 2 ≤ 16 * n → i + 2 ≤ a ∨ a + 32 * t ≤ i →
        i + 2 ≤ a + 2 * n ∨ a + 2 * n + 32 * t ≤ i → wd out m i = wd out v.mem i
  refine reaches_imp (reaches_loop (n := n / 16) I (by omega) ?_
    ⟨h7, h2, rfl, rfl, rfl, rfl, hz, agrees_outside_refl _ _, nofun, fun _ _ _ _ => rfl⟩) ?_
  · rintro t y ht ⟨i7, i2, i1, i8, i10, i0, iz, im, idone, irest⟩
    obtain ⟨e1, r1, zf, mi, mo⟩ :=
      sa2_step y iz (by omega) i7 i2 (i1.trans h1) (i8.trans h8) (i10.trans h10)
    refine reaches_run [(out, 16 * n)] e1 ?_ (fun _ h => List.mem_singleton.1 h ▸ hg.written)
      fun hm => ⟨⟨?_, ?_, r1 ▸ i1, r1 ▸ i8, r1 ▸ i10, r1 ▸ i0, fun l e hl he h hh r hr => ?_,
        agrees_outside_trans im hm, fun h j hh hj => ?_, fun i hi h0 h1 => ?_⟩, ?_⟩
    · have ho := fun i (h : i + 32 ≤ 16 * n) => inside_offset hg.read.1 h
      have hw := fun i (h : i + 32 ≤ 16 * n) => inside_offset (List.mem_singleton_self (out, _)) h
      have hr := fun i => hg.read.2.2 i 32
      simp only [inbounds_load_iff, inbounds_store_iff]
      exact ⟨hw _ (by omega), hw _ (by omega), hr _ (by omega), hr _ (by omega), hr _ (by omega),
        ho _ (by omega), hr _ (by omega), ho _ (by omega), hr _ (by omega),
        trace_within_nil _ _⟩
    · rw [r1]; rfl
    · rw [r1]; rfl
    · rw [wide_run_keeps_vec (by revert r; revert h; decide +kernel)]
      exact iz l e hl he h hh r hr
    · have hb : 2 * n * h = 0 ∨ 2 * n * h = 2 * n := by
        obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
        all_goals omega
      by_cases hlt : j < 16 * t
      · rw [mo _ (by omega) (by omega) (by omega), idone h j hh hlt]
      · have h1 := mi h (j - 16 * t) hh (by omega)
        rw [show a + 32 * t + 2 * n * h + 2 * (j - 16 * t) = a + 2 * n * h + 2 * j by omega,
          irest _ (by omega) (by omega) (by omega)] at h1
        refine h1.trans (congrArg _ (bsum_congr fun r hr => ?_))
        have := Nat.mul_le_mul_right st (Nat.le_of_lt_succ hr)
        rw [show ro + 32 * t + r * st + 2 * (j - 16 * t) = ro + r * st + 2 * j by omega,
          wd_kept im hg.apart.2 (by omega)]
    · rw [mo _ (by omega) (by omega) (by omega), irest _ hi (by omega) (by omega)]
    · rw [zf, i0, h0]
      exact same_offset out (by omega) (by omega) (by omega)
  · rintro w - ⟨i7, i2, -, -, -, -, -, im, idone, irest⟩
    have e : 32 * (n / 16) = 2 * n := by omega
    exact ⟨e ▸ i7, e ▸ i2, im, fun h j hh hj => idone h j hh (by omega),
      fun i hi h => irest i hi (by omega) (by omega)⟩

private theorem sa2_start (v : wide_state) (h7 : v.regs 7#4 = out)
    (h1 : v.regs 1#4 = BitVec.ofNat 64 n) (h8 : v.regs 8#4 = BitVec.ofNat 64 st) :
    (wide_run frodo_sa2_start v).regs 1#4 = BitVec.ofNat 64 (2 * n) ∧
      (wide_run frodo_sa2_start v).regs 10#4 = BitVec.ofNat 64 (3 * st) ∧
      (wide_run frodo_sa2_start v).regs 9#4 = out + BitVec.ofNat 64 (16 * n) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r] at *
  simp only [file16_read] at h7 h1 h8
  wide_eval frodo_sa2_start [h7, h1, h8, times, ← BitVec.ofNat_add]
  exact ⟨congrArg _ (by omega), congrArg _ (by omega),
    congrArg (out + BitVec.ofNat 64 ·) (by omega)⟩

private theorem sa2_end (v : wide_state) {a b d : Nat} (h7 : v.regs 7#4 = out + BitVec.ofNat 64 a)
    (h2 : v.regs 2#4 = rows + BitVec.ofNat 64 (ro + d)) (h6 : v.regs 6#4 = s + BitVec.ofNat 64 b)
    (h1 : v.regs 1#4 = BitVec.ofNat 64 d) :
    (wide_run frodo_sa2_end v).regs 7#4 = out + BitVec.ofNat 64 (a + d) ∧
      (wide_run frodo_sa2_end v).regs 2#4 = rows + BitVec.ofNat 64 ro ∧
      (wide_run frodo_sa2_end v).regs 6#4 = s + BitVec.ofNat 64 (b + 2 * d) ∧
      (wide_run frodo_sa2_end v).zf =
        some (decide (out + BitVec.ofNat 64 (a + d) = v.regs 9#4)) := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r] at *
  simp only [file16_read] at h7 h2 h6 h1
  rw [← Arm.add_ofNat_add_ofNat] at h2
  wide_eval frodo_sa2_end [h7, h2, h6, h1, BitVec.add_sub_cancel, times, and_true]
  simp only [Arm.add_ofNat_add_ofNat, and_self]

/-- The group adds to row `k` of the output the four rows times words `first` to `first + 3` of
row `k` of `S`. -/
theorem sa2_group (hg : sa2_regions c rr ws out s rows n len ro st) {o1 o2 o3 o4 first : Nat}
    (hf : first + 4 ≤ n) (v : wide_state) (h7 : v.regs 7#4 = out)
    (h6 : v.regs 6#4 = s + BitVec.ofNat 64 (2 * first))
    (h2 : v.regs 2#4 = rows + BitVec.ofNat 64 ro) (h1 : v.regs 1#4 = BitVec.ofNat 64 n)
    (h8 : v.regs 8#4 = BitVec.ofNat 64 st) :
    reaches c rr ws (.seq (.run frodo_sa2_start) <| .loop o1 o2 <| .seq (.run frodo_sa2_head) <|
        .seq (.loop o3 o4 <| .run frodo_sa2_step) <| .run frodo_sa2_end) v fun w =>
      agrees_outside [(out, 16 * n)] v.mem w.mem ∧ ∀ k j, k < 8 → j < n →
        load16 (out + BitVec.ofNat 64 (2 * (k * n + j))) w.mem =
          load16 (out + BitVec.ofNat 64 (2 * (k * n + j))) v.mem + bsum 4 fun r =>
            load16 (s + BitVec.ofNat 64 (2 * (k * n + first + r))) v.mem *
              load16 (rows + BitVec.ofNat 64 (ro + r * st + 2 * j)) v.mem := by
  obtain ⟨n0, n16, nlt, hlen⟩ := hg.size
  let I (p : Nat) (r : BitVec 4 → BitVec 64) (_ : BitVec 5 → BitVec 512) (m : Memory) : Prop :=
    r 7#4 = out + BitVec.ofNat 64 (2 * (2 * p * n)) ∧
      r 6#4 = s + BitVec.ofNat 64 (2 * (2 * p * n + first)) ∧ r 2#4 = rows + BitVec.ofNat 64 ro ∧
      r 1#4 = BitVec.ofNat 64 (2 * n) ∧ r 8#4 = BitVec.ofNat 64 st ∧
      r 10#4 = BitVec.ofNat 64 (3 * st) ∧ r 9#4 = out + BitVec.ofNat 64 (16 * n) ∧
      agrees_outside [(out, 16 * n)] v.mem m ∧
      (∀ k j, k < 2 * p → j < n → wd out m (2 * (k * n + j)) = wd out v.mem (2 * (k * n + j)) +
        bsum 4 fun r => wd s v.mem (2 * (k * n + first + r)) *
          wd rows v.mem (ro + r * st + 2 * j)) ∧
      ∀ i, i + 2 ≤ 16 * n → 2 * (2 * p * n) ≤ i → wd out m i = wd out v.mem i
  obtain ⟨s1, s10, s9⟩ := sa2_start v h7 h1 h8
  refine reaches_seq (M := fun y => I 0 y.regs y.zmm y.mem)
    (reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
      ⟨h7.trans (by simp), h6.trans (by simp), h2, s1, h8, s10, s9, agrees_outside_refl _ _,
        nofun, fun _ _ _ => rfl⟩)
    fun y _ hy => reaches_imp (reaches_loop (n := 4) I (by decide) ?_ hy)
      fun w _ hw => ⟨hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1⟩
  rintro p y hp ⟨i7, i6, i2, i1, i8, i10, i9, im, idone, irest⟩
  have hpn := Nat.mul_le_mul_right n (show 2 * p ≤ 6 by omega)
  have hsucc : 2 * (p + 1) * n = 2 * p * n + 2 * n := by rw [Nat.mul_add, Nat.add_mul]
  obtain ⟨e1, m1, r1, z1⟩ := sa2_head y i6 i1
  refine reaches_seq (M := fun x => x = wide_run frodo_sa2_head y)
    (reaches_run [] e1 ?_ nofun fun _ => rfl) ?_
  · exact inbounds_load_iff.2 ⟨inside_offset hg.read.2.1 (by omega), inbounds_load_iff.2
      ⟨inside_offset hg.read.2.1 (by omega), trace_within_nil _ _⟩⟩
  rintro _ - rfl
  refine reaches_seq (sa2_columns hg (a := 2 * (2 * p * n)) (by omega) _ z1 (r1 ▸ i7) (r1 ▸ i2)
    (r1 ▸ i1) (r1 ▸ i8) (r1 ▸ i10) (by rw [r1, upd_same, i7, Arm.add_ofNat_add_ofNat])) ?_
  rintro x hx ⟨x7, x2, xm, xi, xo⟩
  have hk : ∀ r ∈ [1#4, 6#4, 8#4, 9#4, 10#4], x.regs r = y.regs r := fun r hr =>
    (runs_keeps_gpr hx (by revert r; simp only [prog.keeps_gpr]; decide)).trans
      (wide_run_keeps_gpr (by revert r; decide) y)
  simp only [List.forall_mem_cons] at hk
  obtain ⟨k1, k6, k8, k9, k10, -⟩ := hk
  obtain ⟨r7, r2, r6, zf⟩ := sa2_end x x7 x2 (k6.trans i6) (k1.trans i1)
  rw [m1] at xm xi xo
  refine reaches_run (evs := []) [] rfl (trace_within_nil _ _) nofun fun _ =>
    ⟨⟨r7.trans ?_, r6.trans ?_, r2, k1.trans i1, k8.trans i8, k10.trans i10, k9.trans i9,
      agrees_outside_trans im xm, fun k j hk hj => ?_, fun i hi h =>
        (xo i hi (by omega)).trans (irest i hi (by omega))⟩, ?_⟩
  · congr 2; omega
  · congr 2; omega
  · by_cases hlt : k < 2 * p
    · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at this
      exact (xo _ (by omega) (by omega)).trans (idone k j hlt hj)
    · obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      have hb : 2 * ((2 * p + h) * n) = 2 * (2 * p * n) + 2 * n * h ∧ 2 * n * h ≤ 2 * n := by
        obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
        all_goals simp only [Nat.add_mul]; omega
      have h1 := xi h j (by omega) hj
      rw [show 2 * (2 * p * n) + 2 * n * h + 2 * j = 2 * ((2 * p + h) * n + j) by omega,
        irest _ (by omega) (by omega)] at h1
      refine h1.trans (congrArg _ (bsum_congr fun r hr => ?_))
      have := Nat.mul_le_mul_right st (Nat.le_of_lt_succ hr)
      rw [wd_kept im hg.apart.2 (by omega), wd_kept im hg.apart.1 (by omega)]
      congr 3; omega
  · rw [zf, k9, i9]
    obtain rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    all_goals exact same_offset out (by omega) (by omega) (by omega)

end FrodoAsm.X86
