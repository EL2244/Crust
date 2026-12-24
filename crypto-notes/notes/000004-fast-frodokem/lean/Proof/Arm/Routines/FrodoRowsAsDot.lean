import Proof.Arm.Regions
import Proof.Arm.FrodoDot
import Proof.Arm.FrodoLabels

/-!
# `frodo_rows_as_dot`: `_CORRECT` and `_SAFE`

The routine multiplies four stored rows by the matrix of the table. A pass of its loop takes
sixteen entries of each row, cuts each into two signed bytes and adds their products with the bytes
of the table in sixteen vectors, which the end joins.
-/

namespace FrodoAsm.Arm

open trace_event

namespace RowsAsDot

open Term FrodoAsm.Frodo FrodoAsm.Arm.Frodo

/-! ## The terms of the blocks -/

/-- Registers that a block keeps. -/
private def keepx (l : List Nat) : List (Nat × T) := l.map fun i => (i, .x i)

/-- Vector `i` of the sums is over the high bytes. -/
private def high (i : Nat) : Bool := i / 2 % 2 == 1

/-- The low bytes, or the high bytes after adding 128, of sixteen entries of row `r`. -/
private def bytesT (r : Nat) (hi : Bool) : T :=
  if hi then
    .opq .uzp2b 0 (.opq .add16 0 (.ld true (1 + r) 0) (.q 12) (.c 0))
      (.opq .add16 0 (.ld true (1 + r) 16) (.q 12) (.c 0)) (.c 0)
  else .opq .uzp1b 0 (.ld true (1 + r) 0) (.ld true (1 + r) 16) (.c 0)

/-- Vector `i` of the sums after `q` groups of four columns of a pass. -/
private def accT (i : Nat) : Nat → T
  | 0 => .q (16 + i)
  | q + 1 =>
    .opq .sdot q (accT i q) (.ld true 0 (128 * q + 64 + 16 * (i % 2))) (bytesT (i / 4) (high i))

private def zeroT : T := .opq .movi 0 (.c 0) (.c 0) (.c 0)

private def nextT (a : T) : T := .opx .add 0 a (.x 2)

private def headL : List Region := [⟨.x 31, W - 64, 64, true⟩]

private def headW : Want where
  xs := [(0, .x 0), (1, .x 1), (3, .x 3), (4, .x 4), (5, nextT (.x 1)), (6, nextT (nextT (.x 1))),
    (7, nextT (nextT (nextT (.x 1)))), (31, .addc (.x 31) (W - 64))] ++ keepx (List.range' 18 13)
  qs := (12, .opq .dupxh 0 (.c 128) (.c 0) (.c 0)) :: (List.range 16).map fun i => (16 + i, zeroT)
  cx := (List.range 8).map fun i => (0, 8 * i, .opx .half 0 (.q (8 + i)) (.c 0))

private def bodyL : List Region :=
  [⟨.x 3, 0, 512, false⟩, ⟨.x 1, 0, 32, false⟩, ⟨.x 5, 0, 32, false⟩, ⟨.x 6, 0, 32, false⟩,
    ⟨.x 7, 0, 32, false⟩]

private def bodyW : Want where
  xs := [(0, .x 0), (1, .addc (.x 1) 32), (3, .addc (.x 3) 512), (4, .addc (.x 4) (W - 16)),
    (5, .addc (.x 5) 32), (6, .addc (.x 6) 32), (7, .addc (.x 7) 32), (31, .x 31)] ++
    keepx (List.range' 18 13)
  qs := (12, .q 12) :: (List.range 16).map fun i => (16 + i, accT i 4)
  zf := [(.x 4, .c 16)]

private def tailL : List Region := [⟨.x 31, 0, 64, false⟩, ⟨.x 0, 0, 64, true⟩]

private def tailW : Want where
  xs := [(31, .addc (.x 31) 64)] ++ keepx (List.range' 18 13)
  qs := (List.range 8).map fun i => (8 + i, .opq .zx 0 (.ld false 0 (8 * i)) (.c 0) (.c 0))
  cq := (List.range 4).map fun r => (1, 16 * r,
    join4 (.q (16 + (4 * r + 0))) (.q (16 + (4 * r + 1))) (.q (16 + (4 * r + 2 + 0)))
      (.q (16 + (4 * r + 2 + 1))) zeroT)

private theorem head_ok :
    passes (block dec headL frodo_rows_as_dot_words 0 rows_as_dot.at_loop) (headW.ok headL) =
      true := by decide +kernel

private theorem body_ok :
    passes (block dec bodyL frodo_rows_as_dot_words rows_as_dot.at_loop rows_as_dot.at_to_loop)
      (bodyW.ok bodyL) = true := by decide +kernel

private theorem tail_ok :
    passes (block dec tailL frodo_rows_as_dot_words (rows_as_dot.at_to_loop + 1)
      rows_as_dot.at_return) (tailW.ok tailL) = true := by decide +kernel

private theorem bytesT_eval (e : Env) (a : Nat → BitVec 16) (r : Nat) (hi : Bool)
    (h12 : ∀ t, t < 8 → lane8 (e.simd 12#5) t = 128#16)
    (h0 : ∀ t, t < 8 → lane8 ((T.ld true (1 + r) 0).eval e).q t = a t)
    (h1 : ∀ t, t < 8 → lane8 ((T.ld true (1 + r) 16).eval e).q t = a (8 + t)) (z : Nat)
    (hz : z < 16) : sx (laneB ((bytesT r hi).eval e).q z) = piece hi (a z) := by
  simp only [T.eval] at h0 h1
  cases hi <;>
    simp only [bytesT, piece, Bool.false_eq_true, ↓reduceIte, T.eval, laneB_uzp1b_lo _ _ _ _ z hz,
      laneB_uzp2b_hi _ _ _ _ z hz] <;> split
  next h => rw [h0 z h]
  next h => rw [h1 _ (by omega), show 8 + (z - 8) = z by omega]
  next h => rw [FQ.lane8_add16 _ _ _ _ z h, h0 z h, h12 z h]
  next h =>
    rw [FQ.lane8_add16 _ _ _ _ _ (by omega), h1 _ (by omega), h12 _ (by omega),
      show 8 + (z - 8) = z by omega]

private theorem accT_eval (e : Env) (i l : Nat) (hl : l < 4) (f g : Nat → BitVec 16)
    (hg : ∀ q c, q < 4 → c < 4 →
      sx (laneB ((T.ld true 0 (128 * q + 64 + 16 * (i % 2))).eval e).q (4 * l + c)) = g (4 * q + c))
    (hf : ∀ z, z < 16 → sx (laneB ((bytesT (i / 4) (high i)).eval e).q z) = f z) (q : Nat)
    (hq : q ≤ 4) : low ((accT i q).eval e).q l =
      low (e.simd (BitVec.ofNat 5 (16 + i))) l + bsum (4 * q) fun z => f z * g z := by
  induction q with
  | zero => exact (BitVec.add_zero _).symm
  | succ q ih =>
    refine (low_sdot q ((accT i q).eval e) _ _ l hl).trans ?_
    rw [ih (by omega), bsum_block_succ', BitVec.add_assoc]
    refine congrArg _ (congrArg _ (bsum_congr fun c hc => ?_))
    rw [hg q c (by omega) hc, hf _ (by omega), BitVec.mul_comm]

/-! ## The segments -/

variable {out rows table S ra : BitVec 64} {stride n pc : Nat}

private def tops (out rows table S : BitVec 64) (stride n : Nat) : List Top :=
  [⟨S, 64, true⟩, ⟨out, 64, true⟩, ⟨rows, 4 * stride, false⟩, ⟨table, 32 * n + 256, false⟩]

private theorem apart (hr : frodo_rows_as_dot_regions out rows table S stride n pc) :
    Apart (tops out rows table S stride n) (BitVec.ofNat 64 pc)
      (4 * frodo_rows_as_dot_words.length) := by
  have h1 := hr.stride_low
  have h2 := hr.stride_high
  refine ⟨?_, ?_, ?_⟩
  · simp only [tops, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    omega
  · simp only [tops, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, List.Pairwise.nil, and_true]
    exact ⟨⟨fun _ => hr.frame_out, fun _ => hr.frame_rows, fun _ => hr.frame_table⟩,
      ⟨fun _ => hr.out_rows, fun _ => hr.out_table⟩, nofun⟩
  · rw [← length_bytes_of_words]
    exact List.forall_mem_cons.2 ⟨hr.code_frame, List.forall_mem_cons.2 ⟨hr.code_out, nofun⟩⟩

/-- The registers at the entry. -/
private structure Entry (out rows table S ra : BitVec 64) (stride n : Nat) (s : St) : Prop where
  x0 : s.regs 0#5 = out
  x1 : s.regs 1#5 = rows
  x2 : s.regs 2#5 = BitVec.ofNat 64 stride
  x3 : s.regs 3#5 = table
  x4 : s.regs 4#5 = BitVec.ofNat 64 n
  x30 : s.regs 30#5 = ra
  x31 : s.regs 31#5 = S + 64#64

/-- The state after `u` passes. -/
private structure Inv (out rows table S ra : BitVec 64) (stride n u : Nat) (g : List (BitVec 8))
    (s0 s : St) : Prop where
  entry : Entry out rows table S ra stride n s0
  x0 : s.regs 0#5 = out
  x1 : s.regs 1#5 = rows + BitVec.ofNat 64 (0 * stride + 32 * u)
  x3 : s.regs 3#5 = table + BitVec.ofNat 64 (512 * u)
  x4 : s.regs 4#5 = BitVec.ofNat 64 (n - 16 * u)
  x5 : s.regs 5#5 = rows + BitVec.ofNat 64 (1 * stride + 32 * u)
  x6 : s.regs 6#5 = rows + BitVec.ofNat 64 (2 * stride + 32 * u)
  x7 : s.regs 7#5 = rows + BitVec.ofNat 64 (3 * stride + 32 * u)
  x31 : s.regs 31#5 = S
  kept : ∀ i, i ∈ List.range' 18 13 → s.regs (BitVec.ofNat 5 i) = s0.regs (BitVec.ofNat 5 i)
  saved : ∀ i, i < 8 → load64 (S + 0#64 + BitVec.ofNat 64 (8 * i)) s.mem =
    bits_at (s0.simd (BitVec.ofNat 5 (8 + i))) 0 64
  q12 : ∀ t, t < 8 → lane8 (s.simd 12#5) t = 128#16
  sums : Operand table s0.mem g n → ∀ i l, i < 16 → l < 4 →
    low (s.simd (BitVec.ofNat 5 (16 + i))) l = bsum (16 * u) fun j =>
      piece (high i) (stored16 (load_list rows (4 * stride) s0.mem) stride (i / 4) j) *
        w16 g ((4 * (i % 2) + l) * n + j)

private theorem head (hal : aligned 16 (S + 64#64))
    (hr : frodo_rows_as_dot_regions out rows table S stride n pc) :
    Seg (tops out rows table S stride n) (BitVec.ofNat 64 pc) frodo_rows_as_dot_words
      (ins (BitVec.ofNat 64 pc) 0) (fun _ s0 s => s = s0 ∧ Entry out rows table S ra stride n s0)
      (ins (BitVec.ofNat 64 pc) rows_as_dot.at_loop) (Inv out rows table S ra stride n 0) := by
  have hS : S + 64#64 + BitVec.ofNat 64 (W - 64) = S + 0#64 := by
    rw [BitVec.add_assoc]
    rfl
  refine Seg.block (apart hr) head_ok [(0, 0)]
    ⟨rfl, by simp [headL, top, tops], by simp [headL]⟩ ?_ ?_
  · rintro g s0 s - ⟨rfl, h⟩
    refine ⟨h.x31 ▸ hal, List.forall_mem_cons.2 ⟨?_, nofun⟩⟩
    exact (hS.symm.trans (by rw [← h.x31]) :)
  · rintro g s0 s σ s' - ⟨rfl, h⟩ hc ha
    obtain ⟨hx, hq, hcx, -, -⟩ := ha.got hc
    simp only [headW, keepx, nextT, zeroT, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_map, List.mem_range, T.eval, St.env, FX.eval, BitVec.shiftLeft_zero, h.x0,
      h.x1, h.x2, h.x3, h.x4, h.x31, add_ofNat_add_ofNat] at hx hq hcx
    obtain ⟨⟨x0, x1, x3, x4, x5, x6, x7, x31, -⟩, hk⟩ := hx
    refine ⟨h, x0, ?_, ?_, x4, ?_, ?_, ?_, ?_, hk, hcx, fun t ht => ?_, fun _ i l hi _ => ?_⟩
    · rw [x1, Nat.zero_mul, BitVec.add_zero]
    · rw [x3, BitVec.add_zero]
    · rw [x5, show 1 * stride + 32 * 0 = stride by omega]
    · rw [x6, show 2 * stride + 32 * 0 = stride + stride by omega]
    · rw [x7, show 3 * stride + 32 * 0 = stride + stride + stride by omega]
    · rw [x31]
      exact BitVec.add_zero S
    · rw [hq.1, FQ.lane8_dupxh _ _ _ _ t ht]
      rfl
    · rw [hq.2 i hi, movi_zero, low_zero]
      rfl

private theorem pass (hal : aligned 16 S)
    (hr : frodo_rows_as_dot_regions out rows table S stride n pc) (u : Nat) (hu : u < n / 16) :
    Seg (tops out rows table S stride n) (BitVec.ofNat 64 pc) frodo_rows_as_dot_words
      (ins (BitVec.ofNat 64 pc) rows_as_dot.at_loop) (Inv out rows table S ra stride n u)
      (if u + 1 < n / 16 then ins (BitVec.ofNat 64 pc) rows_as_dot.at_loop
        else ins (BitVec.ofNat 64 pc) (rows_as_dot.at_to_loop + 1))
      (Inv out rows table S ra stride n (u + 1)) := by
  have h1 := hr.stride_low
  have h2 := hr.stride_high
  have hn : n % 16 = 0 := by rcases hr.dim with h | h | h <;> omega
  refine (Seg.block (apart hr) body_ok [(3, 512 * u), (2, 0 * stride + 32 * u),
    (2, 1 * stride + 32 * u), (2, 2 * stride + 32 * u), (2, 3 * stride + 32 * u)]
    ⟨rfl, ?_, by simp [bodyL]⟩ ?_ ?_).trans (Seg.bne (apart hr) (by decide +kernel) _)
  · simp [bodyL, top, tops]
    omega
  · intro g s0 s _ h
    refine ⟨h.x31 ▸ hal, ?_⟩
    simp only [bodyL, List.zip_cons_cons, List.forall_mem_cons, T.eval, St.env, h.x1, h.x3, h.x5,
      h.x6, h.x7, BitVec.add_zero]
    exact ⟨rfl, rfl, rfl, rfl, rfl, nofun⟩
  · intro g s0 s σ s' hm h hc ha
    obtain ⟨hx, hq, -, -, hz⟩ := ha.got hc
    have hmem : s'.mem = s.mem := eq_of_agrees_outside_nil ha.outside
    simp only [bodyW, keepx, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range] at hx hq hz
    simp only [T.eval, St.env, h.x0, h.x1, h.x3, h.x4, h.x5, h.x6, h.x7, h.x31,
      add_ofNat_add_ofNat] at hx hz
    obtain ⟨⟨x0, x1, x3, x4, x5, x6, x7, x31, -⟩, hk⟩ := hx
    refine ⟨?_, h.entry, x0, x1, x3, ?_, x5, x6, x7, x31, fun i hi => (hk i hi).trans (h.kept i hi),
      hmem ▸ h.saved, fun t ht => ?_, fun hD i l hi hl => ?_⟩
    · rw [hz.1, count_ne (by omega) (by decide)]
      omega
    · rw [x4, count_down (by omega) (by decide), Nat.sub_sub, Nat.mul_succ]
    · rw [hq.1]
      exact h.q12 t ht
    · have ht : load_list table (32 * n + 256) s.mem =
          load_list table (32 * n + 256) s0.mem :=
        (apart hr).unwritten_list hm (i := 3) (by simp [tops]) rfl
      have hrows : load_list rows (4 * stride) s.mem =
          load_list rows (4 * stride) s0.mem :=
        (apart hr).unwritten_list hm (i := 2) (by simp [tops]) rfl
      have hD' : Operand table s.mem g n := ⟨hD.len, hD.small, by rw [ht]; exact hD.holds⟩
      have hrow : ∀ r off j t, r < 4 → off ≤ 16 → t < 8 → off = 2 * j →
          lane8 ((T.ld true (1 + r) off).eval (s.env (tops out rows table S stride n)
            [(3, 512 * u), (2, 0 * stride + 32 * u), (2, 1 * stride + 32 * u),
              (2, 2 * stride + 32 * u), (2, 3 * stride + 32 * u)])).q t =
          stored16 (load_list rows (4 * stride) s0.mem) stride r (16 * u + (j + t)) := by
        intro r off j t hr4 hoff ht8 hj
        have hle : r * stride ≤ 3 * stride := Nat.mul_le_mul_right _ (by omega)
        rw [← hrows, ← Nat.add_assoc, ← lane8_load_stored rows s.mem
          (off := r * stride + 32 * u + off) ht8 (by omega) (by omega), ← add_ofNat_add_ofNat]
        obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        all_goals rfl
      rw [hq.2 i hi, bsum_block_succ', ← h.sums hD i l hi hl]
      refine accT_eval _ i l hl _ _ (fun q c hq hc => ?_) (bytesT_eval _ _ _ _ h.q12
        (fun t ht => ?_) fun t ht => hrow _ 16 8 t (by omega) (by omega) ht rfl) 4 (Nat.le_refl 4)
      · rw [show 16 * u + (4 * q + c) = 4 * (4 * u + q) + c by omega,
          ← hD'.byte (off := 512 * u + (128 * q + 64 + 16 * (i % 2))) (by omega) (by omega)
            (by omega) hl hc, ← add_ofNat_add_ofNat]
        rfl
      · rw [hrow _ 0 0 t (by omega) (by omega) ht rfl, Nat.zero_add]

private theorem tail (hal : aligned 16 S)
    (hr : frodo_rows_as_dot_regions out rows table S stride n pc) :
    Seg (fin := true) (tops out rows table S stride n) (BitVec.ofNat 64 pc) frodo_rows_as_dot_words
      (ins (BitVec.ofNat 64 pc) (rows_as_dot.at_to_loop + 1))
      (Inv out rows table S ra stride n (n / 16)) ra fun g s0 s => Kept s0 s ∧
        (Operand table s0.mem g n →
          is_as n (FrodoAsm.Frodo.stored (load_list rows (4 * stride) s0.mem) stride) 0 4 g
            (load_list out 64 s.mem)) := by
  have hn : 16 * (n / 16) = n := by rcases hr.dim with h | h | h <;> omega
  refine (Seg.block (apart hr) tail_ok [(0, 0), (1, 0)]
    ⟨rfl, by simp [tailL, top, tops], by simp [tailL]⟩ ?_ ?_).trans
    (Seg.ret (apart hr) (by decide +kernel) ra)
  · intro g s0 s _ h
    refine ⟨h.x31 ▸ hal, ?_⟩
    simp only [tailL, List.zip_cons_cons, List.forall_mem_cons, T.eval, St.env, h.x0, h.x31]
    exact ⟨rfl, rfl, nofun⟩
  · intro g s0 s σ s' hm h hc ha
    obtain ⟨hx, hq, -, hcq, -⟩ := ha.got hc
    simp only [tailW, keepx, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range] at hx hq hcq
    have hk : ∀ i, i ∈ List.range' 18 13 → s'.regs (BitVec.ofNat 5 i) = _ :=
      fun i hi => (hx.2 i hi).trans (h.kept i hi)
    refine ⟨(hk 30 (by decide)).trans h.entry.x30, ⟨fun i hi => ?_, fun i h8 h15 => ?_⟩,
      fun hD => is_as_of (ofInt_stored _ _) fun r k hr4 hk8 => ?_⟩
    · by_cases h31 : i = 31#5
      · rw [h31, hx.1.1, h.entry.x31, ← h.x31]
        rfl
      · have := hk i.toNat (List.mem_range'_1.2 (by bv_omega))
        rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    · have h1 := hq (i.toNat - 8) (by omega)
      have h2 := h.saved (i.toNat - 8) (by omega)
      rw [show 8 + (i.toNat - 8) = i.toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        at h1 h2
      rw [h1, ← h2]
      exact half_zx _
    · have h1 : load128 (out + 0#64 + BitVec.ofNat 64 (16 * r)) s'.mem = _ := hcq r hr4
      rw [BitVec.add_zero] at h1
      rw [← lane8_load_w16 out s'.mem (off := 16 * r) hk8 (by omega) (by omega), h1]
      refine (lane8_join4 _ (fun c => .q (16 + (4 * r + c))) (fun c => .q (16 + (4 * r + 2 + c)))
        zeroT k hk8).trans ?_
      have l0 := h.sums hD (4 * r + k / 4) (k % 4) (by omega) (by omega)
      have l1 := h.sums hD (4 * r + 2 + k / 4) (k % 4) (by omega) (by omega)
      rw [hn, show high (4 * r + k / 4) = false by simp only [high, beq_eq_false_iff_ne]; omega,
        show (4 * r + k / 4) / 4 = r by omega,
        show 4 * ((4 * r + k / 4) % 2) + k % 4 = k by omega] at l0
      rw [hn, show high (4 * r + 2 + k / 4) = true by simp only [high, beq_iff_eq]; omega,
        show (4 * r + 2 + k / 4) / 4 = r by omega,
        show 4 * ((4 * r + 2 + k / 4) % 2) + k % 4 = k by omega] at l1
      rw [Nat.zero_add, bsum_pieces, ← l0, ← l1]
      simp only [zeroT, T.eval, St.env, movi_zero, lane8_zero, BitVec.add_zero]

private theorem call {sp : BitVec 64} (hal : aligned 16 sp)
    (hr : frodo_rows_as_dot_regions out rows table (sp - 64#64) stride n pc) (ra : BitVec 64) :
    ∃ E : List trace_event, ∀ (g : List (BitVec 8)) (s : ArmState),
      aligned_holds_code s (BitVec.ofNat 64 pc) frodo_rows_as_dot_mc →
      s.PC = BitVec.ofNat 64 pc → (s.registers 31#5) = sp → (s.registers 30#5) = ra →
      passes_args [out, rows, BitVec.ofNat 64 stride, table, BitVec.ofNat 64 n] s →
      returns_with arm Model.Arm.at_ret (fun s' => s'.PC = ra ∧ s'.events = E ++ s.events ∧
        trace_within E
          [(sp - 64#64, 64), (out, 64), (rows, 4 * stride), (table, 32 * n + 256)]
          [(sp - 64#64, 64), (out, 64)] ∧
        (frame [(sp - 64#64, 64), (out, 64)]) s s' ∧
        (Operand table s.memory g n →
          is_as n (FrodoAsm.Frodo.stored (load_list rows (4 * stride) s.memory) stride) 0 4 g
            (load_list out 64 s'.memory))) s := by
  have hS := BitVec.sub_add_cancel sp 64#64
  have hal' := aligned_16_sub hal 64 (by decide)
  have hk : 0 < n / 16 := by rcases hr.dim with h | h | h <;> omega
  have h := ((head (ra := ra) (by rw [hS]; exact hal) hr).trans
    (Seg.loop hk (pass hal' hr))).trans (tail hal' hr)
  obtain ⟨E, hE⟩ := Seg.call (apart hr) h
  refine ⟨E, fun g s hc hp hsp h30 hargs => ?_⟩
  simp only [arm_sim, passes_args] at hargs
  obtain ⟨h0, h1, h2, h3, h4⟩ := hargs
  exact returns_with_mono (fun s' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    (hE g _ hc hp ⟨h0, h1, h2, h3, h4, h30, (hsp.trans hS.symm :)⟩)

end RowsAsDot

open FrodoAsm.Frodo

theorem FRODO_ROWS_AS_DOT_SUBROUTINE_CORRECT (out rows table : BitVec 64) (stride n : Nat)
    (rows_in table_in s : List (BitVec 8)) (pc : Nat) (stackpointer returnaddress : BitVec 64)
    (hal : aligned 16 stackpointer)
    (hr : frodo_rows_as_dot_regions out rows table (stackpointer - 64#64) stride n pc)
    (hlen : s.length = 16 * n) (hsmall : all_small s) (htable : holds_operand .Dot table_in s n) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_as_dot_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [out, rows, BitVec.ofNat 64 stride, table, BitVec.ofNat 64 n] st ∧
        load_list rows (4 * stride) (st.memory) = rows_in ∧
        load_list table (32 * n + 256) (st.memory) = table_in)
      (fun st => st.PC = returnaddress ∧
        is_as n (stored rows_in stride) 0 4 s (load_list out 64 (st.memory)))
      (frame [(stackpointer - 64#64, 64), (out, 64)]) := by
  rintro st ⟨hcode, hpc, hsp, h30, hargs, rfl, rfl⟩
  obtain ⟨E, hE⟩ := RowsAsDot.call hal hr returnaddress
  exact returns_with_mono (fun _ h => ⟨⟨h.1, h.2.2.2.2 ⟨hlen, hsmall, htable⟩⟩, h.2.2.2.1⟩)
    (hE s st hcode hpc hsp h30 hargs)

theorem FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat → BitVec 64 → BitVec 64 →
        List trace_event,
      ∀ (e : List trace_event) (out rows table : BitVec 64) (stride n pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_rows_as_dot_regions out rows table (stackpointer - 64#64) stride n pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_as_dot_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [out, rows, BitVec.ofNat 64 stride, table, BitVec.ofNat 64 n] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of out rows table stride n pc stackpointer returnaddress ∧
              trace_within e2
                [(stackpointer - 64#64, 64), (out, 64), (rows, 4 * stride), (table, 32 * n + 256)]
                [(stackpointer - 64#64, 64), (out, 64)])
          (frame [(stackpointer - 64#64, 64), (out, 64)]) := by
  classical
  refine ⟨fun out rows table stride n pc sp ra =>
    if h : aligned 16 sp ∧ frodo_rows_as_dot_regions out rows table (sp - 64#64) stride n pc then
      Classical.choose (RowsAsDot.call h.1 h.2 ra) else [], ?_⟩
  rintro e out rows table stride n pc sp ra hal hr st ⟨hcode, hpc, hsp, h30, hargs, rfl⟩
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, by simp only [dite_eq_left (And.intro hal hr)],
    h.2.2.1⟩, h.2.2.2.1⟩)
    (Classical.choose_spec (RowsAsDot.call hal hr ra) [] st hcode hpc hsp h30 hargs)

end FrodoAsm.Arm
