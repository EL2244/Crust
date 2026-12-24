import Proof.Arm.Regions
import Proof.Arm.FrodoLabels
import Proof.Arm.FrodoLeaf
import Proof.Frodo.Sums

/-!
# `frodo_rows_as_mla`: `_CORRECT` and `_SAFE`

The routine multiplies four stored rows by the matrix of the table, eight columns a pass. Each row
has two sums, of the even and of the odd columns, which the last block adds and stores.
-/

namespace FrodoAsm.Arm

open trace_event Term FrodoAsm.Frodo

namespace Frodo.rows_as_mla

/-! ## The terms -/

/-- The register that points into row `r`. -/
private def rowReg (r : Nat) : Nat := if r = 0 then 1 else 4 + r

/-- The address of row `r` at the entry. -/
private def rowT : Nat → T
  | 0 => .x 1
  | r + 1 => .opx .add 0 (rowT r) (.x 2)

/-- The sum of parity `p` of row `r` after `m` columns of that parity. -/
private def macT (p r : Nat) : Nat → T
  | 0 => .q (24 + 4 * p + r)
  | m + 1 => .opq .mlah (2 * m + p) (macT p r m) (.ld true 4 (32 * (2 * m + p) + 16)) (.ld true r 0)

private def entryW : Want where
  xs := (0, .x 0) :: (3, .x 3) :: (4, .x 4) :: tab 4 fun r => (rowReg r, rowT r)
  qs := tab 8 fun i => (24 + i, .zeros)

private def passL : List Region :=
  [⟨.x 1, 0, 16, false⟩, ⟨.x 5, 0, 16, false⟩, ⟨.x 6, 0, 16, false⟩, ⟨.x 7, 0, 16, false⟩,
    ⟨.x 3, 0, 256, false⟩]

private def passW : Want where
  xs := (0, .x 0) :: (3, .addc (.x 3) 256) :: (4, .addc (.x 4) (W - 8)) ::
    tab 4 fun r => (rowReg r, .addc (.x (rowReg r)) 16)
  qs := tab 4 (fun r => (24 + r, macT 0 r 4)) ++ tab 4 fun r => (28 + r, macT 1 r 4)
  zf := [(.x 4, .c 8)]

private def exitL : List Region := [⟨.x 0, 0, 64, true⟩]

private def exitW : Want where
  cq := tab 4 fun r => (0, 16 * r, .opq .add16 0 (.q (24 + r)) (.q (28 + r)) .o)

private theorem entry_ok :
    passes (block dec [] frodo_rows_as_mla_words 0 at_loop) (entryW.leaf []) = true := by
  decide +kernel

private theorem pass_ok : passes (block dec passL frodo_rows_as_mla_words at_loop at_to_loop)
    (passW.leaf passL) = true := by
  decide +kernel

private theorem exit_ok :
    passes (block dec exitL frodo_rows_as_mla_words (at_to_loop + 1) at_return)
      (exitW.leaf exitL) = true := by
  decide +kernel

/-! ## Their values -/

private theorem eval_row (e : Env) {rows : BitVec 64} {stride : Nat} (h1 : e.regs 1#5 = rows)
    (h2 : e.regs 2#5 = BitVec.ofNat 64 stride) (r : Nat) :
    ((rowT r).eval e).x = rows + BitVec.ofNat 64 (r * stride + 16 * 0) := by
  induction r with
  | zero => simp [rowT, T.eval, h1]
  | succ r ih =>
    simp only [rowT, T.eval, FX.eval, ih, h2, BitVec.shiftLeft_zero, add_ofNat_add_ofNat,
      Nat.succ_mul, Nat.mul_zero, Nat.add_zero]

private theorem lane_mac (e : Env) {p : Nat} (hp : p < 2) (r : Nat) {k : Nat} (hk : k < 8)
    {m : Nat} (hm : m ≤ 4) :
    lane8 ((macT p r m).eval e).q k = lane8 (e.simd (BitVec.ofNat 5 (24 + 4 * p + r))) k +
      bsum m fun t => h16 e.mem (e.addrs.getD 4 0#64) (32 * (2 * t + p) + 16 + 2 * k) *
        h16 e.mem (e.addrs.getD r 0#64) (2 * (2 * t + p)) := by
  induction m with
  | zero => exact (BitVec.add_zero _).symm
  | succ m ih =>
    rw [macT, T.eval, FQ.lane8_mlah _ _ _ _ _ hk, ih (by omega), lane8_ld _ _ _ hk,
      lane8_ld _ _ _ (by omega), bsum_succ, BitVec.add_assoc, Nat.zero_add]

/-! ## The run -/

variable {out rows table : BitVec 64} {stride n pc : Nat}

private abbrev tops (out rows table : BitVec 64) (stride n : Nat) : List Top :=
  [⟨out, 64, true⟩, ⟨rows, 4 * stride, false⟩, ⟨table, 32 * n + 256, false⟩]

/-- The product of entry `[k,j]` of the table and entry `j` of row `r`. -/
private def prod (m : Memory) (rows table : BitVec 64) (stride r k j : Nat) : BitVec 16 :=
  h16 m table (32 * j + 16 + 2 * k) * h16 m rows (r * stride + 2 * j)

/-- The arguments of a call. -/
private def Args (out rows table : BitVec 64) (stride n : Nat) (_ : Unit) (s0 : St) : Prop :=
  s0.regs 0#5 = out ∧ s0.regs 1#5 = rows ∧ s0.regs 2#5 = BitVec.ofNat 64 stride ∧
    s0.regs 3#5 = table ∧ s0.regs 4#5 = BitVec.ofNat 64 n

/-- The state after `u` passes. -/
private structure Inv (out rows table : BitVec 64) (stride n u : Nat) (_ : Unit) (s0 s : St) :
    Prop where
  x0 : s.regs 0#5 = out
  x3 : s.regs 3#5 = table + BitVec.ofNat 64 (256 * u)
  x4 : s.regs 4#5 = BitVec.ofNat 64 (n - 8 * u)
  row : ∀ r, r < 4 →
    s.regs (BitVec.ofNat 5 (rowReg r)) = rows + BitVec.ofNat 64 (r * stride + 16 * u)
  sums : ∀ r k, r < 4 → k < 8 →
    lane8 (s.simd (BitVec.ofNat 5 (24 + r))) k + lane8 (s.simd (BitVec.ofNat 5 (28 + r))) k =
      bsum (8 * u) (prod s0.mem rows table stride r k)

/-- The state at the return. -/
private def Done (out rows table : BitVec 64) (stride n : Nat) (_ : Unit) (s0 s : St) : Prop :=
  ∀ r k, r < 4 → k < 8 →
    h16 s.mem out (16 * r + 2 * k) = bsum n (prod s0.mem rows table stride r k)

private theorem apart (hr : frodo_rows_as_mla_regions out rows table stride n pc) :
    Apart (tops out rows table stride n) (BitVec.ofNat 64 pc)
      (4 * frodo_rows_as_mla_words.length) := by
  have h1 := hr.stride_ge
  have h2 := hr.stride_le
  refine ⟨?_, ?_, ?_⟩
  · simp
    omega
  · simp [no_overlap_symm hr.rows_out, no_overlap_symm hr.table_out]
  · simpa [writable, ← length_bytes_of_words, frodo_rows_as_mla_mc] using hr.code_out

private theorem entry (hr : frodo_rows_as_mla_regions out rows table stride n pc) :
    Seg (tops out rows table stride n) (BitVec.ofNat 64 pc) frodo_rows_as_mla_words
      (ins (BitVec.ofNat 64 pc) 0) (Leaf fun g s0 s => s = s0 ∧ Args out rows table stride n g s0)
      (ins (BitVec.ofNat 64 pc) at_loop) (Leaf (Inv out rows table stride n 0)) := by
  refine Seg.leaf (apart hr) entry_ok [] ⟨rfl, nofun, .nil⟩ (fun _ _ _ _ => nofun) ?_
  rintro _ s0 _ s' - ⟨rfl, h0, h1, h2, h3, h4⟩ h
  have hx := h.got.x
  have hq := h.got.q
  simp only [entryW, List.forall_mem_cons, forall_mem_tab] at hx hq
  refine ⟨hx.1.trans h0, hx.2.1.trans (h3.trans (BitVec.add_zero _).symm), hx.2.2.1.trans h4,
    fun r hr => (hx.2.2.2 r hr).trans (eval_row _ h1 h2 r), fun r k hr _ => ?_⟩
  rw [hq r (by omega), show 28 + r = 24 + (4 + r) by omega, hq (4 + r) (by omega), lane8_zeros]
  rfl

private theorem pass (hr : frodo_rows_as_mla_regions out rows table stride n pc) {u : Nat}
    (hu : u < n / 8) :
    Seg (tops out rows table stride n) (BitVec.ofNat 64 pc) frodo_rows_as_mla_words
      (ins (BitVec.ofNat 64 pc) at_loop) (Leaf (Inv out rows table stride n u))
      (if u + 1 < n / 8 then ins (BitVec.ofNat 64 pc) at_loop
        else ins (BitVec.ofNat 64 pc) (at_to_loop + 1))
      (Leaf (Inv out rows table stride n (u + 1))) := by
  have h1 := hr.stride_ge
  have h2 := hr.stride_le
  have hn : n % 8 = 0 := by rcases hr.dim with h | h | h <;> omega
  refine Seg.leaf_bne (apart hr) pass_ok (by decide +kernel) _
    [(1, 0 * stride + 16 * u), (1, 1 * stride + 16 * u), (1, 2 * stride + 16 * u),
      (1, 3 * stride + 16 * u), (2, 256 * u)]
    ⟨rfl, by simp [passL, top]; omega, by simp [passL]⟩ ?_ ?_
  · intro _ s0 s h
    have r0 : s.regs 1#5 = _ := h.row 0 (by decide)
    have r1 : s.regs 5#5 = _ := h.row 1 (by decide)
    have r2 : s.regs 6#5 = _ := h.row 2 (by decide)
    have r3 : s.regs 7#5 = _ := h.row 3 (by decide)
    simp [passL, top, T.eval, St.env, h.x3, r0, r1, r2, r3]
  · intro _ s0 s s' hm hI h
    have hx := h.got.x
    have hq := h.got.q
    simp only [passW, List.forall_mem_cons, List.forall_mem_append, forall_mem_tab] at hx hq
    refine ⟨?_, hx.1.trans hI.x0, hx.2.1.trans ?_, hx.2.2.1.trans ?_,
      fun r hr => (hx.2.2.2 r hr).trans ?_, fun r k hr4 hk => ?_⟩
    · refine (h.got.zf _ (.head _)).trans ?_
      show s.regs 4#5 ≠ BitVec.ofNat 64 8 ↔ _
      rw [hI.x4, count_ne (by omega) (by decide)]
      omega
    · show s.regs 3#5 + _ = _
      rw [hI.x3, add_ofNat_add_ofNat, Nat.mul_succ]
    · show s.regs 4#5 + _ = _
      rw [hI.x4, count_down (by omega) (by decide), Nat.mul_succ, Nat.sub_sub]
    · show s.regs (BitVec.ofNat 5 (rowReg r)) + _ = _
      rw [hI.row r hr, add_ofNat_add_ofNat, Nat.mul_succ, Nat.add_assoc]
    · rw [hq.1 r hr4, hq.2 r hr4, lane_mac _ (by decide) r hk (Nat.le_refl 4),
        lane_mac _ (by decide) r hk (Nat.le_refl 4), bsum_block_succ', ← hI.sums r k hr4 hk,
        bsum_pairs 4, bsum_add_distrib]
      generalize he : s.env _ _ = e
      have hrow : e.addrs.getD r 0#64 = rows + BitVec.ofNat 64 (r * stride + 16 * u) := by
        subst he
        match r, hr4 with
        | 0, _ | 1, _ | 2, _ | 3, _ => rfl
      have htab : e.addrs.getD 4 0#64 = table + BitVec.ofNat 64 (256 * u) := he ▸ rfl
      have hrs : r * stride ≤ 3 * stride := Nat.mul_le_mul_right _ (by omega)
      have one (j : Nat) (hj : j < 8) : h16 e.mem (e.addrs.getD 4 0#64) (32 * j + 16 + 2 * k) *
          h16 e.mem (e.addrs.getD r 0#64) (2 * j) =
            prod s0.mem rows table stride r k (8 * u + j) := by
        rw [hrow, htab, h16_add, h16_add, prod, ← he,
          show 256 * u + (32 * j + 16 + 2 * k) = 32 * (8 * u + j) + 16 + 2 * k by omega,
          show r * stride + 16 * u + 2 * j = r * stride + 2 * (8 * u + j) by omega]
        exact congr (congrArg _ ((apart hr).unwritten16 hm (i := 2) (by simp) rfl
          (by simp [top]; omega))) ((apart hr).unwritten16 hm (i := 1) (by simp) rfl
          (by simp [top]; omega))
      rw [bsum_congr fun t ht => one (2 * t + 0) (by omega),
        bsum_congr fun t ht => one (2 * t + 1) (by omega), ← he]
      simp only [St.env, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceAdd]
      ac_rfl

private theorem exit (hr : frodo_rows_as_mla_regions out rows table stride n pc) :
    Seg (tops out rows table stride n) (BitVec.ofNat 64 pc) frodo_rows_as_mla_words
      (ins (BitVec.ofNat 64 pc) (at_to_loop + 1)) (Leaf (Inv out rows table stride n (n / 8)))
      (ins (BitVec.ofNat 64 pc) at_return) (Leaf (Done out rows table stride n)) := by
  have hn : 8 * (n / 8) = n := by rcases hr.dim with h | h | h <;> omega
  refine Seg.leaf (apart hr) exit_ok [(0, 0)] ⟨rfl, by simp [exitL, top], by simp [exitL]⟩ ?_ ?_
  · intro _ s0 s h
    simp [exitL, top, T.eval, St.env, h.x0]
  · intro _ s0 s s' _ hI h r k hr4 hk
    have hc := h.got.cell16 (mem_tab _ hr4) hk
    rw [T.eval, FQ.lane8_add16 _ _ _ _ _ hk] at hc
    have hs := hI.sums r k hr4 hk
    rw [hn] at hs
    rw [← hs, ← BitVec.add_zero out]
    exact hc

private theorem call (out rows table : BitVec 64) (stride n pc : Nat) (ra : BitVec 64) :
    ∃ E, frodo_rows_as_mla_regions out rows table stride n pc →
      Call (tops out rows table stride n) (BitVec.ofNat 64 pc) frodo_rows_as_mla_words ra
        (Args out rows table stride n) (Done out rows table stride n) E :=
  events_of_imp fun hr => Seg.leaf_call (apart hr) (by decide +kernel)
    (((entry hr).trans (Seg.loop (I := fun u => Leaf (Inv out rows table stride n u))
      (by rcases hr.dim with h | h | h <;> omega) fun _ hu => pass hr hu)).trans (exit hr)) ra

/-- The contract from the last state. -/
private theorem is_as_of_done (hr : frodo_rows_as_mla_regions out rows table stride n pc)
    {s0 s : St} (h : Done out rows table stride n () s0 s) {S : List (BitVec 8)}
    (hS : holds_operand .Mla (load_list table (32 * n + 256) s0.mem) S n) :
    is_as n (stored (load_list rows (4 * stride) s0.mem) stride) 0 4 S
      (load_list out 64 s.mem) := by
  have h1 := hr.stride_ge
  refine is_as_of (ofInt_stored _ _) fun r k hr4 hk => ?_
  have hrs : r * stride ≤ 3 * stride := Nat.mul_le_mul_right _ (by omega)
  rw [w16_eq_h16 _ _ (by omega), show 2 * (8 * r + k) = 16 * r + 2 * k by omega, h r k hr4 hk]
  refine bsum_congr fun j hj => ?_
  rw [Nat.zero_add, stored16_eq_h16 _ _ (by omega), ← holds_operand_mla.1 hS k j hk hj,
    w16_eq_h16 _ _ (by omega), prod, BitVec.mul_comm,
    show 2 * (16 * j + 8 + k) = 32 * j + 16 + 2 * k by omega]

end Frodo.rows_as_mla

theorem FRODO_ROWS_AS_MLA_SUBROUTINE_CORRECT (out rows table : BitVec 64) (stride n : Nat)
    (A Tb S : List (BitVec 8)) (pc : Nat) (stackpointer returnaddress : BitVec 64)
    (hal : aligned 16 stackpointer) (hr : frodo_rows_as_mla_regions out rows table stride n pc)
    (hS : holds_operand .Mla Tb S n) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_as_mla_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [out, rows, BitVec.ofNat 64 stride, table, BitVec.ofNat 64 n] st ∧
        load_list rows (4 * stride) (st.memory) = A ∧
        load_list table (32 * n + 256) (st.memory) = Tb)
      (fun st => st.PC = returnaddress ∧
        is_as n (stored A stride) 0 4 S (load_list out 64 (st.memory)))
      (frame [(out, 64)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono
    (fun _ h => ⟨⟨h.1, (Frodo.rows_as_mla.is_as_of_done hr h.2.2.2.2 hS :)⟩, h.2.2.2.1⟩)
    ((Frodo.rows_as_mla.call out rows table stride n pc returnaddress).choose_spec hr () st hcode
      hpc hal h30 hargs)

theorem FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat → BitVec 64 →
        List trace_event,
      ∀ (e : List trace_event) (out rows table : BitVec 64) (stride n pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_rows_as_mla_regions out rows table stride n pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_as_mla_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [out, rows, BitVec.ofNat 64 stride, table, BitVec.ofNat 64 n] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of out rows table stride n pc returnaddress ∧
              trace_within e2 [(out, 64), (rows, 4 * stride), (table, 32 * n + 256)]
                [(out, 64)])
          (frame [(out, 64)]) := by
  refine ⟨fun out rows table stride n pc ra =>
    (Frodo.rows_as_mla.call out rows table stride n pc ra).choose, ?_⟩
  rintro e out rows table stride n pc _ ra hal hr st ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, rfl, h.2.2.1⟩, h.2.2.2.1⟩)
    ((Frodo.rows_as_mla.call out rows table stride n pc ra).choose_spec hr () st hcode hpc hal h30
      hargs)

end FrodoAsm.Arm
