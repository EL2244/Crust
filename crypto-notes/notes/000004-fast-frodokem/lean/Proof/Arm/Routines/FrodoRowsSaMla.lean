import Proof.Arm.Regions
import Proof.Arm.FrodoLabels
import Proof.Arm.FrodoLeaf
import Proof.Frodo.Sums

/-!
# `frodo_rows_sa_mla`: `_CORRECT` and `_SAFE`

The routine adds to tiles the product of columns of the table's matrix with stored rows. A pass of
the outer loop loads two tiles, adds the products of two rows in each pass of the inner loop, and
stores the tiles.
-/

namespace FrodoAsm.Arm

open trace_event Term FrodoAsm.Frodo

namespace Frodo.rows_sa_mla

/-! ## The terms -/

private def loadL : List Region := [⟨.x 0, 0, 256, false⟩]

private def loadW : Want where
  xs := (6, .x 1) :: (10, .x 3) :: (11, .x 5) :: tab 6 fun i => (i, .x i)
  qs := tab 16 fun i => (16 + i, .ld true 0 (16 * i))

private def rowL : List Region :=
  [⟨.x 10, 0, 64, false⟩, ⟨.x 6, 0, 32, false⟩, ⟨.opx .add 0 (.x 6) (.x 2), 0, 32, false⟩]

private def rowW : Want where
  xs := (6, .opx .add 0 (.opx .add 0 (.x 6) (.x 2)) (.x 2)) :: (10, .addc (.x 10) 64) ::
    (11, .addc (.x 11) (W - 2)) :: tab 6 fun i => (i, .x i)
  qs := tab 16 fun i => (16 + i, .opq .mlah (i % 8)
    (.opq .mlah (i % 8) (.q (16 + i)) (.ld true 1 (16 * (i / 8))) (.ld true 0 16))
    (.ld true 2 (16 * (i / 8))) (.ld true 0 48))
  zf := [(.x 11, .c 2)]

private def storeL : List Region := [⟨.x 0, 0, 256, true⟩]

private def storeW : Want where
  xs := [(0, .addc (.x 0) 256), (1, .addc (.x 1) 32), (2, .x 2), (3, .x 3),
    (4, .addc (.x 4) (W - 16)), (5, .x 5)]
  cq := tab 16 fun i => (0, 16 * i, .q (16 + i))
  zf := [(.x 4, .c 16)]

private theorem entry_ok : passes (block dec [] frodo_rows_sa_mla_words 0 at_column)
    (Want.leaf { xs := tab 6 fun i => (i, .x i) } []) = true := by
  decide +kernel

private theorem load_ok : passes (block dec loadL frodo_rows_sa_mla_words at_column at_row)
    (loadW.leaf loadL) = true := by
  decide +kernel

private theorem row_ok : passes (block dec rowL frodo_rows_sa_mla_words at_row at_to_row)
    (rowW.leaf rowL) = true := by
  decide +kernel

private theorem store_ok :
    passes (block dec storeL frodo_rows_sa_mla_words (at_to_row + 1) at_to_column)
      (storeW.leaf storeL) = true := by
  decide +kernel

/-! ## The run -/

variable {out rows table : BitVec 64} {stride first n count pc : Nat}

private abbrev tops (out rows table : BitVec 64) (stride n count : Nat) : List Top :=
  [⟨out, 16 * n, true⟩, ⟨rows, count * stride, false⟩, ⟨table, 32 * n + 256, false⟩]

/-- Lane `l` of vector `i` of the tiles of pass `c`, with the products of `m` rows added. -/
private def val (m0 : Memory) (out rows table : BitVec 64) (stride first c i l m : Nat) :
    BitVec 16 :=
  h16 m0 out (256 * c + (16 * i + 2 * l)) + bsum m fun r =>
    h16 m0 rows (r * stride + 32 * c + (16 * (i / 8) + 2 * l)) *
      h16 m0 table (32 * (first + r) + 16 + 2 * (i % 8))

/-- The arguments of a call. -/
private def Args (out rows table : BitVec 64) (stride first n count : Nat) (_ : Unit) (s0 : St) :
    Prop :=
  s0.regs 0#5 = out ∧ s0.regs 1#5 = rows ∧ s0.regs 2#5 = BitVec.ofNat 64 stride ∧
    s0.regs 3#5 = table + BitVec.ofNat 64 (32 * first) ∧ s0.regs 4#5 = BitVec.ofNat 64 n ∧
    s0.regs 5#5 = BitVec.ofNat 64 count

/-- The state after `c` passes of the outer loop. -/
private structure Col (out rows table : BitVec 64) (stride first n count c : Nat) (_ : Unit)
    (s0 s : St) : Prop where
  x0 : s.regs 0#5 = out + BitVec.ofNat 64 (256 * c)
  x1 : s.regs 1#5 = rows + BitVec.ofNat 64 (32 * c)
  x2 : s.regs 2#5 = BitVec.ofNat 64 stride
  x3 : s.regs 3#5 = table + BitVec.ofNat 64 (32 * first)
  x4 : s.regs 4#5 = BitVec.ofNat 64 (n - 16 * c)
  x5 : s.regs 5#5 = BitVec.ofNat 64 count
  done : ∀ d i l, d < c → i < 16 → l < 8 → h16 s.mem out (256 * d + (16 * i + 2 * l)) =
    val s0.mem out rows table stride first d i l count
  rest : ∀ off, 256 * c ≤ off → off + 2 ≤ 16 * n → h16 s.mem out off = h16 s0.mem out off

/-- The state after `v` passes of the inner loop in pass `c` of the outer one. -/
private structure Row (out rows table : BitVec 64) (stride first n count c v : Nat) (g : Unit)
    (s0 s : St) : Prop where
  col : Col out rows table stride first n count c g s0 s
  x6 : s.regs 6#5 = rows + BitVec.ofNat 64 (2 * v * stride + 32 * c)
  x10 : s.regs 10#5 = table + BitVec.ofNat 64 (32 * first + 64 * v)
  x11 : s.regs 11#5 = BitVec.ofNat 64 (count - 2 * v)
  sums : ∀ i l, i < 16 → l < 8 → lane8 (s.simd (BitVec.ofNat 5 (16 + i))) l =
    val s0.mem out rows table stride first c i l (2 * v)

/-- A block that keeps the arguments and the tiles keeps `Col`. -/
private theorem Col.keep {c : Nat} {g : Unit} {s0 s s' : St} (hc : 16 * c ≤ n)
    (h : Col out rows table stride first n count c g s0 s)
    (hx : ∀ i, i < 6 → s'.regs (BitVec.ofNat 5 i) = s.regs (BitVec.ofNat 5 i))
    (hm : ∀ off, off + 2 ≤ 16 * n → h16 s'.mem out off = h16 s.mem out off) :
    Col out rows table stride first n count c g s0 s' :=
  ⟨(hx 0 (by decide)).trans h.x0, (hx 1 (by decide)).trans h.x1, (hx 2 (by decide)).trans h.x2,
    (hx 3 (by decide)).trans h.x3, (hx 4 (by decide)).trans h.x4, (hx 5 (by decide)).trans h.x5,
    fun d i l hd hi hl => (hm _ (by omega)).trans (h.done d i l hd hi hl),
    fun off h1 h2 => (hm off h2).trans (h.rest off h1 h2)⟩

private theorem apart (hr : frodo_rows_sa_mla_regions out rows table stride first n count pc) :
    Apart (tops out rows table stride n count) (BitVec.ofNat 64 pc)
      (4 * frodo_rows_sa_mla_words.length) := by
  have h1 := hr.stride_ge
  have h2 := hr.stride_le
  have h3 := Nat.mul_le_mul hr.count_le h2
  refine ⟨?_, ?_, ?_⟩
  · simp
    omega
  · simp [no_overlap_symm hr.rows_out, no_overlap_symm hr.table_out]
  · simpa [writable, ← length_bytes_of_words, frodo_rows_sa_mla_mc] using hr.code_out

private theorem entry (hr : frodo_rows_sa_mla_regions out rows table stride first n count pc) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_mla_words
      (ins (BitVec.ofNat 64 pc) 0)
      (Leaf fun g s0 s => s = s0 ∧ Args out rows table stride first n count g s0)
      (ins (BitVec.ofNat 64 pc) at_column) (Leaf (Col out rows table stride first n count 0)) := by
  refine Seg.leaf (apart hr) entry_ok [] ⟨rfl, nofun, .nil⟩ (fun _ _ _ _ => nofun) ?_
  rintro _ s0 _ s' - ⟨rfl, h0, h1, h2, h3, h4, h5⟩ h
  exact Col.keep (Nat.zero_le n) ⟨h0.trans (BitVec.add_zero _).symm,
    h1.trans (BitVec.add_zero _).symm, h2, h3, h4, h5, nofun, fun _ _ _ => rfl⟩
    (forall_mem_tab.1 h.got.x) fun off ho => h.kept 0 off (by simp) ho nofun

private theorem load (hr : frodo_rows_sa_mla_regions out rows table stride first n count pc)
    {c : Nat} (hc : c < n / 16) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_mla_words
      (ins (BitVec.ofNat 64 pc) at_column) (Leaf (Col out rows table stride first n count c))
      (ins (BitVec.ofNat 64 pc) at_row) (Leaf (Row out rows table stride first n count c 0)) := by
  refine Seg.leaf (apart hr) load_ok [(0, 256 * c)]
    ⟨rfl, by simp [loadL, top]; omega, by simp [loadL]⟩ ?_ ?_
  · intro _ s0 s h
    simp [loadL, top, T.eval, St.env, h.x0]
  · intro _ s0 s s' _ hI h
    have hx := h.got.x
    have hq := h.got.q
    simp only [loadW, List.forall_mem_cons, forall_mem_tab] at hx hq
    refine ⟨hI.keep (by omega) hx.2.2.2 fun off ho => h.kept 0 off (by simp) ho (by simp [loadL]),
      hx.1.trans (hI.x1.trans (by simp)), hx.2.1.trans hI.x3, hx.2.2.1.trans hI.x5,
      fun i l hi hl => ?_⟩
    rw [hq i hi, lane8_ld _ _ _ hl]
    exact ((h16_add _ _ _ _).trans (hI.rest _ (by omega) (by omega))).trans
      (BitVec.add_zero _).symm

private theorem row (hr : frodo_rows_sa_mla_regions out rows table stride first n count pc)
    {c v : Nat} (hc : c < n / 16) (hv : v < count / 2) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_mla_words
      (ins (BitVec.ofNat 64 pc) at_row) (Leaf (Row out rows table stride first n count c v))
      (if v + 1 < count / 2 then ins (BitVec.ofNat 64 pc) at_row
        else ins (BitVec.ofNat 64 pc) (at_to_row + 1))
      (Leaf (Row out rows table stride first n count c (v + 1))) := by
  have h1 := hr.stride_ge
  have h2 := hr.count_le
  have h3 := hr.count_four
  have h4 := hr.last_le
  have h5 : 2 * v * stride + stride + stride ≤ count * stride := by
    rw [← Nat.succ_mul, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine Seg.leaf_bne (apart hr) row_ok (by decide +kernel) _
    [(2, 32 * first + 64 * v), (1, 2 * v * stride + 32 * c), (1, 2 * v * stride + 32 * c + stride)]
    ⟨rfl, by simp [rowL, top]; omega, by simp [rowL]⟩ ?_ ?_
  · intro _ s0 s h
    simp [rowL, top, T.eval, FX.eval, St.env, h.x6, h.x10, h.col.x2, add_ofNat_add_ofNat]
  · intro _ s0 s s' hm hI h
    have hx := h.got.x
    have hq := h.got.q
    simp only [rowW, List.forall_mem_cons, forall_mem_tab] at hx hq
    refine ⟨?_, hI.col.keep (by omega) hx.2.2.2 fun off ho =>
      h.kept 0 off (by simp) ho (by simp [rowL]), hx.1.trans ?_, hx.2.1.trans ?_,
      hx.2.2.1.trans ?_, fun i l hi hl => ?_⟩
    · refine (h.got.zf _ (.head _)).trans ?_
      show s.regs 11#5 ≠ BitVec.ofNat 64 2 ↔ _
      rw [hI.x11, count_ne (by omega) (by decide)]
      omega
    · show s.regs 6#5 + s.regs 2#5 <<< 0 + s.regs 2#5 <<< 0 = _
      rw [hI.x6, hI.col.x2, BitVec.shiftLeft_zero, add_ofNat_add_ofNat, add_ofNat_add_ofNat,
        Nat.mul_succ, Nat.add_mul]
      congr 2
      omega
    · show s.regs 10#5 + _ = _
      rw [hI.x10, add_ofNat_add_ofNat, Nat.mul_succ, Nat.add_assoc]
    · show s.regs 11#5 + _ = _
      rw [hI.x11, count_down (by omega) (by decide), Nat.mul_succ, Nat.sub_sub]
    · have hk : i % 8 < 8 := by omega
      have hrow (off : Nat) (ho : off + 2 ≤ count * stride) :
          h16 s.mem rows off = h16 s0.mem rows off :=
        (apart hr).unwritten16 hm (i := 1) (by simp) rfl ho
      have htab (off : Nat) (ho : off + 2 ≤ 32 * n + 256) :
          h16 s.mem table off = h16 s0.mem table off :=
        (apart hr).unwritten16 hm (i := 2) (by simp) rfl ho
      rw [hq i hi, T.eval, FQ.lane8_mlah _ _ _ _ _ hl, lane8_ld _ _ _ hl, lane8_ld _ _ _ hk, T.eval,
        FQ.lane8_mlah _ _ _ _ _ hl, lane8_ld _ _ _ hl, lane8_ld _ _ _ hk]
      show lane8 (s.simd _) l +
        h16 s.mem (rows + BitVec.ofNat 64 _) _ * h16 s.mem (table + BitVec.ofNat 64 _) _ +
        h16 s.mem (rows + BitVec.ofNat 64 _) _ * h16 s.mem (table + BitVec.ofNat 64 _) _ = _
      rw [hI.sums i l hi hl, h16_add, h16_add, h16_add, h16_add, hrow _ (by omega),
        hrow _ (by omega), htab _ (by omega), htab _ (by omega), val, val, Nat.mul_succ,
        bsum_succ, bsum_succ, ← BitVec.add_assoc, ← BitVec.add_assoc, Nat.succ_mul (2 * v),
        Nat.add_right_comm (2 * v * stride) stride,
        show 32 * (first + 2 * v) + 16 + 2 * (i % 8) = 32 * first + 64 * v + (16 + 2 * (i % 8)) by
          omega,
        show 32 * (first + (2 * v + 1)) + 16 + 2 * (i % 8) =
          32 * first + 64 * v + (48 + 2 * (i % 8)) by omega]

private theorem store (hr : frodo_rows_sa_mla_regions out rows table stride first n count pc)
    {c : Nat} (hc : c < n / 16) :
    Seg (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_mla_words
      (ins (BitVec.ofNat 64 pc) (at_to_row + 1))
      (Leaf (Row out rows table stride first n count c (count / 2)))
      (if c + 1 < n / 16 then ins (BitVec.ofNat 64 pc) at_column
        else ins (BitVec.ofNat 64 pc) at_return)
      (Leaf (Col out rows table stride first n count (c + 1))) := by
  have hn : n % 16 = 0 ∧ n ≤ 1344 := by rcases hr.dim with h | h | h <;> omega
  have h3 := hr.count_four
  refine Seg.leaf_bne (apart hr) store_ok (by decide +kernel) _ [(0, 256 * c)]
    ⟨rfl, by simp [storeL, top]; omega, by simp [storeL]⟩ ?_ ?_
  · intro _ s0 s h
    simp [storeL, top, T.eval, St.env, h.col.x0]
  · intro _ s0 s s' _ hI h
    have hx := h.got.x
    simp only [storeW, List.forall_mem_cons] at hx
    have kept (off : Nat) (ho : off + 2 ≤ 16 * n)
        (hout : off + 2 ≤ 256 * c ∨ 256 * c + 256 ≤ off) : h16 s'.mem out off = h16 s.mem out off :=
      h.kept 0 _ (by simp) ho (by simpa [storeL] using hout)
    refine ⟨?_, hx.1.trans ?_, hx.2.1.trans ?_, hx.2.2.1.trans hI.col.x2,
      hx.2.2.2.1.trans hI.col.x3, hx.2.2.2.2.1.trans ?_, hx.2.2.2.2.2.1.trans hI.col.x5,
      fun d i l hd hi hl => ?_,
      fun off h1 h2 => (kept off h2 (by omega)).trans (hI.col.rest off (by omega) h2)⟩
    · refine (h.got.zf _ (.head _)).trans ?_
      show s.regs 4#5 ≠ BitVec.ofNat 64 16 ↔ _
      rw [hI.col.x4, count_ne (by omega) (by decide)]
      omega
    · show s.regs 0#5 + _ = _
      rw [hI.col.x0, add_ofNat_add_ofNat, Nat.mul_succ]
    · show s.regs 1#5 + _ = _
      rw [hI.col.x1, add_ofNat_add_ofNat, Nat.mul_succ]
    · show s.regs 4#5 + _ = _
      rw [hI.col.x4, count_down (by omega) (by decide), Nat.mul_succ, Nat.sub_sub]
    · by_cases hlt : d < c
      · exact (kept _ (by omega) (by omega)).trans (hI.col.done d i l hlt hi hl)
      · have hs := hI.sums i l hi hl
        rw [show 2 * (count / 2) = count by omega] at hs
        rw [show d = c by omega, ← h16_add, ← hs]
        exact h.got.cell16 (mem_tab _ hi) hl

private theorem call (out rows table : BitVec 64) (stride first n count pc : Nat)
    (ra : BitVec 64) :
    ∃ E, frodo_rows_sa_mla_regions out rows table stride first n count pc →
      Call (tops out rows table stride n count) (BitVec.ofNat 64 pc) frodo_rows_sa_mla_words ra
        (Args out rows table stride first n count)
        (Col out rows table stride first n count (n / 16)) E :=
  events_of_imp fun hr => Seg.leaf_call (apart hr) (by decide +kernel)
    ((entry hr).trans (Seg.loop (I := fun c => Leaf (Col out rows table stride first n count c))
      (by rcases hr.dim with h | h | h <;> omega) fun c hc =>
        ((load hr hc).trans
          (Seg.loop (I := fun v => Leaf (Row out rows table stride first n count c v))
            (by have := hr.count_ge; omega) fun _ hv => row hr hc hv)).trans (store hr hc))) ra

/-- The contract from the last state. -/
private theorem adds_rows_of_col
    (hr : frodo_rows_sa_mla_regions out rows table stride first n count pc) {s0 s : St}
    (h : Col out rows table stride first n count (n / 16) () s0 s) {S : List (BitVec 8)}
    (hS : holds_operand .Mla (load_list table (32 * n + 256) s0.mem) S n) :
    adds_rows true n (stored (load_list rows (count * stride) s0.mem) stride) first count S
      (load_list out (16 * n) s0.mem) (load_list out (16 * n) s.mem) := by
  have h1 := hr.stride_ge
  have h4 := hr.last_le
  have hn : n % 16 = 0 := by rcases hr.dim with h | h | h <;> omega
  refine adds_rows_of (ofInt_stored _ _) fun k j hk hj => ?_
  have hp : 2 * FrodoAsm.Frodo.place true n k j =
      256 * (j / 16) + (16 * (8 * (j / 8 % 2) + k) + 2 * (j % 8)) := by
    simp only [FrodoAsm.Frodo.place, ite_true]
    omega
  rw [w16_eq_h16 _ _ (by omega), w16_eq_h16 _ _ (by omega), hp,
    h.done _ _ _ (by omega) (by omega) (by omega), val]
  refine congrArg _ (bsum_congr fun r hrc => ?_)
  have hrs : r * stride + stride ≤ count * stride := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hrc
  rw [stored16_eq_h16 _ _ (by omega), Nat.add_assoc (k * n),
    ← holds_operand_mla.1 hS k (first + r) hk (by omega), w16_eq_h16 _ _ (by omega),
    BitVec.mul_comm]
  congr 2 <;> omega

end Frodo.rows_sa_mla

theorem FRODO_ROWS_SA_MLA_SUBROUTINE_CORRECT (out rows table : BitVec 64)
    (stride first n count : Nat) (B A Tb S : List (BitVec 8)) (pc : Nat)
    (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : frodo_rows_sa_mla_regions out rows table stride first n count pc)
    (hS : holds_operand .Mla Tb S n) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_sa_mla_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [out, rows, BitVec.ofNat 64 stride, table + BitVec.ofNat 64 (32 * first),
          BitVec.ofNat 64 n, BitVec.ofNat 64 count] st ∧
        load_list out (16 * n) (st.memory) = B ∧
        load_list rows (count * stride) (st.memory) = A ∧
        load_list table (32 * n + 256) (st.memory) = Tb)
      (fun st => st.PC = returnaddress ∧
        adds_rows true n (stored A stride) first count S B
          (load_list out (16 * n) (st.memory)))
      (frame [(out, 16 * n)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, rfl, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono
    (fun _ h => ⟨⟨h.1, (Frodo.rows_sa_mla.adds_rows_of_col hr h.2.2.2.2 hS :)⟩, h.2.2.2.1⟩)
    ((Frodo.rows_sa_mla.call out rows table stride first n count pc returnaddress).choose_spec hr
      () st hcode hpc hal h30 hargs)

theorem FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → Nat → Nat → Nat → BitVec 64 →
        List trace_event,
      ∀ (e : List trace_event) (out rows table : BitVec 64) (stride first n count pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_rows_sa_mla_regions out rows table stride first n count pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_rows_sa_mla_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [out, rows, BitVec.ofNat 64 stride, table + BitVec.ofNat 64 (32 * first),
              BitVec.ofNat 64 n, BitVec.ofNat 64 count] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of out rows table stride first n count pc returnaddress ∧
              trace_within e2
                [(out, 16 * n), (rows, count * stride), (table, 32 * n + 256)] [(out, 16 * n)])
          (frame [(out, 16 * n)]) := by
  refine ⟨fun out rows table stride first n count pc ra =>
    (Frodo.rows_sa_mla.call out rows table stride first n count pc ra).choose, ?_⟩
  rintro e out rows table stride first n count pc _ ra hal hr st
    ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, rfl, h.2.2.1⟩, h.2.2.2.1⟩)
    ((Frodo.rows_sa_mla.call out rows table stride first n count pc ra).choose_spec hr () st hcode
      hpc hal h30 hargs)

end FrodoAsm.Arm
