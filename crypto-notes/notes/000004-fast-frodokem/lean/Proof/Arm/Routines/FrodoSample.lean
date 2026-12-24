import Proof.Arm.Regions
import Proof.Arm.FrodoLabels
import Proof.Arm.FrodoLeaf
import Proof.Frodo.Sample

/-!
# `frodo_sample`: `_CORRECT` and `_SAFE`

The routine puts twice each entry of the table, plus one, in every lane of a register of its own,
and then replaces sixteen words a pass by their samples. The entry and a pass are each one symbolic
run.
-/

namespace FrodoAsm.Arm

open trace_event Term FrodoAsm.Frodo

namespace Frodo.sample

/-! ## The terms -/

/-- Twice each lane, plus one. -/
private def twiceT (v : T) : T :=
  .opq .add16 0 (.opq .add16 0 v v .o) (.opq .dupxh 0 (.c 1) .o .o) .o

/-- The bound that entry `i` gives, in every lane. -/
private def boundT (i : Nat) : T :=
  if i < 8 then .opq .duph i (twiceT (.ld true 0 0)) .o .o
  else .opq .duph (i - 8) (twiceT (.opq .dupxd 0 (.ld false 0 16) .o .o)) .o .o

/-- The mask of the sign, less the masks of the first `i` comparisons. -/
private def countT (r : T) : Nat → T
  | 0 => .opq .sub16 0 (.q 30) (.opq .and 0 r (.q 31) .o) .o
  | i + 1 => .opq .sub16 0 (countT r i) (.opq .cmhi16 0 r (.q (16 + i)) .o) .o

private def entryL : List Region := [⟨.x 2, 0, 24, false⟩]

private def entryW : Want where
  xs := [(0, .x 0), (1, .x 1)]
  qs := (30, .zeros) :: (31, .opq .dupxh 0 (.c 1) .o .o) :: tab 12 fun i => (16 + i, boundT i)

private def passL : List Region := [⟨.x 0, 0, 32, true⟩]

private def passW : Want where
  xs := [(0, .addc (.x 0) 32), (1, .addc (.x 1) (W - 32))]
  qs := (30, .q 30) :: (31, .q 31) :: tab 12 fun i => (16 + i, .q (16 + i))
  cq := tab 2 fun v =>
    (0, 16 * v, .opq .eor 0 (countT (.ld true 0 (16 * v)) 12) (countT (.ld true 0 (16 * v)) 0) .o)
  zf := [(.x 1, .c 32)]

private theorem entry_ok :
    passes (block dec entryL frodo_sample_words 0 at_loop) (entryW.leaf entryL) = true := by
  decide +kernel

private theorem pass_ok :
    passes (block dec passL frodo_sample_words at_loop at_to_loop) (passW.leaf passL) = true := by
  decide +kernel

/-! ## Their lanes -/

/-- What `countT` has in a lane. -/
private def masks (c : Nat → BitVec 16) (r : BitVec 16) : Nat → BitVec 16
  | 0 => 0#16 - (r &&& 1#16)
  | i + 1 => masks c r i - hi_mask r (c i)

/-- The registers of constants, for the bounds `c`. -/
private structure Consts (c : Nat → BitVec 16) (simd : BitVec 5 → BitVec 128) : Prop where
  zero : ∀ j, j < 8 → lane8 (simd 30#5) j = 0#16
  one : ∀ j, j < 8 → lane8 (simd 31#5) j = 1#16
  bound : ∀ i j, i < 12 → j < 8 → lane8 (simd (BitVec.ofNat 5 (16 + i))) j = c i

private theorem lane_count {e : Env} {c : Nat → BitVec 16} (h : Consts c e.simd) (r : T) {j : Nat}
    (hj : j < 8) {i : Nat} (hi : i ≤ 12) :
    lane8 ((countT r i).eval e).q j = masks c (lane8 (r.eval e).q j) i := by
  induction i with
  | zero =>
    simp only [countT, T.eval, FQ.lane8_sub16 _ _ _ _ _ hj, FQ.lane8_and, h.zero j hj, h.one j hj,
      masks]
  | succ i ih =>
    simp only [countT, T.eval, FQ.lane8_sub16 _ _ _ _ _ hj, FQ.lane8_cmhi16 _ _ _ _ _ hj,
      h.bound i j hi hj, masks, ih (by omega), hi_mask]
    split
    next hc => rw [decide_eq_true hc]; rfl
    next hc => rw [decide_eq_false hc]; rfl

private theorem lane_bound (e : Env) {i j : Nat} (hi : i < 12) (hj : j < 8) :
    lane8 ((boundT i).eval e).q j =
      h16 e.mem (e.addrs.getD 0 0#64) (2 * i) + h16 e.mem (e.addrs.getD 0 0#64) (2 * i) + 1#16 := by
  have two (v : T) {k : Nat} (hk : k < 8) : lane8 ((twiceT v).eval e).q k =
      lane8 (v.eval e).q k + lane8 (v.eval e).q k + 1#16 := by
    simp only [twiceT, T.eval, FQ.lane8_add16 _ _ _ _ _ hk, FQ.lane8_dupxh _ _ _ _ _ hk]
    rfl
  unfold boundT
  split
  next h =>
    rw [T.eval, FQ.lane8_duph _ _ _ _ _ hj, two _ h, lane8_ld _ _ _ h, Nat.zero_add]
  next h =>
    have hd : lane8 ((T.opq .dupxd 0 (.ld false 0 16) .o .o).eval e).q (i - 8) = _ :=
      lane8_dup_load e.mem (e.addrs.getD 0 0#64) 16 (by omega)
    rw [T.eval, FQ.lane8_duph _ _ _ _ _ hj, two _ (by omega), hd,
      show 16 + 2 * (i - 8) = 2 * i by omega]

/-! ## The run -/

variable {x table : BitVec 64} {len pc : Nat}

private abbrev tops (x table : BitVec 64) (len : Nat) : List Top :=
  [⟨x, len, true⟩, ⟨table, 24, false⟩]

/-- The bounds of the table at the entry. -/
private def bounds (s0 : St) (table : BitVec 64) (i : Nat) : BitVec 16 :=
  h16 s0.mem table (2 * i) + h16 s0.mem table (2 * i) + 1#16

/-- The arguments of a call. -/
private def Args (x table : BitVec 64) (len : Nat) (_ : Unit) (s0 : St) : Prop :=
  s0.regs 0#5 = x ∧ s0.regs 1#5 = BitVec.ofNat 64 len ∧ s0.regs 2#5 = table

/-- The state after `u` passes. -/
private structure Inv (x table : BitVec 64) (len u : Nat) (_ : Unit) (s0 s : St) : Prop where
  x0 : s.regs 0#5 = x + BitVec.ofNat 64 (32 * u)
  x1 : s.regs 1#5 = BitVec.ofNat 64 (len - 32 * u)
  consts : Consts (bounds s0 table) s.simd
  done : ∀ t, t < 16 * u → h16 s.mem x (2 * t) =
    masks (bounds s0 table) (h16 s0.mem x (2 * t)) 12 ^^^
      masks (bounds s0 table) (h16 s0.mem x (2 * t)) 0
  rest : ∀ t, 16 * u ≤ t → 2 * t + 2 ≤ len → h16 s.mem x (2 * t) = h16 s0.mem x (2 * t)

private theorem apart (hr : frodo_sample_regions x table len pc) :
    Apart (tops x table len) (BitVec.ofNat 64 pc) (4 * frodo_sample_words.length) := by
  have hlen := no_overlap_length_lt hr.table_x (by decide)
  refine ⟨?_, ?_, ?_⟩
  · simp
    omega
  · simp [no_overlap_symm hr.table_x]
  · simpa [writable, ← length_bytes_of_words, frodo_sample_mc] using hr.code_x

private theorem entry (hr : frodo_sample_regions x table len pc) :
    Seg (tops x table len) (BitVec.ofNat 64 pc) frodo_sample_words (ins (BitVec.ofNat 64 pc) 0)
      (Leaf fun g s0 s => s = s0 ∧ Args x table len g s0)
      (ins (BitVec.ofNat 64 pc) at_loop) (Leaf (Inv x table len 0)) := by
  refine Seg.leaf (apart hr) entry_ok [(1, 0)] ⟨rfl, by simp [entryL, top], by simp [entryL]⟩
    ?_ ?_
  · rintro _ s0 _ ⟨rfl, -, -, h2⟩
    simp [entryL, top, T.eval, St.env, h2]
  · rintro _ s0 _ s' - ⟨rfl, h0, h1, -⟩ h
    have hq := h.got.q
    simp only [entryW, List.forall_mem_cons, forall_mem_tab] at hq
    refine ⟨?_, ?_, ⟨fun j hj => ?_, fun j hj => ?_, fun i j hi hj => ?_⟩, by omega,
      fun t _ ht => h.kept 0 _ (by simp) ht (by simp [entryL])⟩
    · exact (h.got.x (0, _) (.head _)).trans (h0.trans (BitVec.add_zero x).symm)
    · exact (h.got.x (1, _) (.tail _ (.head _))).trans h1
    · rw [hq.1, lane8_zeros]
    · rw [hq.2.1, T.eval, FQ.lane8_dupxh _ _ _ _ _ hj]
      rfl
    · rw [hq.2.2 i hi, lane_bound _ hi hj]
      simp [St.env, addrs_of, top, bounds]

private theorem pass (hr : frodo_sample_regions x table len pc) {u : Nat} (hu : u < len / 32) :
    Seg (tops x table len) (BitVec.ofNat 64 pc) frodo_sample_words
      (ins (BitVec.ofNat 64 pc) at_loop) (Leaf (Inv x table len u))
      (if u + 1 < len / 32 then ins (BitVec.ofNat 64 pc) at_loop
        else ins (BitVec.ofNat 64 pc) at_return) (Leaf (Inv x table len (u + 1))) := by
  have hlen := no_overlap_length_lt hr.table_x (by decide)
  have hb := hr.blocks
  refine Seg.leaf_bne (apart hr) pass_ok (by decide +kernel) _ [(0, 32 * u)]
    ⟨rfl, by simp [passL, top]; omega, by simp [passL]⟩ ?_ ?_
  · intro _ s0 s h
    simp [passL, top, T.eval, St.env, h.x0]
  · intro _ s0 s s' _ hI h
    have hq := h.got.q
    simp only [passW, List.forall_mem_cons, forall_mem_tab] at hq
    have kept (t : Nat) (ht : 2 * t + 2 ≤ len) (hout : t < 16 * u ∨ 16 * (u + 1) ≤ t) :
        h16 s'.mem x (2 * t) = h16 s.mem x (2 * t) :=
      h.kept 0 _ (by simp) ht (by simp [passL]; omega)
    refine ⟨?_, ?_, ?_, ⟨fun j hj => ?_, fun j hj => ?_, fun i j hi hj => ?_⟩, fun t ht => ?_,
      fun t h1 h2 => (kept t h2 (.inr h1)).trans (hI.rest t (by omega) h2)⟩
    · refine (h.got.zf _ (.head _)).trans ?_
      show s.regs 1#5 ≠ BitVec.ofNat 64 32 ↔ _
      rw [hI.x1, count_ne (by omega) (by decide)]
      omega
    · refine (h.got.x (0, _) (.head _)).trans ?_
      show s.regs 0#5 + _ = _
      rw [hI.x0, add_ofNat_add_ofNat, Nat.mul_succ]
    · refine (h.got.x (1, _) (.tail _ (.head _))).trans ?_
      show s.regs 1#5 + _ = _
      rw [hI.x1, count_down (by omega) (by decide), Nat.mul_succ, Nat.sub_sub]
    · rw [hq.1]
      exact hI.consts.zero j hj
    · rw [hq.2.1]
      exact hI.consts.one j hj
    · rw [hq.2.2 i hi]
      exact hI.consts.bound i j hi hj
    · by_cases hlt : t < 16 * u
      · exact (kept t (by omega) (.inl hlt)).trans (hI.done t hlt)
      · have hj : t % 8 < 8 := by omega
        have hc := h.got.cell16 (mem_tab _ (show (t - 16 * u) / 8 < 2 by omega)) hj
        have hoff : 32 * u + (16 * ((t - 16 * u) / 8) + 2 * (t % 8)) = 2 * t := by omega
        have ha : (s.env (tops x table len) [(0, 32 * u)]).addrs.getD 0 0#64 =
          x + BitVec.ofNat 64 (32 * u) := rfl
        rw [T.eval, FQ.lane8_eor, lane_count hI.consts _ hj (by decide),
          lane_count hI.consts _ hj (by decide), lane8_ld _ _ _ hj, ha, h16_add, h16_add,
          hoff] at hc
        rw [hc, ← hI.rest t (by omega) (by omega)]
        rfl

/-- The run from the entry to `RET`. -/
private theorem run (hr : frodo_sample_regions x table len pc) :
    Seg (tops x table len) (BitVec.ofNat 64 pc) frodo_sample_words (ins (BitVec.ofNat 64 pc) 0)
      (Leaf fun g s0 s => s = s0 ∧ Args x table len g s0)
      (ins (BitVec.ofNat 64 pc) at_return) (Leaf (Inv x table len (len / 32))) :=
  (entry hr).trans (Seg.loop (I := fun u => Leaf (Inv x table len u))
    (by have := hr.pos; have := hr.blocks; omega) fun _ hu => pass hr hu)

private theorem call (x table : BitVec 64) (len pc : Nat) (ra : BitVec 64) :
    ∃ E, frodo_sample_regions x table len pc →
      Call (tops x table len) (BitVec.ofNat 64 pc) frodo_sample_words ra (Args x table len)
        (Inv x table len (len / 32)) E :=
  events_of_imp fun hr => Seg.leaf_call (apart hr) (by decide +kernel) (run hr) ra

/-- The contract from the last state. -/
private theorem samples_of_inv (hr : frodo_sample_regions x table len pc) {s0 s : St}
    (h : Inv x table len (len / 32) () s0 s)
    (hT : ∀ i, i < 12 → word (load_list table 24 s0.mem) i ≤ 32767) :
    samples (load_list table 24 s0.mem) (load_list x len s0.mem)
      (load_list x len s.mem) := by
  have hb := hr.blocks
  refine samples_of (by simp only [length_load_list]) fun t ht => ?_
  rw [length_load_list] at ht
  rw [w16_eq_h16 _ _ (by omega), w16_eq_h16 _ _ (by omega), h.done t (by omega)]
  exact sample16_hi_masks (fun i hi => toNat_w16_lt (hT i hi))
    (fun i hi => by rw [w16_eq_h16 _ _ (by omega), bounds]) _

end Frodo.sample

theorem FRODO_SAMPLE_SUBROUTINE_CORRECT (x table : BitVec 64) (len : Nat)
    (X C : List (BitVec 8)) (pc : Nat) (stackpointer returnaddress : BitVec 64)
    (hal : aligned 16 stackpointer) (hr : frodo_sample_regions x table len pc)
    (hC : ∀ i, i < 12 → word C i ≤ 32767) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_sample_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [x, BitVec.ofNat 64 len, table] st ∧
        load_list x len (st.memory) = X ∧
        load_list table 24 (st.memory) = C)
      (fun st => st.PC = returnaddress ∧
        samples C X (load_list x len (st.memory)))
      (frame [(x, len)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono
    (fun _ h => ⟨⟨h.1, (Frodo.sample.samples_of_inv hr h.2.2.2.2 hC :)⟩, h.2.2.2.1⟩)
    ((Frodo.sample.call x table len pc returnaddress).choose_spec hr () st hcode hpc hal h30 hargs)

theorem FRODO_SAMPLE_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (x table : BitVec 64) (len pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_sample_regions x table len pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_sample_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [x, BitVec.ofNat 64 len, table] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of x table len pc returnaddress ∧
              trace_within e2 [(x, len), (table, 24)] [(x, len)])
          (frame [(x, len)]) := by
  refine ⟨fun x table len pc ra => (Frodo.sample.call x table len pc ra).choose, ?_⟩
  rintro e x table len pc _ ra hal hr st ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, rfl, h.2.2.1⟩, h.2.2.2.1⟩)
    ((Frodo.sample.call x table len pc ra).choose_spec hr () st hcode hpc hal h30 hargs)

end FrodoAsm.Arm
