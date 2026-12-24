import Proof.Arm.Regions
import Proof.Arm.FrodoLabels
import Proof.Arm.Routines.FrodoSqueeze

/-!
# `sha3_keccak_f1600_x1_scalar`: `_CORRECT` and `_SAFE`

The routine permutes one state in general registers, four rounds a pass. The entry, each round and
the exit are one symbolic run each.
-/

namespace FrodoAsm.Arm

open trace_event Keccak Term FrodoAsm.Frodo
open Frodo.Squeeze (fr place_at)

namespace Frodo.sha3_keccak_f1600_x1_scalar

private abbrev prog := sha3_keccak_f1600_x1_scalar_words

/-! ## The checks -/

private def entryL : List Region := [⟨.x 31, W - 128, 128, true⟩, ⟨.x 0, 0, 200, false⟩]

private def roundL : List Region := [⟨.x 31, 0, 128, true⟩, ⟨fr 8, 0, 32, false⟩]

private def exitL : List Region := [⟨.x 31, 0, 128, false⟩, ⟨fr 0, 0, 200, true⟩]

/-- The vector registers that a callee keeps. -/
private def kept : List (Nat × T) := tab 8 fun i => (8 + i, .q (8 + i))

private def entryW : Want where
  xs := [(18, .x 18), (31, .addc (.x 31) (W - 128))]
  qs := kept
  cx := (0, 0, .x 0) :: (0, 8, .x 1) :: (0, 16, .addc (.x 1) 192) ::
    tab 12 fun i => (0, 32 + 8 * i, .x (19 + i))

/-- The pointer to the constants moves by `d`, and is compared with their end if it moves. -/
private def roundW (d : Nat) : Want where
  xs := [(18, .x 18), (31, .x 31)]
  qs := kept
  cx := (0, 0, fr 0) :: (0, 8, (fr 8).plus d) :: (0, 16, fr 16) ::
    tab 12 fun i => (0, 32 + 8 * i, fr (32 + 8 * i))
  zf := if d = 0 then [] else [((fr 8).plus d, fr 16)]

private def exitW : Want where
  xs := (18, .x 18) :: (31, .addc (.x 31) 128) :: tab 12 fun i => (19 + i, fr (32 + 8 * i))
  qs := kept

/-- The check of round `r` of a pass, from `lo` to `hi`. -/
private def roundPasses (r d lo hi : Nat) : Bool :=
  passes (block dec roundL prog lo hi) fun σ =>
    (roundW d).ok roundL σ && roundOk (.ld false 1 (8 * r)) σ

private theorem entry_ok : passes (block dec entryL prog 0 at_round)
    (fun σ => entryW.ok entryL σ && (loadW 1).ok entryL σ) = true := by
  decide +kernel

private theorem round0_ok : roundPasses 0 0 at_round at_round1 = true := by decide +kernel
private theorem round1_ok : roundPasses 1 0 at_round1 at_round2 = true := by decide +kernel
private theorem round2_ok : roundPasses 2 0 at_round2 at_round3 = true := by decide +kernel
private theorem round3_ok : roundPasses 3 32 at_round3 at_to_round = true := by decide +kernel

private theorem exit_ok : passes (block dec exitL prog (at_to_round + 1) at_return)
    (fun σ => exitW.ok exitL σ && (storeW 1).ok exitL σ) = true := by
  decide +kernel

/-! ## The run -/

variable {S a rc pc ra : BitVec 64} {s s' : St}

/-- The regions: the frame, the state and the round constants. -/
private def tops (S a rc : BitVec 64) : List Top :=
  [⟨S, 128, true⟩, ⟨a, 200, true⟩, ⟨rc, 192, false⟩]

/-- The word at offset `o` of the frame. -/
private def cell (S : BitVec 64) (s : St) (o : Nat) : BitVec 64 :=
  load64 (S + BitVec.ofNat 64 o) s.mem

private theorem place_frame (ps : List (Nat × Nat)) (o : Nat) :
    place (s.env (tops S a rc) ((0, 0) :: ps)).addrs 0 o = S + BitVec.ofNat 64 o := by
  rw [place_at (p := (0, 0)) rfl, Nat.zero_add]
  rfl

private theorem eval_fr (ps : List (Nat × Nat)) (o : Nat) :
    (fr o).eval (s.env (tops S a rc) ((0, 0) :: ps)) = ⟨cell S s o, 0#128⟩ := by
  rw [T.eval, place_frame]
  rfl

private theorem got_cell {w : Want} {ps : List (Nat × Nat)}
    (h : w.got (s.env (tops S a rc) ((0, 0) :: ps)) s') {o : Nat} {t : T} (hp : (0, o, t) ∈ w.cx) :
    cell S s' o = (t.eval (s.env (tops S a rc) ((0, 0) :: ps))).x := by
  rw [← h.cx _ hp, place_frame]
  rfl

/-- The registers at the entry. -/
private def args (S a rc : BitVec 64) (_ : Unit) (s0 : St) : Prop :=
  s0.regs 31#5 = S + 128#64 ∧ s0.regs 0#5 = a ∧ s0.regs 1#5 = rc

/-- The contract. -/
private def post (a rc : BitVec 64) (_ : Unit) (s0 s : St) : Prop :=
  memory_words rc 24 s0.mem = round_constants →
    memory_words a 25 s.mem = keccak_f (memory_words a 25 s0.mem)

/-- The state after `m` rounds, with the pointer to the constants at `p`. -/
private structure At (S a rc ra : BitVec 64) (p m : Nat) (g : Unit) (s0 s : St) : Prop where
  top : s0.regs 31#5 = S + 128#64
  ret : s0.regs 30#5 = ra
  sp : s.regs 31#5 = S
  x18 : s.regs 18#5 = s0.regs 18#5
  vec : ∀ i, i < 8 → s.simd (BitVec.ofNat 5 (8 + i)) = s0.simd (BitVec.ofNat 5 (8 + i))
  state : cell S s 0 = a
  next : cell S s 8 = rc + BitVec.ofNat 64 p
  last : cell S s 16 = rc + BitVec.ofNat 64 192
  saved : ∀ i, i < 12 → cell S s (32 + 8 * i) = s0.regs (BitVec.ofNat 5 (19 + i))
  lanes : memory_words rc 24 s0.mem = round_constants →
    lazy (keccak m (memory_words a 25 s0.mem)) s.regs

private theorem entry (ha : Apart (tops S a rc) pc (4 * prog.length)) :
    Seg (tops S a rc) pc prog (ins pc 0)
      (fun g s0 s => s = s0 ∧ aligned 16 (s0.regs 31#5) ∧ s0.regs 30#5 = ra ∧ args S a rc g s0)
      (ins pc at_round) (At S a rc ra 0 0) := by
  have hS : S + 128#64 + BitVec.ofNat 64 (W - 128) = S := by
    rw [add_ofNat_add_ofNat]
    exact BitVec.add_zero _
  refine Seg.block ha entry_ok [(0, 0), (1, 0)]
    ⟨rfl, by simp [entryL, top, tops], by simp [entryL]⟩ ?_ ?_
  · rintro _ s0 _ - ⟨rfl, hal, -, h31, h0, -⟩
    exact ⟨hal, by simp [entryL, top, tops, T.eval, St.env, h31, h0, hS]⟩
  · rintro _ s0 _ σ s' - ⟨rfl, -, h30, h31, h0, h1⟩ hchk h
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 hchk
    have hk := h.got c1
    refine ⟨h31, h30, ?_, hk.x (18, _) (.head _),
      fun i hi => hk.q _ (mem_tab (fun i => (8 + i, T.q (8 + i))) hi),
      (got_cell hk (.head _)).trans h0, ?_, ?_, fun i hi => ?_, fun _ => ?_⟩
    · exact (hk.x (31, _) (.tail _ (.head _))).trans ((congrArg (· + _) h31).trans hS)
    · exact (got_cell hk (.tail _ (.head _))).trans (h1.trans (BitVec.add_zero _).symm)
    · exact (got_cell hk (.tail _ (.tail _ (.head _)))).trans (congrArg (· + _) h1)
    · exact got_cell hk
        (.tail _ (.tail _ (.tail _ (mem_tab (fun i => (0, 32 + 8 * i, T.x (19 + i))) hi))))
    · have := lazy_load (h.got c2)
      rw [place_at (p := (1, 0)) rfl] at this
      simpa [top, tops, St.env, keccak] using this

private theorem round (ha : Apart (tops S a rc) pc (4 * prog.length)) (hal : aligned 16 S)
    {r d lo hi : Nat} (hok : roundPasses r d lo hi = true) (hr : r < 4) (hd : d ≤ 32) {u : Nat}
    (hu : u < 6) :
    Seg (tops S a rc) pc prog (ins pc lo) (At S a rc ra (32 * u) (4 * u + r)) (ins pc hi)
      fun g s0 s => (d ≠ 0 → (s.fl = false ↔ 32 * u + d < 192)) ∧
        At S a rc ra (32 * u + d) (4 * u + r + 1) g s0 s := by
  refine Seg.block ha hok [(0, 0), (2, 32 * u)]
    ⟨rfl, by simp [roundL, top, tops]; omega, by simp [roundL]⟩ (fun _ s0 s _ hP => ?_) ?_
  · refine ⟨hP.sp ▸ hal, ?_⟩
    simp only [roundL, List.zip_cons_cons, List.forall_mem_cons, eval_fr, hP.next]
    exact ⟨congrArg (· + _) hP.sp.symm, (BitVec.add_zero _).symm, nofun⟩
  · intro _ s0 s σ s' hm hP hchk h
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 hchk
    have hk := h.got c1
    have h8 := T.eval_plus _ _ d (eval_fr (S := S) (a := a) (rc := rc) (s := s) [(2, 32 * u)] 8)
    rw [hP.next, add_ofNat_add_ofNat] at h8
    refine ⟨fun h0 => ?_, hP.top, hP.ret, (hk.x (31, _) (.tail _ (.head _))).trans hP.sp,
      (hk.x (18, _) (.head _)).trans hP.x18,
      fun i hi => (hk.q _ (mem_tab (fun i => (8 + i, T.q (8 + i))) hi)).trans (hP.vec i hi),
      ?_, ?_, ?_, fun i hi => ?_, fun hD => lazy_round h c2 (hP.lanes hD) ?_⟩
    · refine (hk.zf ((fr 8).plus d, fr 16) (by simp [roundW, h0])).trans ?_
      rw [h8, eval_fr, hP.last, ne_eq, BitVec.add_right_inj]
      exact (count_ne (by omega) (by decide)).trans (by omega)
    · rw [got_cell hk (.head _), eval_fr, hP.state]
    · rw [got_cell hk (.tail _ (.head _)), h8]
    · rw [got_cell hk (.tail _ (.tail _ (.head _))), eval_fr, hP.last]
    · rw [got_cell hk (.tail _ (.tail _ (.tail _
        (mem_tab (fun i => (0, 32 + 8 * i, fr (32 + 8 * i))) hi)))), eval_fr, hP.saved i hi]
    · rw [T.eval, place_at (p := (2, 32 * u)) rfl, show 32 * u + 8 * r = 8 * (4 * u + r) by omega,
        round_constant_eq _ (by omega), ← hD, nth_memory_words _ _ (by omega)]
      exact congrArg (BitVec.ofNat 64)
        (ha.unwritten hm (i := 2) (by simp [tops]) rfl (len := 8) (by show _ ≤ 192; omega))

private theorem rounds (ha : Apart (tops S a rc) pc (4 * prog.length)) (hal : aligned 16 S) :
    Seg (tops S a rc) pc prog (ins pc at_round) (At S a rc ra 0 0) (ins pc (at_to_round + 1))
      (At S a rc ra 192 24) := by
  refine Seg.loop (I := fun u => At S a rc ra (32 * u) (4 * u)) (k := 6) (by decide)
    fun u hu => ?_
  refine ((round ha hal round0_ok (by decide) (by decide) hu).trans ?_).trans
    (Seg.bne ha (i := at_to_round) (by decide +kernel) _)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round ha hal round1_ok (by decide) (by decide) hu).trans ?_)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round ha hal round2_ok (by decide) (by decide) hu).trans ?_)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round ha hal round3_ok (by decide) (by decide) hu).trans ?_)
  exact Seg.imp fun _ _ _ _ h => ⟨(h.1 (by decide)).trans (by omega), h.2⟩

private theorem exit (ha : Apart (tops S a rc) pc (4 * prog.length)) (hal : aligned 16 S) :
    Seg (tops S a rc) pc prog (ins pc (at_to_round + 1)) (At S a rc ra 192 24) (ins pc at_return)
      fun g s0 s => s.regs 30#5 = ra ∧ Kept s0 s ∧ post a rc g s0 s := by
  refine Seg.block ha exit_ok [(0, 0), (1, 0)]
    ⟨rfl, by simp [exitL, top, tops], by simp [exitL]⟩ (fun _ s0 s _ hP => ?_) ?_
  · refine ⟨hP.sp ▸ hal, ?_⟩
    simp only [exitL, List.zip_cons_cons, List.forall_mem_cons, eval_fr, hP.state]
    exact ⟨congrArg (· + _) hP.sp.symm, rfl, nofun⟩
  · intro _ s0 s σ s' _ hP hchk h
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 hchk
    have hk := h.got c1
    have hx : ∀ i : BitVec 5, 18 ≤ i.toNat → s'.regs i = s0.regs i := by
      intro i hi
      have := i.isLt
      rw [← BitVec.setWidth_eq i, ← BitVec.ofNat_toNat]
      generalize i.toNat = j at *
      by_cases h18 : j = 18
      · exact h18 ▸ (hk.x (18, _) (.head _)).trans hP.x18
      by_cases h31 : j = 31
      · exact h31 ▸ (hk.x (31, _) (.tail _ (.head _))).trans
          ((congrArg (· + _) hP.sp).trans hP.top.symm)
      obtain ⟨t, rfl⟩ : ∃ t, j = 19 + t := ⟨j - 19, by omega⟩
      rw [hk.x _ (.tail _ (.tail _ (mem_tab _ (show t < 12 by omega)))), eval_fr,
        hP.saved _ (by omega)]
    refine ⟨(hx 30#5 (by decide)).trans hP.ret, ⟨hx, fun i h8 h15 => ?_⟩, fun hD => ?_⟩
    · rw [← BitVec.setWidth_eq i, ← BitVec.ofNat_toNat]
      generalize i.toNat = j at *
      obtain ⟨t, rfl⟩ : ∃ t, j = 8 + t := ⟨j - 8, by omega⟩
      rw [← hP.vec t (by omega)]
      exact congrArg (bits_at · 0 64)
        (hk.q _ (mem_tab (fun i => (8 + i, T.q (8 + i))) (show t < 8 by omega)))
    · have := lazy_store (h.got c2) (hP.lanes hD)
      rw [place_at (p := (1, 0)) rfl] at this
      simpa [top, tops, keccak_f_eq] using this

private theorem whole (a rc : BitVec 64) (pc : Nat) (sp ra : BitVec 64) :
    ∃ E, aligned 16 sp ∧ sha3_keccak_f1600_x1_scalar_regions a rc (sp - 128#64) pc →
      Call (tops (sp - 128#64) a rc) (BitVec.ofNat 64 pc) prog ra (args (sp - 128#64) a rc)
        (post a rc) E := by
  refine events_of_imp fun ⟨hal, hr⟩ => ?_
  have ha : Apart (tops (sp - 128#64) a rc) (BitVec.ofNat 64 pc) (4 * prog.length) := by
    refine ⟨by simp [tops], ?_, ?_⟩
    · simp [tops, hr.frame_state, no_overlap_symm hr.rc_frame, no_overlap_symm hr.rc_state]
    · simpa [writable, tops, ← length_bytes_of_words, sha3_keccak_f1600_x1_scalar_mc] using
        And.intro hr.code_frame hr.code_state
  have hS := aligned_16_sub hal 128 (by decide)
  exact (Seg.call (R := post a rc) ha ((((entry ha).trans (rounds ha hS)).trans (exit ha hS)).trans
    (Seg.ret ha (by decide +kernel) ra))).imp
      fun E hE g s hc hp h1 h2 h3 => hE g s hc hp ⟨h1, h2, h3⟩

end Frodo.sha3_keccak_f1600_x1_scalar

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT (a rc : BitVec 64) (A : List (BitVec 64))
    (pc : Nat) (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : sha3_keccak_f1600_x1_scalar_regions a rc (stackpointer - 128#64) pc) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) sha3_keccak_f1600_x1_scalar_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [a, rc] st ∧
        memory_words a 25 (st.memory) = A ∧
        memory_words rc 24 (st.memory) = round_constants)
      (fun st => st.PC = returnaddress ∧
        memory_words a 25 (st.memory) = keccak_f A)
      (frame [(stackpointer - 128#64, 128), (a, 200)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, hrc⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, (h.2.2.2.2 hrc :)⟩, h.2.2.2.1⟩)
    ((Frodo.sha3_keccak_f1600_x1_scalar.whole a rc pc _ returnaddress).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → Nat → BitVec 64 → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (a rc : BitVec 64) (pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        sha3_keccak_f1600_x1_scalar_regions a rc (stackpointer - 128#64) pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) sha3_keccak_f1600_x1_scalar_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [a, rc] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of a rc pc stackpointer returnaddress ∧
              trace_within e2 [(stackpointer - 128#64, 128), (a, 200), (rc, 192)]
                [(stackpointer - 128#64, 128), (a, 200)])
          (frame [(stackpointer - 128#64, 128), (a, 200)]) := by
  refine ⟨fun a rc pc sp ra => (Frodo.sha3_keccak_f1600_x1_scalar.whole a rc pc sp ra).choose, ?_⟩
  rintro e a rc pc _ ra hal hr st ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, rfl, h.2.2.1⟩, h.2.2.2.1⟩)
    ((Frodo.sha3_keccak_f1600_x1_scalar.whole a rc pc _ ra).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

end FrodoAsm.Arm
