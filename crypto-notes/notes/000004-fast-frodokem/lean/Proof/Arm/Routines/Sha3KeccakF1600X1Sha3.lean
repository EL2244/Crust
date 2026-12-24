import Proof.Arm.Regions
import Proof.Arm.FrodoLabels
import Proof.Arm.Routines.FrodoSqueeze

/-!
# `sha3_keccak_f1600_x1_sha3`: `_CORRECT` and `_SAFE`

The routine permutes one state in the low halves of the vector registers, four rounds a pass. The
entry, each round and the exit are one symbolic run each.
-/

namespace FrodoAsm.Arm

open trace_event Keccak Term FrodoAsm.Frodo
open Frodo.Squeeze (fr place_at home loc)

namespace Frodo.sha3_keccak_f1600_x1_sha3

private abbrev prog := sha3_keccak_f1600_x1_sha3_words

/-! ## The checks -/

private def entryL : List Region := [⟨.x 31, W - 64, 64, true⟩, ⟨.x 0, 0, 200, false⟩]

private def roundL : List Region := [⟨.x 31, 0, 64, true⟩, ⟨.x 1, 0, 32, false⟩]

private def exitL : List Region := [⟨.x 31, 0, 64, false⟩, ⟨.x 0, 0, 200, true⟩]

/-- The general registers that a callee keeps, but for the stack pointer. -/
private def kept : List (Nat × T) := tab 13 fun i => (18 + i, .x (18 + i))

/-- The low half of a vector register. -/
private abbrev low (i : Nat) : T := .opx .half 0 (.q i) .o

private def entryW : Want where
  xs := (31, .addc (.x 31) (W - 64)) :: (0, .x 0) :: (1, .x 1) :: (2, .addc (.x 1) 192) :: kept
  cx := tab 8 fun i => (0, 8 * i, low (8 + i))

/-- The block loads the state of region 1. -/
private def loaded : Sym → Bool :=
  pairIs (kq [(.ld false 1 192, .atom 24)] (tab 24 fun j => (wide (.ld false 1 (8 * j)), .atom j)))
    home .atom

/-- The pointer to the constants moves by `d`, and is compared with their end if it moves. -/
private def roundW (d : Nat) : Want where
  xs := (31, .x 31) :: (0, .x 0) :: (1, (T.x 1).plus d) :: (2, .x 2) :: kept
  cx := tab 8 fun i => (0, 8 * i, fr (8 * i))
  zf := if d = 0 then [] else [((T.x 1).plus d, .x 2)]

private def exitW : Want where
  xs := (31, .addc (.x 31) 64) :: kept
  qs := tab 8 fun i => (8 + i, wide (fr (8 * i)))
  cx := tab 25 fun j => (1, 8 * j, low j)

/-- The check of round `r` of a pass, from `lo` to `hi`. -/
private def roundPasses (r d lo hi : Nat) : Bool :=
  passes (block dec roundL prog lo hi) fun σ =>
    (roundW d).ok roundL σ && lowOk (loc r) (loc (r + 1)) (.ld false 1 (8 * r)) σ

private theorem entry_ok : passes (block dec entryL prog 0 at_round)
    (fun σ => entryW.ok entryL σ && loaded σ) = true := by
  decide +kernel

private theorem round0_ok : roundPasses 0 0 at_round at_round1 = true := by decide +kernel
private theorem round1_ok : roundPasses 1 0 at_round1 at_round2 = true := by decide +kernel
private theorem round2_ok : roundPasses 2 0 at_round2 at_round3 = true := by decide +kernel
private theorem round3_ok : roundPasses 3 32 at_round3 at_to_round = true := by decide +kernel

private theorem exit_ok :
    passes (block dec exitL prog (at_to_round + 1) at_return) (exitW.ok exitL) = true := by
  decide +kernel

/-! ## The run -/

variable {S a rc pc ra : BitVec 64} {s s' : St}

/-- The regions: the frame, the state and the round constants. -/
private def tops (S a rc : BitVec 64) : List Top :=
  [⟨S, 64, true⟩, ⟨a, 200, true⟩, ⟨rc, 192, false⟩]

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
  s0.regs 31#5 = S + 64#64 ∧ s0.regs 0#5 = a ∧ s0.regs 1#5 = rc

/-- The contract. -/
private def post (a rc : BitVec 64) (_ : Unit) (s0 s : St) : Prop :=
  memory_words rc 24 s0.mem = round_constants →
    memory_words a 25 s.mem = keccak_f (memory_words a 25 s0.mem)

private theorem got_kept {w : Want} {e : Env} (h : w.got e s') (hw : ∀ p, p ∈ kept → p ∈ w.xs)
    {i : Nat} (hi : i < 13) :
    s'.regs (BitVec.ofNat 5 (18 + i)) = e.regs (BitVec.ofNat 5 (18 + i)) :=
  h.x _ (hw _ (mem_tab (fun i => (18 + i, T.x (18 + i))) hi))

/-- The state after `m` rounds, in the registers `l`, with the pointer to the constants at `p`. -/
private structure At (S a rc ra : BitVec 64) (p : Nat) (l : List Nat) (m : Nat) (g : Unit)
    (s0 s : St) : Prop where
  top : s0.regs 31#5 = S + 64#64
  ret : s0.regs 30#5 = ra
  sp : s.regs 31#5 = S
  state : s.regs 0#5 = a
  next : s.regs 1#5 = rc + BitVec.ofNat 64 p
  last : s.regs 2#5 = rc + BitVec.ofNat 64 192
  gen : ∀ i, i < 13 → s.regs (BitVec.ofNat 5 (18 + i)) = s0.regs (BitVec.ofNat 5 (18 + i))
  saved : ∀ i, i < 8 → cell S s (8 * i) = bits_at (s0.simd (BitVec.ofNat 5 (8 + i))) 0 64
  lanes : memory_words rc 24 s0.mem = round_constants →
    paired l 0 (keccak m (memory_words a 25 s0.mem)) s.simd

private theorem entry (ha : Apart (tops S a rc) pc (4 * prog.length)) :
    Seg (tops S a rc) pc prog (ins pc 0)
      (fun g s0 s => s = s0 ∧ aligned 16 (s0.regs 31#5) ∧ s0.regs 30#5 = ra ∧ args S a rc g s0)
      (ins pc at_round) (At S a rc ra 0 home 0) := by
  have hS : S + 64#64 + BitVec.ofNat 64 (W - 64) = S := by
    rw [add_ofNat_add_ofNat]
    exact BitVec.add_zero _
  refine Seg.block ha entry_ok [(0, 0), (1, 0)]
    ⟨rfl, by simp [entryL, top, tops], by simp [entryL]⟩ ?_ ?_
  · rintro _ s0 _ - ⟨rfl, hal, -, h31, h0, -⟩
    exact ⟨hal, by simp [entryL, top, tops, T.eval, St.env, h31, h0, hS]⟩
  · rintro _ _ s0 σ s' - ⟨rfl, -, h30, h31, h0, h1⟩ hchk h
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 hchk
    have hk := h.got c1
    refine ⟨h31, h30, ?_, (hk.x (0, _) (.tail _ (.head _))).trans h0, ?_, ?_,
      fun i hi => got_kept hk (fun _ hp => by simp [entryW, hp]) hi,
      fun i hi => got_cell hk (mem_tab (fun i => (0, 8 * i, low (8 + i))) hi), fun _ => ?_⟩
    · exact (hk.x (31, _) (.head _)).trans ((congrArg (· + _) h31).trans hS)
    · exact (hk.x (1, _) (.tail _ (.tail _ (.head _)))).trans (h1.trans (BitVec.add_zero _).symm)
    · exact (hk.x (2, _) (.tail _ (.tail _ (.tail _ (.head _))))).trans (congrArg (· + _) h1)
    · rw [memory_words_eq_lanes]
      generalize hrho : (fun l => load64 (a + BitVec.ofNat 64 (8 * l)) s0.mem) = rho
      refine paired_of_pairIs (rho := rho)
        (fun _ _ => kq_sound (h := 0) (by decide) (fun p hp => ?_)
          (forall_mem_tab.2 fun j hj => ?_)) h c2
      · rw [List.mem_singleton.1 hp]
        show load64 _ _ = rho _
        rw [place_at (p := (1, 0)) rfl, ← hrho]
        rfl
      · refine (laneD_wide _).trans ?_
        show load64 _ _ = rho j
        rw [place_at (p := (1, 0)) rfl, Nat.zero_add, ← hrho]
        rfl

private theorem round (ha : Apart (tops S a rc) pc (4 * prog.length)) (hal : aligned 16 S)
    {r d lo hi : Nat} (hok : roundPasses r d lo hi = true) (hr : r < 4) (hd : d ≤ 32) {u : Nat}
    (hu : u < 6) :
    Seg (tops S a rc) pc prog (ins pc lo) (At S a rc ra (32 * u) (loc r) (4 * u + r)) (ins pc hi)
      fun g s0 s => (d ≠ 0 → (s.fl = false ↔ 32 * u + d < 192)) ∧
        At S a rc ra (32 * u + d) (loc (r + 1)) (4 * u + r + 1) g s0 s := by
  refine Seg.block ha hok [(0, 0), (2, 32 * u)]
    ⟨rfl, by simp [roundL, top, tops]; omega, by simp [roundL]⟩ (fun _ s0 s _ hP => ?_) ?_
  · refine ⟨hP.sp ▸ hal, ?_⟩
    simp only [roundL, List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨congrArg (· + _) hP.sp.symm, hP.next.symm.trans (BitVec.add_zero _).symm, nofun⟩
  · intro _ s0 s σ s' hm hP hchk h
    obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 hchk
    have hk := h.got c1
    have h1 := T.eval_plus (s.env (tops S a rc) [(0, 0), (2, 32 * u)]) (.x 1) d
      (v := s.regs 1#5) rfl
    rw [hP.next, add_ofNat_add_ofNat] at h1
    refine ⟨fun h0 => ?_, hP.top, hP.ret, (hk.x (31, _) (.head _)).trans hP.sp,
      (hk.x (0, _) (.tail _ (.head _))).trans hP.state,
      (hk.x (1, _) (.tail _ (.tail _ (.head _)))).trans (by rw [h1]),
      (hk.x (2, _) (.tail _ (.tail _ (.tail _ (.head _))))).trans hP.last,
      fun i hi => (got_kept hk (fun _ hp => by simp [roundW, hp]) hi).trans (hP.gen i hi),
      fun i hi => ?_, fun hD => low_round h c2 (hP.lanes hD) ?_⟩
    · refine (hk.zf ((T.x 1).plus d, .x 2) (by simp [roundW, h0])).trans ?_
      rw [h1]
      show _ ≠ s.regs 2#5 ↔ _
      rw [hP.last, ne_eq, BitVec.add_right_inj]
      exact (count_ne (by omega) (by decide)).trans (by omega)
    · rw [got_cell hk (mem_tab (fun i => (0, 8 * i, fr (8 * i))) hi), eval_fr, hP.saved i hi]
    · rw [T.eval, place_at (p := (2, 32 * u)) rfl, show 32 * u + 8 * r = 8 * (4 * u + r) by omega,
        round_constant_eq _ (by omega), ← hD, nth_memory_words _ _ (by omega)]
      exact congrArg (BitVec.ofNat 64)
        (ha.unwritten hm (i := 2) (by simp [tops]) rfl (len := 8) (by show _ ≤ 192; omega))

private theorem rounds (ha : Apart (tops S a rc) pc (4 * prog.length)) (hal : aligned 16 S) :
    Seg (tops S a rc) pc prog (ins pc at_round) (At S a rc ra 0 home 0) (ins pc (at_to_round + 1))
      (At S a rc ra 192 home 24) := by
  refine Seg.loop (I := fun u => At S a rc ra (32 * u) home (4 * u)) (k := 6) (by decide)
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
    Seg (tops S a rc) pc prog (ins pc (at_to_round + 1)) (At S a rc ra 192 home 24)
      (ins pc at_return) fun g s0 s => s.regs 30#5 = ra ∧ Kept s0 s ∧ post a rc g s0 s := by
  refine Seg.block ha exit_ok [(0, 0), (1, 0)]
    ⟨rfl, by simp [exitL, top, tops], by simp [exitL]⟩ (fun _ s0 s _ hP => ?_) ?_
  · refine ⟨hP.sp ▸ hal, ?_⟩
    simp only [exitL, List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨congrArg (· + _) hP.sp.symm, congrArg (· + _) hP.state.symm, nofun⟩
  · intro _ s0 s σ s' _ hP hchk h
    have hk := h.got hchk
    have hx : ∀ i : BitVec 5, 18 ≤ i.toNat → s'.regs i = s0.regs i := by
      intro i hi
      have := i.isLt
      rw [← BitVec.setWidth_eq i, ← BitVec.ofNat_toNat]
      generalize i.toNat = j at *
      by_cases h31 : j = 31
      · exact h31 ▸ (hk.x (31, _) (.head _)).trans ((congrArg (· + _) hP.sp).trans hP.top.symm)
      obtain ⟨t, rfl⟩ : ∃ t, j = 18 + t := ⟨j - 18, by omega⟩
      exact (got_kept hk (fun _ hp => .tail _ hp) (by omega)).trans (hP.gen t (by omega))
    refine ⟨(hx 30#5 (by decide)).trans hP.ret, ⟨hx, fun i h8 h15 => ?_⟩, fun hD => ?_⟩
    · rw [← BitVec.setWidth_eq i, ← BitVec.ofNat_toNat]
      generalize i.toNat = j at *
      obtain ⟨t, rfl⟩ : ∃ t, j = 8 + t := ⟨j - 8, by omega⟩
      rw [hk.q _ (mem_tab _ (show t < 8 by omega)), T.eval, eval_fr, hP.saved _ (by omega)]
      apply BitVec.eq_of_getLsbD_eq
      intro z hz
      simp [FQ.eval, bits_at, zero_ext, hz, show z < 128 by omega]
    · rw [keccak_f_eq]
      refine (memory_words_eq_lanes ..).trans ((lanes_congr fun j hj => ?_).trans (hP.lanes hD).state)
      have := hk.cx _ (mem_tab (fun j => (1, 8 * j, low j)) hj)
      rw [place_at (p := (1, 0)) rfl, Nat.zero_add] at this
      rw [(by decide : ∀ i, i < 25 → home.getD i 0 = i) j hj]
      exact this

private theorem whole (a rc : BitVec 64) (pc : Nat) (sp ra : BitVec 64) :
    ∃ E, aligned 16 sp ∧ sha3_keccak_f1600_x1_sha3_regions a rc (sp - 64#64) pc →
      Call (tops (sp - 64#64) a rc) (BitVec.ofNat 64 pc) prog ra (args (sp - 64#64) a rc)
        (post a rc) E := by
  refine events_of_imp fun ⟨hal, hr⟩ => ?_
  have ha : Apart (tops (sp - 64#64) a rc) (BitVec.ofNat 64 pc) (4 * prog.length) := by
    refine ⟨by simp [tops], ?_, ?_⟩
    · simp [tops, hr.frame_state, no_overlap_symm hr.rc_frame, no_overlap_symm hr.rc_state]
    · simpa [writable, tops, ← length_bytes_of_words, sha3_keccak_f1600_x1_sha3_mc] using
        And.intro hr.code_frame hr.code_state
  have hS := aligned_16_sub hal 64 (by decide)
  exact (Seg.call (R := post a rc) ha ((((entry ha).trans (rounds ha hS)).trans (exit ha hS)).trans
    (Seg.ret ha (by decide +kernel) ra))).imp
      fun E hE g s hc hp h1 h2 h3 => hE g s hc hp ⟨h1, h2, h3⟩

end Frodo.sha3_keccak_f1600_x1_sha3

theorem SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CORRECT (a rc : BitVec 64) (A : List (BitVec 64))
    (pc : Nat) (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : sha3_keccak_f1600_x1_sha3_regions a rc (stackpointer - 64#64) pc) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) sha3_keccak_f1600_x1_sha3_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [a, rc] st ∧
        memory_words a 25 (st.memory) = A ∧
        memory_words rc 24 (st.memory) = round_constants)
      (fun st => st.PC = returnaddress ∧
        memory_words a 25 (st.memory) = keccak_f A)
      (frame [(stackpointer - 64#64, 64), (a, 200)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, hrc⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, (h.2.2.2.2 hrc :)⟩, h.2.2.2.1⟩)
    ((Frodo.sha3_keccak_f1600_x1_sha3.whole a rc pc _ returnaddress).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

theorem SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → BitVec 64 → Nat → BitVec 64 → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (a rc : BitVec 64) (pc : Nat)
        (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        sha3_keccak_f1600_x1_sha3_regions a rc (stackpointer - 64#64) pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) sha3_keccak_f1600_x1_sha3_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [a, rc] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of a rc pc stackpointer returnaddress ∧
              trace_within e2 [(stackpointer - 64#64, 64), (a, 200), (rc, 192)]
                [(stackpointer - 64#64, 64), (a, 200)])
          (frame [(stackpointer - 64#64, 64), (a, 200)]) := by
  refine ⟨fun a rc pc sp ra => (Frodo.sha3_keccak_f1600_x1_sha3.whole a rc pc sp ra).choose, ?_⟩
  rintro e a rc pc _ ra hal hr st ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, rfl, h.2.2.1⟩, h.2.2.2.1⟩)
    ((Frodo.sha3_keccak_f1600_x1_sha3.whole a rc pc _ ra).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

end FrodoAsm.Arm
