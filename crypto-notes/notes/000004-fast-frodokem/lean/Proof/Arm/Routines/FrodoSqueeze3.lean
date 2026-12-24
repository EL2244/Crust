import Proof.Arm.Regions
import Proof.Arm.FrodoLabels
import Proof.Arm.Routines.FrodoSqueeze

/-!
# `frodo_squeeze3`: `_CORRECT` and `_SAFE`

The routine permutes two states in the halves of the vector registers and one in general
registers, four rounds a pass. Each round is one symbolic run, and so is the store of a block.
-/

namespace FrodoAsm.Arm

open trace_event Keccak Term FrodoAsm.Frodo Frodo.Squeeze

namespace Frodo.squeeze3

/-! ## The checks -/

private def headW : Want := { cx := [(0, 8, fr 56)] }

private def roundL : List Region := [⟨fr 8, 0, 32, false⟩]

/-- The registers of the lanes and of the parities after zero, one, two and three rounds. -/
private def places : List (List Nat) :=
  [home,
    [22, 10, 28, 15, 3, 27, 23, 12, 21, 9, 30, 29, 6, 24, 1, 17, 5, 13, 18, 7, 4, 31, 0, 2, 14,
      11, 16, 25, 20, 8],
    [7, 26, 6, 21, 8, 3, 29, 14, 5, 25, 24, 9, 28, 1, 18, 20, 22, 16, 12, 2, 19, 11, 15, 4, 27,
      13, 17, 10, 23, 30],
    [2, 30, 24, 5, 27, 18, 14, 0, 3, 31, 10, 16, 17, 26, 7, 28, 6, 9, 8, 4, 22, 21, 11, 19, 29,
      12, 1, 25, 15, 23]]

/-- The registers after `r` rounds. -/
private def placed (r : Nat) : List Nat := places.getD r home

/-- The pointer to the constants moves by `d`, and is compared with their end if it moves. -/
private def stepW (d : Nat) : Want where
  cx := [(0, 8, (fr 8).plus d)]
  zf := if d = 0 then [] else [((fr 8).plus d, fr 16)]

/-- The check of round `r` of a pass, from `lo` to `hi`. -/
private def roundPasses (r d lo hi : Nat) : Bool :=
  passes (block dec (frameR 224 :: roundL) frodo_squeeze3_words lo hi)
    (innerOk 224 roundL [32, 48] [stepW d] fun σ =>
      roundOk (.ld false 1 (8 * r)) σ &&
        pairOk (placed r) (placed (r + 1)) (.ld false 1 (8 * r)) σ)

private def storeL : List Region :=
  [⟨fr 32, 0, 168, true⟩, ⟨.opx .add 0 (fr 32) (fr 40), 0, 168, true⟩,
    ⟨.opx .add 0 (.opx .add 0 (fr 32) (fr 40)) (fr 40), 0, 168, true⟩]

private theorem entry_ok : passes (block dec (entryL 3 224) frodo_squeeze3_words 0 at_block)
    (entryOk 3 224 [laneW (loadT 1 400)]) = true := by
  decide +kernel

private theorem head_ok : passes (block dec [frameR 224] frodo_squeeze3_words at_block at_round)
    (innerOk 224 [] [32, 48] [headW, pairKeep, laneKeep] fun _ => true) = true := by
  decide +kernel

private theorem round0_ok : roundPasses 0 0 at_round at_round1 = true := by decide +kernel
private theorem round1_ok : roundPasses 1 0 at_round1 at_round2 = true := by decide +kernel
private theorem round2_ok : roundPasses 2 0 at_round2 at_round3 = true := by decide +kernel
private theorem round3_ok : roundPasses 3 32 at_round3 at_to_round = true := by decide +kernel

private theorem store_ok :
    passes (block dec (frameR 224 :: storeL) frodo_squeeze3_words (at_to_round + 1) at_to_block)
      (innerOk 224 storeL []
        [nextW, pairKeep, laneKeep, pairStore 1 0, pairStore 2 1, storeN 3 21] fun _ => true) =
      true := by
  decide +kernel

private theorem exit_ok :
    passes (block dec [⟨.x 31, 0, 224, false⟩] frodo_squeeze3_words (at_to_block + 1) at_return)
      ((exitW 224).ok [⟨.x 31, 0, 224, false⟩]) = true := by
  decide +kernel

/-! ## The run -/

variable {c : Cfg 3 224}

/-- The registers have the three states after `k` permutations and `m` rounds. -/
private def Regs (c : Cfg 3 224) (l : List Nat) (k m : Nat) (s0 s : St) : Prop :=
  c.consts s0 → (∀ h, h < 2 → paired l h (c.state s0 h k m) s.simd) ∧ lazy (c.state s0 2 k m) s.regs

/-- The state before block `k`. -/
private def AtBlock (c : Cfg 3 224) (k : Nat) (_ : Unit) (s0 s : St) : Prop :=
  Base c (fun _ => k) s0 s ∧ Ptr c k s ∧ Regs c home k 0 s0 s

/-- The state after `m` rounds of block `k`, with the pointer to the constants at `p`. -/
private def AtRound (c : Cfg 3 224) (k p : Nat) (l : List Nat) (m : Nat) (_ : Unit) (s0 s : St) :
    Prop :=
  Base c (fun _ => k) s0 s ∧ Ptr c k s ∧ c.cell s 8 = c.rc + BitVec.ofNat 64 p ∧ Regs c l k m s0 s

private theorem first (hc : c.ok frodo_squeeze3_words) :
    Seg c.tops c.pc frodo_squeeze3_words (ins c.pc 0) c.start (ins c.pc at_block) (AtBlock c 0) :=
  entry hc (by decide) entry_ok fun _ _ hw hb hp hq => ⟨hb, hp, fun _ => ⟨hq,
    state_entry (c := c) 2 ▸ lazy_laneW (hw _ (.head _)) (waits_loadT 1 400)⟩⟩

private theorem head (hc : c.ok frodo_squeeze3_words) (k : Nat) :
    Seg c.tops c.pc frodo_squeeze3_words (ins c.pc at_block) (AtBlock c k) (ins c.pc at_round)
      (AtRound c k 0 home 0) := by
  refine inner hc head_ok [] ⟨rfl, by simp [top, Cfg.tops], by simp⟩ nofun
    (fun _ _ _ _ _ hp => absurd hp List.not_mem_nil) ?_
  intro s0 s σ s' _ hb hP _ _ hw hk hb'
  simp only [List.forall_mem_cons] at hw
  refine ⟨hb', hP.1.kept hk, ?_, fun hD => ⟨fun h hh => paired_kept hw.2.1 ((hP.2 hD).1 h hh),
    lazy_kept hw.2.2.1 (hP.2 hD).2⟩⟩
  rw [got_cell hw.1 (.head _), eval_fr, hb.first, BitVec.add_zero]

private theorem round (hc : c.ok frodo_squeeze3_words) {r d lo hi : Nat}
    (hok : roundPasses r d lo hi = true) (hr : r < 4) (hd : d ≤ 32) (k : Nat) {u : Nat}
    (hu : u < 6) :
    Seg c.tops c.pc frodo_squeeze3_words (ins c.pc lo)
      (AtRound c k (32 * u) (placed r) (4 * u + r))
      (ins c.pc hi) fun g s0 s => (d ≠ 0 → (s.fl = false ↔ 32 * u + d < 192)) ∧
        AtRound c k (32 * u + d) (placed (r + 1)) (4 * u + r + 1) g s0 s := by
  refine inner hc hok [(3, 32 * u)] ⟨rfl, by simp [roundL, top, Cfg.tops]; omega,
    by simp [roundL]⟩ (by simp [roundL]) ?_ ?_
  · intro s0 s _ hP
    simp only [roundL, List.zip_cons_cons, List.forall_mem_cons, eval_fr, hP.2.1]
    exact ⟨(BitVec.add_zero _).symm, nofun⟩
  · intro s0 s σ s' hm hb hP hchk ha hw hk hb'
    have hw := hw _ (.head _)
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hchk
    have h8 := T.eval_plus _ _ d (eval_fr (c := c) (s := s) [(3, 32 * u)] 8)
    rw [hP.2.1, add_ofNat_add_ofNat] at h8
    refine ⟨fun h0 => ?_, hb', hP.1.kept hk, by rw [got_cell hw (.head _), h8], fun hD => ?_⟩
    · refine (hw.zf ((fr 8).plus d, fr 16) (by simp [stepW, h0])).trans ?_
      rw [h8, eval_fr, hb.last]
      exact rc_ne (by omega)
    · have hrc := eval_rc (i := 1) (o := 8 * r) (ir := 4 * u + r) (ps := [(0, 0), (3, 32 * u)])
        hc hm hD rfl (by omega) (by omega)
      exact ⟨fun h hh => paired_round hh ha h2 ((hP.2.2 hD).1 h hh) hrc,
        lazy_round ha h1 (hP.2.2 hD).2 hrc⟩

private theorem rounds (hc : c.ok frodo_squeeze3_words) (k : Nat) :
    Seg c.tops c.pc frodo_squeeze3_words (ins c.pc at_round) (AtRound c k 0 home 0)
      (ins c.pc (at_to_round + 1)) (AtRound c k 192 home 24) := by
  refine Seg.loop (I := fun u => AtRound c k (32 * u) home (4 * u)) (k := 6) (by decide)
    fun u hu => ?_
  refine ((round hc round0_ok (by decide) (by decide) k hu).trans ?_).trans
    (Seg.bne hc.apart (i := at_to_round) (by decide +kernel) _)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round hc round1_ok (by decide) (by decide) k hu).trans ?_)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round hc round2_ok (by decide) (by decide) k hu).trans ?_)
  refine (Seg.imp fun _ _ _ _ h => h.2).trans
    ((round hc round3_ok (by decide) (by decide) k hu).trans ?_)
  exact Seg.imp fun _ _ _ _ h => ⟨(h.1 (by decide)).trans (by omega), h.2⟩

private theorem store (hc : c.ok frodo_squeeze3_words) {k : Nat} (hk : k < c.blocks) :
    Seg c.tops c.pc frodo_squeeze3_words (ins c.pc (at_to_round + 1)) (AtRound c k 192 home 24)
      (ins c.pc at_to_block) fun g s0 s => (s.fl = false ↔ k + 1 < c.blocks) ∧
        AtBlock c (k + 1) g s0 s := by
  have := hc.row
  refine inner hc store_ok
    [(1, 0 * c.stride + 168 * k), (1, 1 * c.stride + 168 * k), (1, 2 * c.stride + 168 * k)]
    ⟨rfl, by simp [storeL, top, Cfg.tops]; omega, by simp [storeL]; omega⟩ ?_ ?_ ?_
  · simp only [storeL, List.zip_cons_cons, List.forall_mem_cons]
    refine ⟨fun _ => ⟨0, ?_⟩, fun _ => ⟨1, ?_⟩, fun _ => ⟨2, ?_⟩, nofun⟩ <;>
      exact ⟨hk, rfl, trivial⟩
  · intro s0 s hb hP
    simp only [storeL, List.zip_cons_cons, List.forall_mem_cons, T.eval.eq_6, FX.eval, eval_fr,
      hP.1.out, hb.stride, BitVec.shiftLeft_zero, add_ofNat_add_ofNat]
    refine ⟨?_, ?_, ?_, nofun⟩ <;> exact congrArg (c.out + BitVec.ofNat 64 ·) (by omega)
  · intro s0 s σ s' _ hb hP _ _ hw _ hb'
    simp only [List.forall_mem_cons] at hw
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
    refine ⟨(hP.1.next hc hk h1).1, hb'.grow fun r hr => .inr ⟨rfl, hk, fun hD l hl => ?_⟩,
      (hP.1.next hc hk h1).2, fun hD => ⟨fun h hh => paired_kept h2 ((hP.2.2 hD).1 h hh),
        lazy_kept h3 (hP.2.2 hD).2⟩⟩
    have h0 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h0 with rfl | rfl | rfl
    · rw [← paired_store (by decide) h4 ((hP.2.2 hD).1 0 (by decide)) hl, place_at rfl]
      rfl
    · rw [← paired_store (by decide) h5 ((hP.2.2 hD).1 1 (by decide)) hl, place_at rfl]
      rfl
    · rw [← lazy_storeN h6 (hP.2.2 hD).2 hl (by decide), place_at rfl]
      rfl

private theorem run (hc : c.ok frodo_squeeze3_words) :
    Seg c.tops c.pc frodo_squeeze3_words (ins c.pc 0) c.start (ins c.pc (at_to_block + 1))
      fun _ s0 s => Base c (fun _ => c.blocks) s0 s :=
  ((first hc).trans (Seg.loop (I := AtBlock c) hc.pos fun k hk =>
    (((head hc k).trans (rounds hc k)).trans (store hc hk)).trans
      (Seg.bne hc.apart (i := at_to_block) (by decide +kernel) _))).trans
    (Seg.imp fun _ _ _ _ h => h.1)

/-- The arguments as the shared lemmas take them. -/
private def cfg (out : BitVec 64) (stride : Nat) (states : BitVec 64) (blocks : Nat)
    (rc : BitVec 64) (pc : Nat) (sp ra : BitVec 64) : Cfg 3 224 :=
  ⟨sp - 224#64, out, states, rc, stride, blocks, BitVec.ofNat 64 pc, ra⟩

private theorem whole (out : BitVec 64) (stride : Nat) (states : BitVec 64) (blocks : Nat)
    (rc : BitVec 64) (pc : Nat) (sp ra : BitVec 64) :
    ∃ E, aligned 16 sp ∧ frodo_squeeze3_regions out stride states blocks rc (sp - 224#64) pc →
      Call (cfg out stride states blocks rc pc sp ra).tops (BitVec.ofNat 64 pc)
        frodo_squeeze3_words ra (cfg out stride states blocks rc pc sp ra).args
        (cfg out stride states blocks rc pc sp ra).post E := by
  refine events_of_imp fun ⟨hal, hr⟩ => ?_
  have hc : (cfg out stride states blocks rc pc sp ra).ok frodo_squeeze3_words := by
    refine ⟨⟨?_, ?_, ?_⟩, aligned_16_sub hal 224 (by decide), hr.pos, hr.row, hr.stride_le⟩
    · have := hr.stride_le
      simp [Cfg.tops, cfg]
      omega
    · simp [Cfg.tops, cfg, hr.frame_out, no_overlap_symm hr.states_frame,
        no_overlap_symm hr.rc_frame, no_overlap_symm hr.states_out,
        no_overlap_symm hr.rc_out]
    · simpa [writable, Cfg.tops, cfg, ← length_bytes_of_words, frodo_squeeze3_mc] using
        And.intro hr.code_frame hr.code_out
  exact call hc exit_ok (by decide +kernel) (run hc)

end Frodo.squeeze3

theorem FRODO_SQUEEZE3_SUBROUTINE_CORRECT (out : BitVec 64) (stride : Nat) (states : BitVec 64)
    (blocks : Nat) (rc : BitVec 64) (A : List (BitVec 64)) (pc : Nat)
    (stackpointer returnaddress : BitVec 64) (hal : aligned 16 stackpointer)
    (hr : frodo_squeeze3_regions out stride states blocks rc (stackpointer - 224#64) pc) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_squeeze3_mc ∧
        st.PC = BitVec.ofNat 64 pc ∧
        (st.registers 31#5) = stackpointer ∧
        (st.registers 30#5) = returnaddress ∧
        passes_args [out, BitVec.ofNat 64 stride, states, BitVec.ofNat 64 blocks, rc] st ∧
        memory_words states 75 (st.memory) = A ∧
        memory_words rc 24 (st.memory) = round_constants)
      (fun st => st.PC = returnaddress ∧
        ∀ r, r < 3 →
          subrange (load_list out (3 * stride) (st.memory)) (r * stride)
              (r * stride + 168 * blocks) =
            squeezed (group A r) 168 (168 * blocks))
      (frame [(stackpointer - 224#64, 224), (out, 3 * stride)]) := by
  rintro st ⟨hcode, hpc, rfl, h30, hargs, rfl, hrc⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, (h.2.2.2.2 hrc :)⟩, h.2.2.2.1⟩)
    ((Frodo.squeeze3.whole out stride states blocks rc pc _ returnaddress).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

theorem FRODO_SQUEEZE3_SUBROUTINE_SAFE :
    ∃ trace_of : BitVec 64 → Nat → BitVec 64 → Nat → BitVec 64 → Nat → BitVec 64 → BitVec 64 →
        List trace_event,
      ∀ (e : List trace_event) (out : BitVec 64) (stride : Nat) (states : BitVec 64) (blocks : Nat)
        (rc : BitVec 64) (pc : Nat) (stackpointer returnaddress : BitVec 64),
        aligned 16 stackpointer →
        frodo_squeeze3_regions out stride states blocks rc (stackpointer - 224#64) pc →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) frodo_squeeze3_mc ∧
            st.PC = BitVec.ofNat 64 pc ∧
            (st.registers 31#5) = stackpointer ∧
            (st.registers 30#5) = returnaddress ∧
            passes_args [out, BitVec.ofNat 64 stride, states, BitVec.ofNat 64 blocks, rc] st ∧
            st.events = e)
          (fun st => st.PC = returnaddress ∧
            ∃ e2, st.events = e2 ++ e ∧
              e2 = trace_of out stride states blocks rc pc stackpointer returnaddress ∧
              trace_within e2
                [(stackpointer - 224#64, 224), (out, 3 * stride), (states, 600), (rc, 192)]
                [(stackpointer - 224#64, 224), (out, 3 * stride)])
          (frame [(stackpointer - 224#64, 224), (out, 3 * stride)]) := by
  refine ⟨fun out stride states blocks rc pc sp ra =>
    (Frodo.squeeze3.whole out stride states blocks rc pc sp ra).choose, ?_⟩
  rintro e out stride states blocks rc pc _ ra hal hr st ⟨hcode, hpc, rfl, h30, hargs, rfl⟩
  simp only [arm_sim, passes_args] at hargs
  exact returns_with_mono (fun _ h => ⟨⟨h.1, _, h.2.1, rfl, h.2.2.1⟩, h.2.2.2.1⟩)
    ((Frodo.squeeze3.whole out stride states blocks rc pc _ ra).choose_spec ⟨hal, hr⟩ ()
      st hcode hpc hal h30 ⟨(BitVec.sub_add_cancel _ _).symm, hargs⟩)

end FrodoAsm.Arm
