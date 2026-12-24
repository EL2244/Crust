import Proof.Common.LoadStore
import Proof.X86.MemOperands
import Proof.Model.X86.Execute
import Proof.X86.Leaf
import Proof.X86.ValueRunReturning
import Proof.X86.LaneRun

/-!
# Places of a code and a loop, for a run in continuation form over lanes

`lane_at` states that what is surely true of a run holds from each state at an offset of the
code. This file carries it over straight-line code, a `JNE` jump, and a loop of `n` passes whose
body is one list of instructions. It also gives the run of a routine that has no frame, whose
postcondition can name the vector registers that are zero after it.
-/

namespace FrodoAsm.X86

open trace_event

/-- The state after a jump from `src` to `dst`. -/
def lane_state.jump (v : lane_state) (src dst : BitVec 64) : lane_state :=
  { v with ev := Jumps src dst :: v.ev }

/-- What is surely true of a run, `Q`, is surely true of each state at offset `o` of the
code `code` at `pc` that has the state `v` and the mask registers `masks`. -/
def lane_at (Q : X86State → Prop) (code : List (BitVec 8)) (pc : Nat) (masks : BitVec 3 → BitVec 64)
    (o : Nat) (v : lane_state) : Prop :=
  ∀ (simd : BitVec 5 → BitVec 512) (fl : Bool), lane_rel simd fl v →
    holds_code ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, v.regs, simd, masks, fl, v.mem, v.ev⟩
      (BitVec.ofNat 64 pc) code →
    surely x86_body Q
      ⟨BitVec.ofNat 64 pc + BitVec.ofNat 64 o, v.regs, simd, masks, fl, v.mem, v.ev⟩

variable {Q : X86State → Prop} {code : List (BitVec 8)} {pc : Nat} {masks : BitVec 3 → BitVec 64}
  {rr ws : List (BitVec 64 × Nat)}

/-- Over a list of instructions, from the state that it leaves. -/
theorem lane_at_run {o o' : Nat} {is : List instruction} (hdec : straight_decoded code o is o')
    (hall : is.all lane_class = true)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (BitVec.ofNat 64 pc, code.length) r)
    {v : lane_state} {evs : List trace_event} (hev : (lane_run is v).ev = evs ++ v.ev)
    (hin : trace_within evs rr ws)
    (h : lane_at Q code pc masks o' (lane_run is v)) : lane_at Q code pc masks o v := by
  intro simd fl hrel hcode
  have htr : trace_within (lane_trace is v) rr ws := by
    rw [lane_trace_of_ev hall hev]
    exact hin
  refine surely_lane_run hdec hall hno Q v simd masks fl hrel htr hcode ?_
  intro simd' fl' hrel'
  exact h simd' fl' hrel'
    (holds_code_of_agrees_outside hcode (lane_run_agrees hall htr) hno)

/-- Over `JNE`, to `t` where the zero flag is clear. -/
theorem lane_at_jne {o o' t n : Nat} {l : List (BitVec 8)} {op : operand} {w : BitVec 64}
    (hl : (code.drop o).take n = l) (hd : decodes_to l (JCC .IfNotZero op))
    (hop : (∃ i : BitVec 8, op = Imm8 i ∧ w = sign_ext i) ∨
      ∃ i : BitVec 32, op = Imm32 i ∧ w = sign_ext i)
    (ho : o + l.length = o') (ht : BitVec.ofNat 64 o' + w = BitVec.ofNat 64 t)
    {v : lane_state} {eq : Bool} (hzf : v.zf = some eq)
    (h : lane_at Q code pc masks (if eq then o' else t)
      (v.jump (BitVec.ofNat 64 pc + BitVec.ofNat 64 o')
        (BitVec.ofNat 64 pc + BitVec.ofNat 64 (if eq then o' else t)))) :
    lane_at Q code pc masks o v := by
  intro simd fl hrel hcode
  have hflag := hrel.flag eq hzf
  have htarget : BitVec.ofNat 64 pc + (BitVec.ofNat 64 o' + w) =
      BitVec.ofNat 64 pc + BitVec.ofNat 64 t := congrArg (BitVec.ofNat 64 pc + ·) ht
  -- The state after the jump is in the relation, and its code is in its memory.
  have hnext := h simd fl (lane_rel_congr hrel rfl rfl rfl)
    (holds_code_of_memory_eq hcode rfl)
  refine surely_x86_step_at (BitVec.ofNat 64 pc) code o l hcode hl rfl hd nofun ?_
  rw [ho]
  have hw : gpr_source v.regs v.mem op = w := by
    rcases hop with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ <;> rfl
  rw [after_jump]
  subst hflag
  cases fl <;> simpa [jump_target, condition.holds, hw, BitVec.add_assoc, htarget, lane_state.jump]
    using hnext

/-- A loop of `n` passes, with `0 < n`, whose body is one list of instructions closed by a `JNE`
back to `top`, with the events of `vloop_events`. -/
theorem lane_loop {top test done n nl : Nat} {body : List instruction} {l : List (BitVec 8)}
    {op : operand} {w : BitVec 64} (hdec : straight_decoded code top body test)
    (hall : body.all lane_class = true)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (BitVec.ofNat 64 pc, code.length) r)
    (hl : (code.drop test).take nl = l) (hd : decodes_to l (JCC .IfNotZero op))
    (hop : (∃ i : BitVec 8, op = Imm8 i ∧ w = sign_ext i) ∨
      ∃ i : BitVec 32, op = Imm32 i ∧ w = sign_ext i)
    (ho : test + l.length = done) (ht : BitVec.ofNat 64 done + w = BitVec.ofNat 64 top)
    {I : Nat → lane_state → Prop} {evs : Nat → List trace_event}
    (hjump : ∀ (u : Nat) (v : lane_state) (src dst : BitVec 64), I u v → I u (v.jump src dst))
    (hin : ∀ u : Nat, u < n → trace_within (evs u) rr ws)
    (hbody : ∀ (u : Nat) (v : lane_state), u < n → I u v →
      I (u + 1) (lane_run body v) ∧ (lane_run body v).ev = evs u ++ v.ev ∧
        (lane_run body v).zf = some (decide (u + 1 = n)))
    (hpos : 0 < n) {v : lane_state} {ev0 : List trace_event} (h0 : I 0 v) (hev0 : v.ev = ev0)
    (hend : ∀ v' : lane_state, I n v' → v'.ev = vloop_events top done pc n evs n ++ ev0 →
      lane_at Q code pc masks done v') : lane_at Q code pc masks top v := by
  have key : ∀ (left u : Nat), u + left = n → 0 < left → ∀ v : lane_state, I u v →
      v.ev = vloop_events top done pc n evs u ++ ev0 → lane_at Q code pc masks top v := by
    intro left
    induction left with
    | zero =>
      -- No pass is left, against the hypothesis.
      intro u _ h
      exact absurd h (Nat.lt_irrefl 0)
    | succ left ih =>
      intro u hu _ v hI hev
      have hun : u < n := by omega
      obtain ⟨hI', hev', hzf⟩ := hbody u v hun hI
      refine lane_at_run hdec hall hno hev' (hin u hun) ?_
      generalize lane_run body v = x at hI' hev' hzf ⊢
      refine lane_at_jne hl hd hop ho ht hzf ?_
      have hevj : (x.jump (BitVec.ofNat 64 pc + BitVec.ofNat 64 done) (BitVec.ofNat 64 pc +
          BitVec.ofNat 64 (if decide (u + 1 = n) = true then done else top))).ev =
          vloop_events top done pc n evs (u + 1) ++ ev0 := by
        show Jumps _ _ :: x.ev = _
        rw [hev', hev, vloop_events, vloop_next, List.cons_append, List.append_assoc]
        by_cases hlast : u + 1 = n
        · rw [ite_eq_left hlast, ite_eq_left (decide_eq_true hlast)]
        · rw [ite_eq_right hlast, ite_eq_right (by rw [decide_eq_false hlast]; decide)]
      by_cases hlast : u + 1 = n
      · rw [ite_eq_left (decide_eq_true hlast)] at hevj ⊢
        have hIn : I n x := hlast ▸ hI'
        refine hend _ (hjump _ _ _ _ hIn) ?_
        rw [hevj, hlast]
      · rw [ite_eq_right (by rw [decide_eq_false hlast]; decide)] at hevj ⊢
        exact ih (u + 1) (by omega) (by omega) _ (hjump _ _ _ _ hI') hevj
  exact key n 0 (Nat.zero_add n) hpos v h0 hev0

/-- The run of a routine that has no frame, from its first instruction through its return at
offset `o3`. `hbody` is its run up to the return, for every `Q` that is surely true of the
states at the return that have `Post`, the events `evs`, the registers that the calling
convention keeps, and the vector registers `cleared` zero. -/
theorem lane_routine_run {tmc : List (BitVec 8)} {o3 : Nat} (hret : (tmc.drop o3).take 1 = [0xc3])
    {stackpointer returnaddress : BitVec 64} {P : (BitVec 4 → BitVec 64) → Prop}
    {Post : Memory → Memory → Prop} {cleared : BitVec 5 → Prop} {evs : List trace_event}
    (hslot : ∀ r : BitVec 64 × Nat, r ∈ ws → no_overlap (stackpointer, 8) r)
    (hbody : ∀ (Q : X86State → Prop) (masks : BitVec 3 → BitVec 64)
        (v : lane_state), P v.regs → v.zf = none →
      (∀ w : lane_state, w.ev = evs ++ v.ev → Post v.mem w.mem →
        (∀ i : BitVec 4, i = 4 ∨ i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → w.regs i = v.regs i) →
        (∀ j : BitVec 5, cleared j → w.zero j = true) →
        agrees_outside ws v.mem w.mem → lane_at Q tmc pc masks o3 w) →
      lane_at Q tmc pc masks 0 v) :
    value_run_segment tmc pc ws stackpointer returnaddress
      (fun regs _ _ => regs 4#4 = stackpointer ∧ P regs)
      (fun _ mem regs' simd' mem' => regs' 4#4 = stackpointer + 8#64 ∧ Post mem mem' ∧
        ∀ j : BitVec 5, cleared j → simd' j = 0#512)
      (BitVec.ofNat 64 pc) returnaddress (leaf_events o3 pc stackpointer returnaddress evs) := by
  intro Q regs simd masks fl mem ev hcode hP hmem hQ
  have hstart : BitVec.ofNat 64 pc + BitVec.ofNat 64 0 = BitVec.ofNat 64 pc := BitVec.add_zero _
  have key := hbody (fun r => Model.X86.at_ret r ∧ after (x86 r) Q) masks
    ⟨regs, fun j => low64 (simd j), fun _ => false, none, mem, ev⟩ hP.2 rfl ?_ simd fl
    ⟨fun _ => rfl, nofun, nofun⟩ (holds_code_of_memory_eq hcode rfl)
  · rw [hstart] at key
    exact key
  · intro w hev hPost hkeep hclear hagree simd' fl' hrel hcode'
    have hsp : w.regs 4#4 = stackpointer := (hkeep 4#4 (.inl rfl)).trans hP.1
    have hret' : load64 stackpointer w.mem = returnaddress :=
      (load64_of_agrees_outside hagree stackpointer hslot).trans hmem
    refine surely_word_ret hret Q w.regs simd' masks fl' w.mem w.ev stackpointer returnaddress
      hcode' hsp hret' ?_
    have hlast := hQ (upd w.regs 4#4 (stackpointer + 8#64)) simd' fl' w.mem
      ⟨upd_same _ _ _, hPost, fun j hj => hrel.zeros j (hclear j hj)⟩ (fun i hi => ?_) hagree
    · rw [hev]
      exact hlast
    · have hne : i ≠ 4#4 := by
        rintro rfl
        exact absurd hi (by decide)
      exact (upd_ne _ _ _ _ hne).trans (hkeep i (.inr hi))

end FrodoAsm.X86
