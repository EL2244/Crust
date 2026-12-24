import Proof.Bridge.Mem
import Proof.Bridge.Stack
import Proof.Common.MemFrame
import Spec.ArmStatements

/-! # The statements of an aarch64 routine that is entered at its landing pad -/

namespace FrodoAsm.Arm

open Isa Isa.Core Spec.Arm

variable {mc : List Byte} {pc sp ra : W} {args : List W} {ro rd ws : List (W × Nat)}

/-- The event of the pad. -/
def landed (pc : W) : Event := ⟨pc, 0, 0, false, []⟩

theorem entry_loaded {m : Mem} (h : m.bytes pc (entry mc).length = entry mc) :
    m.bytes pc 4 = landing ∧ m.bytes (pc + 4) mc.length = mc :=
  (load_list_append pc landing mc m).1 h

theorem step_landing {s : State} (u : Loc → W) (h : s.mem.bytes s.rip 4 = landing)
    (ha : s.rip.toNat % 4 = 0) :
    stepM A64.fetch watched u s = some ({ s with rip := s.rip + 4 }, landed s.rip) := by
  have g := (load_list_eq_iff s.rip landing s.mem).1 h
  have g0 : s.mem s.rip = 0x5f := (congrArg s.mem (BitVec.add_zero _).symm).trans (g 0 (by decide))
  have g1 : s.mem (s.rip + 1) = 0x24 := g 1 (by decide)
  have g2 : s.mem (s.rip + 2) = 0x03 := g 2 (by decide)
  have g3 : s.mem (s.rip + 3) = 0xd5 := g 3 (by decide)
  have d : A64.decode (0xd5#8 ++ 0x03#8 ++ 0x24#8 ++ 0x5f#8) = some { mn := .a .nop } := by
    decide +kernel
  simp only [stepM, step, Env.seenBy, A64.fetch, ha, ite_true, g0, g1, g2, g3]
  erw [d]
  rfl

theorem aligned_past (h : pc.toNat % 4 = 0) : (pc + 4).toNat % 4 = 0 := by bv_omega

theorem apart_past {r : W × Nat} (h : no_overlap (pc, (entry mc).length) r) :
    no_overlap (pc + 4, mc.length) r :=
  no_overlap_offset h 4 _ (by simp [entry, landing]; omega)

theorem separate_past (h : separate convention (entry mc) pc sp ro ws) :
    separate convention mc (pc + 4) sp ro ws :=
  ⟨h.1, fun w hw r hr => by
    cases hr with
    | head => exact apart_past (h.2 w hw _ (.head _))
    | tail _ hr => exact h.2 w hw r (.tail _ hr)⟩

theorem call_entry {pre : Mem → Prop} {post post' : State → List Event → Prop}
    (h : call convention mc (pc + 4) sp ra args ws pre post)
    (hp : ∀ s es, post s es → post' s (landed pc :: es)) :
    call convention (entry mc) pc sp ra args ws pre post' := by
  rintro s u h1 h2 h3 rfl h5 h6 h7 h8
  obtain ⟨a, b⟩ := entry_loaded h1
  obtain ⟨n, s', es, r, i, c⟩ := h { s with rip := s.rip + 4 } (fun t => u (t + 1)) b
    (aligned_past h2) h3 rfl h5 h6 h7 h8
  refine ⟨n + 1, s', landed s.rip :: es, ?_, fun e he => ?_, c.1, c.2.1, c.2.2.1, c.2.2.2.1,
    hp _ _ c.2.2.2.2⟩
  · have : convention.fetch = A64.fetch := rfl
    simp only [runM, this, step_landing (u 0) a h2] at r ⊢
    rw [r]
  · have l : (entry mc).length = mc.length + 4 := by simp [entry, landing]
    cases he with
    | head => simp [landed, l]
    | tail _ he => have := i e he; bv_omega

theorem correct_entry {pre : Mem → Prop} {post : (Loc → W) → Mem → Prop}
    (h : call_correct convention mc (pc + 4) sp ra args ws pre post) :
    call_correct convention (entry mc) pc sp ra args ws pre post :=
  call_entry h fun _ _ h => h

theorem safe_entry {evs : List Event} (h : call_safe convention mc (pc + 4) sp ra args rd ws evs) :
    call_safe convention (entry mc) pc sp ra args rd ws (landed pc :: evs) :=
  call_entry h fun _ _ h => ⟨congrArg _ h.1, fun e he hs => by
    cases he with
    | head => exact absurd rfl hs
    | tail _ he => exact h.2 e he hs⟩

theorem stack_held_entry {k : Nat} (h : stack_held mc k) : stack_held (entry mc) k := by
  refine ⟨h.1.trans (List.suffix_append ..), fun s last hl hm ha n u t es r hi => ?_⟩
  obtain ⟨a, b⟩ := entry_loaded hm
  have st (v) := step_landing v a ha
  have l : (entry mc).length = mc.length + 4 := by simp [entry, landing]
  have l4 : 4 ≤ mc.length := h.1.length_le
  have past {fs} (hf : before_last (s.rip, (entry mc).length) last fs) :
      before_last (s.rip + 4, mc.length) last fs :=
    fun e he => ⟨(hf e he).1, fun x => apart_past ((hf e he).2 x)⟩
  have q {fs} (hq : quiet fs) : quiet (landed s.rip :: fs) := List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, hq⟩
  cases n with
  | zero =>
    cases r
    refine ⟨fun _ => rfl, fun v t' e _ hs => .inr ⟨rfl, .inl ?_⟩⟩
    cases (st v).symm.trans hs
    exact q nofun
  | succ n =>
    obtain ⟨s1, e, fs, r1, r2, rfl⟩ := Bridge.runM_succ r
    cases (st _).symm.trans r1
    have := h.2 { s with rip := s.rip + 4 } last
      (by rw [hl, l, BitVec.add_assoc, show mc.length + 4 - _ = 4 + (mc.length - 4) by simp; omega,
        BitVec.ofNat_add]; rfl)
      b (aligned_past ha) n _ t fs r2 (past fun e he => hi e (.tail _ he))
    refine ⟨this.1, fun v t' e ne hs => (this.2 v t' e ne hs).imp id (.imp id (.imp q ?_))⟩
    exact fun h m w t'' gs r hg => h m w t'' gs r (past hg)

variable {layout : Frodo.Layout} {L k : Nat}

theorem sample_correct_entry (h : sample_correct mc) : sample_correct (entry mc) :=
  fun x table len X T pc sp ra hc hs =>
    correct_entry (h x table len X T (pc + 4) sp ra hc (separate_past hs))

theorem prep_correct_entry (h : prep_correct mc layout) : prep_correct (entry mc) layout :=
  fun table s rk n b S K pc sp ra hc hs =>
    correct_entry (h table s rk n b S K (pc + 4) sp ra hc (separate_past hs))

theorem as_tile_correct_entry (h : as_tile_correct mc layout k) : as_tile_correct (entry mc) layout k :=
  fun out tab rk st rc n first p g keys states pc sp ra hc hs =>
    correct_entry (h out tab rk st rc n first p g keys states (pc + 4) sp ra hc (separate_past hs))

theorem sa_tile_correct_entry (h : sa_tile_correct mc layout) : sa_tile_correct (entry mc) layout :=
  fun out tab rk st rc n first p g keys states pc sp ra hc hs =>
    correct_entry (h out tab rk st rc n first p g keys states (pc + 4) sp ra hc (separate_past hs))

theorem rows_as_correct_entry (h : rows_as_correct mc layout k) : rows_as_correct (entry mc) layout k :=
  fun out rows table stride n A S pc sp ra hc hs =>
    correct_entry (h out rows table stride n A S (pc + 4) sp ra hc (separate_past hs))

theorem rows_sa_correct_entry (h : rows_sa_correct mc layout) : rows_sa_correct (entry mc) layout :=
  fun out rows table stride first n count B A S pc sp ra hc hs =>
    correct_entry (h out rows table stride first n count B A S (pc + 4) sp ra hc (separate_past hs))

theorem squeeze_correct_entry (h : squeeze_correct mc L k) : squeeze_correct (entry mc) L k :=
  fun out states rc stride blocks A pc sp ra hc hs =>
    correct_entry (h out states rc stride blocks A (pc + 4) sp ra hc (separate_past hs))

theorem keccak_correct_entry (h : keccak_correct mc k) : keccak_correct (entry mc) k :=
  fun a rc A pc sp ra hs =>
    correct_entry (h a rc A (pc + 4) sp ra (separate_past hs))

theorem sample_safe_entry (h : sample_safe mc) : sample_safe (entry mc) :=
  let ⟨f, h⟩ := h
  ⟨fun x table len pc ra => landed pc :: f x table len (pc + 4) ra,
    fun x table len pc sp ra hc hs =>
      safe_entry (h x table len (pc + 4) sp ra hc (separate_past hs))⟩

theorem prep_safe_entry (h : prep_safe mc) : prep_safe (entry mc) :=
  let ⟨f, h⟩ := h
  ⟨fun table s rk n pc ra => landed pc :: f table s rk n (pc + 4) ra,
    fun table s rk step n pc sp ra hc hs =>
      safe_entry (h table s rk step n (pc + 4) sp ra hc (separate_past hs))⟩

theorem as_tile_safe_entry (h : as_tile_safe mc k) : as_tile_safe (entry mc) k :=
  let ⟨f, h⟩ := h
  ⟨fun out tab rk st rc n first p pc sp ra => landed pc :: f out tab rk st rc n first p (pc + 4) sp ra,
    fun out tab rk st rc n first p pc sp ra hc hs =>
      safe_entry (h out tab rk st rc n first p (pc + 4) sp ra hc (separate_past hs))⟩

theorem sa_tile_safe_entry (h : sa_tile_safe mc layout) : sa_tile_safe (entry mc) layout :=
  let ⟨f, h⟩ := h
  ⟨fun out tab rk st rc n first p pc sp ra => landed pc :: f out tab rk st rc n first p (pc + 4) sp ra,
    fun out tab rk st rc n first p pc sp ra hc hs =>
      safe_entry (h out tab rk st rc n first p (pc + 4) sp ra hc (separate_past hs))⟩

theorem rows_as_safe_entry (h : rows_as_safe mc k) : rows_as_safe (entry mc) k :=
  let ⟨f, h⟩ := h
  ⟨fun out rows table stride n pc fr ra => landed pc :: f out rows table stride n (pc + 4) fr ra,
    fun out rows table stride n pc sp ra hc hs =>
      safe_entry (h out rows table stride n (pc + 4) sp ra hc (separate_past hs))⟩

theorem rows_sa_safe_entry (h : rows_sa_safe mc) : rows_sa_safe (entry mc) :=
  let ⟨f, h⟩ := h
  ⟨fun out rows table stride first n count pc ra => landed pc :: f out rows table stride first n count (pc + 4) ra,
    fun out rows table stride first n count pc sp ra hc hs =>
      safe_entry (h out rows table stride first n count (pc + 4) sp ra hc (separate_past hs))⟩

theorem squeeze_safe_entry (h : squeeze_safe mc L k) : squeeze_safe (entry mc) L k :=
  let ⟨f, h⟩ := h
  ⟨fun out states rc stride blocks pc sp ra => landed pc :: f out states rc stride blocks (pc + 4) sp ra,
    fun out states rc stride blocks pc sp ra hc hs =>
      safe_entry (h out states rc stride blocks (pc + 4) sp ra hc (separate_past hs))⟩

theorem keccak_safe_entry (h : keccak_safe mc k) : keccak_safe (entry mc) k :=
  let ⟨f, h⟩ := h
  ⟨fun a rc pc sp ra => landed pc :: f a rc (pc + 4) sp ra,
    fun a rc pc sp ra hs =>
      safe_entry (h a rc (pc + 4) sp ra (separate_past hs))⟩

end FrodoAsm.Arm
