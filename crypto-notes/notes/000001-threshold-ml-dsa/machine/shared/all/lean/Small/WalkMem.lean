import Small.WalkVal
/-! How the invariant follows reads and writes of memory. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
attribute [local irreducible] load store
variable {x : Scope} {val : Nat → Nat} {E : Num} {s s' : Ir.St} {m m' : State} {k n v l a : Nat}

theorem Base.writable (b : Base x s m) (ok : x.Ok) (h : inside s.write a n = true) : inside x.c.rights.write a n = true := by
  obtain ⟨r, hr, p, q⟩ := inside_iff.1 h
  have fr := ok.frame
  rcases b.write.1 r hr with k | k
  · rcases ok.write0 r k with k | k
    · exact inside_iff.2 ⟨r, mem_drop_write k, p, q⟩
    · exact inside_work (by omega) (by omega)
  · exact inside_work (by omega) (by omega)
theorem Base.readable (b : Base x s m) (ok : x.Ok) (h : inside (s.read ++ s.write) a n = true) :
    inside (x.c.rights.read ++ x.c.rights.write) a n = true ∧ load m.mem a n = load s.mem a n ∧ a + n ≤ m.mem.size := by
  have g : inside (x.c.rights.read ++ x.c.rights.write) a n = true := by
    rw [inside_append, Bool.or_eq_true] at h
    rcases h with h | h
    · exact inside_left (b.read ▸ h)
    · exact inside_right (b.writable ok h)
  refine ⟨g, load_same fun i p q => (b.agree.2.2 i (inside_sub h p (by omega))).symm, ?_⟩
  rw [inside_append, Bool.or_eq_true] at g
  rw [b.size]
  exact g.elim ok.lay.read ok.lay.write
/-- The intermediate code cannot reach the words of the allocator, the workspace above the frame, or the stack. -/
theorem Base.hidden (b : Base x s m) (ok : x.Ok) (h : inside (s.read ++ s.write) a 1 = true) :
    ¬(x.fp ≤ a ∧ a < x.fp + x.gap) ∧ ¬(x.fp + x.frame ≤ a ∧ a < x.c.P.work + x.c.work) ∧
      ¬(x.c.rights.stack.1 ≤ a ∧ a < x.c.top + x.c.over) := by
  have fr := ok.frame
  refine ⟨fun k => ?_, fun k => ?_, fun k => ok.lay.st k.1 k.2 (b.readable ok h).1⟩ <;>
  · rw [inside_append, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ok.lay.rw (b.read ▸ h) (inside_work (by omega) (by omega))
    · obtain ⟨r, hr, p, q⟩ := inside_iff.1 h
      rcases b.write.1 r hr with j | j
      · rcases ok.write0 r j with j | j
        · exact ok.lay.wk (by omega) (by omega) (inside_iff.2 ⟨r, j, p, q⟩)
        · omega
      · omega
/-- Facts on sp in the body. -/
theorem Scope.Ok.spb (ok : x.Ok) : x.c.rights.stack.1 ≤ x.spb ∧ x.spb + 16 = x.sp + 2 * x.c.over ∧ x.spb + 8 ≤ x.c.top + x.c.over ∧
    x.c.over = over x.c.T ∧ (x.c.over = 8 ∨ x.c.over = 0) := by
  have := ok.stack
  unfold Scope.spb Call.over over at *
  split <;> simp_all <;> omega
/-- Registers, variables and the words of the frames are the same. -/
theorem Val.same (h : Val x val E s m) (ok : x.Ok) (hr : m'.r = m.r) (hv : s'.var = s.var)
    (hm : ∀ a, (x.fp ≤ a ∧ a < x.fp + x.gap) ∨ (x.fp + x.frame ≤ a ∧ a < x.fp + x.frame + 256) → rd m'.mem a = rd m.mem a) :
    Val x val E s' m' := by
  have fr := ok.frame
  refine ⟨fun v k => hv ▸ h.var v k, fun l k => ⟨?_, (h.loc l k).2⟩, h.n, h.hasA, h.hasB⟩
  have := h.loc l k
  rw [← this.1]
  unfold Scope.loc
  split
  · unfold State.reg; rw [hr]
  · refine load_same fun i p q => congrArg (· % 256) (hm i ?_)
    unfold Scope.word at p q
    split at p <;> simp only [*, if_true, if_false] at q <;> omega
/-- A write of the intermediate code. -/
theorem Inv.store (h : Inv x E s m) (ok : x.Ok) (hw : inside s.write a n = true) :
    Inv x E { s with mem := store s.mem a v n } { m with mem := store m.mem a v n } := by
  obtain ⟨b, val, h⟩ := h
  have out : ∀ i, inside (s.read ++ s.write) i 1 = false → rd (Small.store m.mem a v n) i = rd m.mem i := fun i k =>
    rd_store_out (Decidable.byContradiction fun j => by
      rw [inside_right (inside_sub hw (b := i) (k := 1) (by omega) (by omega))] at k; cases k)
  have hid : ∀ i, (x.fp ≤ i ∧ i < x.fp + x.gap) ∨ (x.fp + x.frame ≤ i ∧ i < x.c.P.work + x.c.work) ∨
      (x.c.rights.stack.1 ≤ i ∧ i < x.c.top + x.c.over) → rd (Small.store m.mem a v n) i = rd m.mem i := fun i k =>
    out i (Bool.eq_false_iff.2 fun j => by have := b.hidden ok j; omega)
  have sp := ok.spb
  have fr := ok.frame
  refine ⟨⟨b.regs, b.others, ?_, by simp [b.size], b.read, b.write, ⟨by simp [b.agree.1], b.agree.2.1, fun i k => ?_⟩, fun i k => ?_,
    fun i p q r f => ?_⟩, val, h.same ok rfl rfl fun i k => hid i (by omega)⟩
  · rw [← b.back]; exact load_same fun i p q => congrArg (· % 256) (hid i (by omega))
  · show rd (Small.store s.mem a v n) i % 256 = rd (Small.store m.mem a v n) i % 256
    rw [rd_store, rd_store, b.agree.1]
    split
    · rfl
    · exact b.agree.2.2 i k
  · rw [← b.fixed i k]
    refine congrArg (· % 256) (rd_store_out (Decidable.byContradiction fun j => ?_))
    exact ok.lay.rw k (inside_sub (b.writable ok hw) (by omega) (by omega))
  · rw [← b.frame i p q r f]
    refine rd_store_out (Decidable.byContradiction fun j => ?_)
    obtain ⟨z, hz, u, w⟩ := inside_iff.1 hw
    rcases b.write.1 z hz with g | g
    · rw [inside_iff.2 ⟨z, g, by omega, by omega⟩] at p; cases p
    · omega
theorem word_in (hl : 64 ≤ l) (hg : 96 ≤ l → 8 * (l - 96) + 8 ≤ x.gap) :
    (x.fp ≤ x.word l ∧ x.word l + 8 ≤ x.fp + x.gap) ∨ (x.fp + x.frame ≤ x.word l ∧ x.word l + 8 ≤ x.fp + x.frame + 256) := by
  unfold Scope.word; split <;> omega
/-- A write to word l of the frames. -/
theorem Base.spill (b : Base x s m) (ok : x.Ok) (hl : 64 ≤ l) (hg : 96 ≤ l → 8 * (l - 96) + 8 ≤ x.gap) :
    Base x s { m with mem := store m.mem (x.word l) v 8 } := by
  have fr := ok.frame
  have sp := ok.spb
  have w := word_in hl hg
  have out : ∀ i, ¬((x.fp ≤ i ∧ i < x.fp + x.gap) ∨ (x.fp + x.frame ≤ i ∧ i < x.fp + x.frame + 256)) →
      rd (store m.mem (x.word l) v 8) i = rd m.mem i := fun i k => rd_store_out (by omega)
  refine ⟨b.regs, b.others, ?_, by simp [b.size], b.read, b.write, ⟨by simp [b.agree.1], b.agree.2.1, fun i k => ?_⟩, fun i k => ?_,
    fun i p q r w => (out i (by omega)).trans (b.frame i p q r w)⟩
  · rw [← b.back]
    refine load_same fun i p q => congrArg (· % 256) (out i fun j => ?_)
    exact ok.lay.st (a := i) (by omega) (by omega) (inside_right (inside_work (by omega) (by omega)))
  · have := b.hidden ok k
    rw [b.agree.2.2 i k]; exact congrArg (· % 256) (out i (by omega)).symm
  · rw [← b.fixed i k]
    exact congrArg (· % 256) (out i fun j => ok.lay.rw k (inside_work (by omega) (by omega)))
theorem Val.spill (h : Val x val E s m) (b : Base x s m) (ok : x.Ok) (hl : 64 ≤ l) (hg : 96 ≤ l → 8 * (l - 96) + 8 ≤ x.gap)
    (hk : E.Has k) (hv : k ≠ 0 → v = x.den val k) (hv' : v < 2 ^ 64) :
    Val x val (E.setB l k) s { m with mem := store m.mem (x.word l) v 8 } := by
  have fr := ok.frame
  have w := word_in hl hg
  have sz := ok.lay.write (inside_work (c := x.c) (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨h.var, fun j => ?_, h.n, h.hasA, fun j => ?_⟩ <;> simp only [Num.setB, fget_fset hk.1]
  · split
    · rename_i e; subst e
      refine fun e => ⟨?_, hg⟩
      rw [Scope.loc, if_neg (by omega), load_store (by rw [b.size]; omega), Nat.mod_eq_of_lt hv', hv e]
    · rename_i e
      refine fun g => ⟨?_, (h.loc j g).2⟩
      have := h.loc j g
      rw [← this.1]
      unfold Scope.loc
      split
      · rfl
      · refine load_store_out ?_
        unfold Scope.word
        (repeat' split) <;> omega
  · split; exact hk; exact h.hasB j
/-- The range off, len of the frame has become zero. -/
theorem Inv.zeroed (h : Inv x E s m) (ok : x.Ok) {off len : Nat} (h1 : x.gap ≤ off) (h2 : off + len ≤ x.frame) (hr : m'.r = m.r)
    (hd : m'.done = m.done) (hs : m'.mem.size = m.mem.size)
    (hm : ∀ a, rd m'.mem a = if x.fp + off ≤ a ∧ a < x.fp + off + len then 0 else rd m.mem a) :
    Inv x E { s with mem := Ir.zeroed s.mem (x.fp + off) len, write := (x.fp + off, len) :: s.write } m' := by
  obtain ⟨b, val, h⟩ := h
  have fr := ok.frame
  have sp := ok.spb
  have out : ∀ i, ¬(x.fp + off ≤ i ∧ i < x.fp + off + len) → rd m'.mem i = rd m.mem i := fun i k => by rw [hm, if_neg k]
  have rg : ∀ r, m'.reg r = m.reg r := fun r => by unfold State.reg; rw [hr]
  refine ⟨⟨⟨⟨hr ▸ b.regs.1.1, fun r => rg r ▸ b.regs.1.2 r⟩, (rg _).trans b.regs.2.1, (rg _).trans b.regs.2.2⟩,
    fun r p q w => (rg r).trans (b.others r p q w), ?_, hs.trans b.size, b.read, ⟨fun r k => ?_, fun r k => List.mem_cons_of_mem _ (b.write.2 r k)⟩,
    ⟨by simp [b.agree.1, hs], b.agree.2.1.trans hd.symm, fun i k => ?_⟩, fun i k => ?_, fun i p q r w => (out i (by omega)).trans (b.frame i p q r w)⟩,
    val, h.same ok hr rfl fun i k => out i (by omega)⟩
  · rw [← b.back]
    refine load_same fun i p q => congrArg (· % 256) (out i fun j => ?_)
    exact ok.lay.st (a := i) (by omega) (by omega) (inside_right (inside_work (by omega) (by omega)))
  · rcases List.mem_cons.1 k with rfl | k
    · exact .inr ⟨by simp only; omega, by simp only; omega⟩
    · exact b.write.1 r k
  · show rd (Ir.zeroed s.mem (x.fp + off) len) i % 256 = _
    rw [rd_zeroed, hm]
    split
    · rfl
    · refine b.agree.2.2 i ?_
      simp only [inside_append, inside_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k ⊢
      rcases k with k | k | k
      · exact .inl k
      · omega
      · exact .inr k
  · rw [← b.fixed i k]
    exact congrArg (· % 256) (out i fun j => ok.lay.rw k (inside_work (by omega) (by omega)))

end Small
