import Small.TopTwo
/-! The return from functions outside the code, and what they may read. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

theorem rd_mapIdx (a : Array Nat) (f : Nat → Nat → Nat) (i : Nat) : rd (a.mapIdx f) i = if i < a.size then f i (rd a i) else 0 := by
  unfold rd
  split <;> simp [*]
theorem rd_big {a : Array Nat} {i : Nat} (h : ¬i < a.size) : rd a i = 0 := by simp [rd, h]
/-- The return from a function outside the code. -/
theorem leave_ok {c : Call} {m : State} (hL : Lay c m.mem.size) (hT : c.T.Ok) {regs : List Nat} {free : Nat → Bool} {sp ra : Nat}
    (hs : Sized m) (hsp : m.reg c.T.sp = sp) (hr : c.T.sp ∉ regs) (hp : c.rights.stack.1 ≤ sp ∧ sp ≤ c.top)
    (hf : ∀ a, sp ≤ a → a < c.top + c.over → free a = false)
    (hb : (if c.T.pushes then load m.mem sp 8 else m.reg 30) = ra ∧ ra < 2 ^ 64) (ip : m.ip < 2 ^ 64) :
    ∃ t, c.leave m regs free = some t ∧ t.ip = ra ∧ Sized t ∧ t.reg c.T.sp = sp + c.over ∧
      (∀ r, r ∉ regs → r ≠ c.T.sp → t.reg r = m.reg r) ∧ t.mem.size = m.mem.size ∧ t.done = m.done ∧
      ∀ a, ¬(c.rights.stack.1 ≤ a ∧ a < sp) → free a = false → rd t.mem a = rd m.mem a := by
  obtain ⟨u, hu, u1, u2, u3, u4, u5, u6⟩ : ∃ u : State, c.leave m regs free =
      ((if c.T.pushes then Mop.ret (some c.T.sp) else .jump none (m.reg 30 + 2 ^ 64 - m.ip)).run c.rights u none).map (·.1) ∧
      u.ip = m.ip ∧ Sized u ∧ (∀ r, r ∉ regs → u.reg r = m.reg r) ∧ u.mem.size = m.mem.size ∧ u.done = m.done ∧
      ∀ a, ¬(c.rights.stack.1 ≤ a ∧ a < sp) → free a = false → rd u.mem a = rd m.mem a := by
    refine ⟨{ m with
      r := m.r.mapIdx fun i v => if i ∈ regs then rd (c.junk m).r i % 2 ^ (if i < 32 then 64 else 128) else v
      mem := m.mem.mapIdx fun a v => if c.rights.stack.1 ≤ a ∧ a < m.reg c.T.sp ∨ free a then rd (c.junk m).mem a else v
      flag := (c.junk m).flag, ghost := (c.junk m).ghost }, ?_, rfl, ⟨by simp [hs.1], fun r => ?_⟩, fun r e => ?_, by simp, rfl, fun a e e' => ?_⟩
    · rw [Option.map_eq_bind]; rfl
    · show rd (Array.mapIdx _ _) r < _
      rw [rd_mapIdx]
      split
      · split
        · exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · exact hs.2 r
      · exact Nat.two_pow_pos _
    · show rd (Array.mapIdx _ _) r = rd m.r r
      rw [rd_mapIdx, if_neg e]
      split
      · rfl
      · exact (rd_big ‹_›).symm
    · show rd (Array.mapIdx _ _) a = _
      have n : ¬(c.rights.stack.1 ≤ a ∧ a < sp ∨ free a = true) := by rw [e']; simpa using e
      rw [rd_mapIdx, hsp, if_neg n]
      split
      · rfl
      · exact (rd_big ‹_›).symm
  have st := hL.stack
  have z := hL.size
  have s32 := hT.regs.2.1
  rw [hu]
  cases e : c.T.pushes
  · have o : c.over = 0 := by simp [Call.over, e]
    rw [e] at hb
    simp only [Bool.false_eq_true, if_false] at hb ⊢
    have j : (u.ip + (m.reg 30 + 2 ^ 64 - m.ip)) % 2 ^ 64 = ra := by rw [u1, hb.1]; omega
    refine ⟨{ u with ip := ra }, by simp only [Mop.run, j, Option.map_some], rfl, ⟨u2.1, u2.2⟩,
      by rw [o]; exact (u3 _ hr).trans hsp, fun r a _ => u3 r a, u4, u5, u6⟩
  · have o : c.over = 8 := by simp [Call.over, e]
    rw [e] at hb
    simp only [if_true] at hb ⊢
    have us : u.reg c.T.sp = sp := (u3 _ hr).trans hsp
    have i : inside [c.rights.stack] sp 8 = true := inside_stack hp.1 (by omega)
    have g := fun r => reg_put (m := u) (d := c.T.sp) (v := sp + 8) (r := r) u2.1 (by omega)
    have sz : Sized (u.set c.T.sp (sp + 8)) := u2.put (by rw [if_pos s32]; omega)
    have hl : load u.mem sp 8 = ra := by
      rw [← hb.1]
      exact load_same fun a x y => by rw [u6 a (by omega) (hf a x (by omega))]
    exact ⟨{ u.set c.T.sp (sp + 8) with ip := ra }, by simp [Mop.run, popped, us, i, hl], rfl, ⟨sz.1, sz.2⟩,
      by rw [o]; exact (g _).trans (if_pos rfl), fun r a b => ((g r).trans (if_neg b)).trans (u3 r a), u4, u5, u6⟩

theorem mapM_mono {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, ∀ b, f a = some b → g a = some b) {r : List β}
    (e : l.mapM f = some r) : l.mapM g = some r := by
  induction l generalizing r with
  | nil => simpa using e
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨b, e1, r', e2, e3⟩ := e
    exact ⟨b, h a List.mem_cons_self b e1, r', ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) e2, e3⟩
theorem Enters.writes {c : Call} {m0 i fp sp ra vs} {s : Ir.St} {m : State} (h : Enters c m0 i fp sp ra vs s m) {a n : Nat}
    (k : inside s.write a n = true) : inside (c.rights.write.drop 1) a n = true ∨ (c.P.work ≤ a ∧ a + n ≤ fp) := by
  obtain ⟨r, hr, x, y⟩ := inside_iff.1 k
  rcases h.write r hr with e | e
  · exact .inl (inside_iff.2 ⟨r, e, x, y⟩)
  · exact .inr (by omega)
theorem Enters.write' {c : Call} {m0 i fp sp ra vs} {s : Ir.St} {m : State} (h : Enters c m0 i fp sp ra vs s m) {a n : Nat}
    (k : inside s.write a n = true) : inside c.rights.write a n = true := by
  have := h.room
  rcases h.writes k with e | e
  · exact inside_mono e fun r hr => mem_drop_write hr
  · exact inside_work e.1 (by omega)
theorem Enters.may {c : Call} {m0 i fp sp ra vs} {s : Ir.St} {m : State} (h : Enters c m0 i fp sp ra vs s m) {a n : Nat}
    (k : inside (s.read ++ s.write) a n = true) : inside (c.rights.read ++ c.rights.write) a n = true := by
  rw [inside_append, Bool.or_eq_true] at k
  rcases k with k | k
  · exact inside_left (h.read ▸ k)
  · exact inside_right (h.write' k)
theorem Enters.bytes {c : Call} {m0 i fp sp ra vs} {s : Ir.St} {m : State} (h : Enters c m0 i fp sp ra vs s m) {a n : Nat} {b : Bytes}
    (k : bytesOf s a n = some b) : c.read m a n = some b := by
  unfold bytesOf at k
  split at k <;> cases k
  rename_i k
  unfold Call.read
  rw [if_pos (h.may k)]
  exact congrArg some (bytes_congr fun x y z => (h.agree.2.2 x (inside_sub k y (by omega))).symm)

end Small
