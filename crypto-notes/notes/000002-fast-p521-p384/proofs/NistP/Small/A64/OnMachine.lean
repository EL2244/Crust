import NistP.Small.Served.A64
/-! # The fields without SVE, on the text as it is assembled

`runsN`, `writtenN` and `wipesN` of neon and words take as their premise that traps lie in the place of the SVE instructions.  Here the premise is the text itself. -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.A64
variable {env : Env} {p : Program} {q : Instr → Bool}

theorem barrier_only {j} (h : barrier (only q p) j) : barrier p j := by
  have k (j : ℕ) (b) (h : ((only q p).code[j]?).map Instr.mn = some (Mn.a (.barrier b))) : (p.code[j]?).map Instr.mn = some (Mn.a (.barrier b)) := by
    simp only [only, List.getElem?_map, Option.map_map] at h
    cases e : p.code[j]? with
    | none => simp [e] at h
    | some i => cases z : q i <;> simp [e, z, trap] at h ⊢; exact h
  simp only [barrier, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact h.imp (k _ _) fun h => ⟨k _ _ h.1, k _ _ h.2⟩

theorem drop_only {P R : Instr → Bool} (a : P trap = false) (b : R trap = false) : ∀ {l : List Instr},
    ((l.map fun i => if q i then i else trap).dropWhile P).head?.any R → (l.dropWhile P).head?.any R
  | [], h => h
  | i :: l, h => by
    cases z : q i
    · simp [z, a, b] at h
    · simp only [List.map_cons, z, ite_true, List.dropWhile_cons] at h ⊢
      split
      · rename_i y; rw [ite_eq_left y] at h; exact drop_only a b h
      · rename_i y; rw [ite_eq_right y] at h; exact h

theorem leaves_only {r} (h : leaves (only q p) r) : leaves p r := by
  simp only [leaves, only, Bool.and_eq_true, ← List.map_drop] at h ⊢
  refine ⟨?_, drop_only rfl (by decide) h.2⟩
  have h := h.1
  rw [List.getElem?_map] at h
  cases e : p.code[r]? with
  | none => simp [e] at h
  | some i => cases z : q i <;> simp only [e, z, Option.map_some, Option.any_some, ite_true] at h ⊢ <;> first | exact h | cases h

theorem under_only {A g w} (h : UnderDit (onlyEnv q env) (only q p) A g w) : UnderDit env p A g w := by
  obtain ⟨⟨c, f, j, v, a, b, e, k⟩, c', f', r, v', a', b', w', e', l, z⟩ := h
  rw [(only_comm (env := env) (p := p)).1, (only_comm (env := env) (p := p)).2] at v v'
  exact ⟨⟨c, f, j, only_valid v, a, b, e, barrier_only k⟩, c', f', r, only_valid v', a', b', w', e', leaves_only l, z⟩

theorem keeps_only {dit g spec} (h : Keeps (onlyEnv q env) (only q p) dit g spec) : Keeps env p dit g spec := by
  obtain ⟨c, f, v, r⟩ := h
  refine ⟨c, f, ?_, r⟩
  by_cases s : g.secret = true
  · rw [ite_eq_left s] at v ⊢; exact ⟨only_over v.1, v.2⟩
  · rw [ite_eq_right s] at v ⊢; exact only_valid v

theorem keeps_base {dit g spec} (h : Keeps (onlyEnv plain env) base dit g spec) : Keeps env machine dit g spec := keeps_only (base_eq ▸ h)
theorem under_base {A g w} (h : UnderDit (onlyEnv plain env) base A g w) : UnderDit env machine A g w := under_only (base_eq ▸ h)
theorem writes_base {C R X F dit D i} (h : Writes (onlyEnv plain env) base C R X F dit D i) : Writes env machine C R X F dit D i :=
  let ⟨s, a, b⟩ := h
  ⟨s, a.imp fun _ _ h => ⟨h.1, base_call ▸ keeps_base h.2⟩, b⟩
theorem digests_base {C : Curve} {X : Format C.p} {F dit D n} (h : Digests (onlyEnv plain env) base X F dit D n) : Digests env machine X F dit D n := by
  unfold Digests at h ⊢
  rw [base_call, ← base_eq] at h
  obtain ⟨c, f, v, r⟩ := h
  exact ⟨c, f, only_valid v, r⟩
theorem wipes_base {F dit D} (h : Wipes (onlyEnv plain env) base F dit D) : Wipes env machine F dit D := by
  unfold Wipes at h ⊢
  rw [base_call, ← base_eq] at h
  obtain ⟨c, v, r⟩ := h
  exact ⟨c, only_valid v, r⟩

variable (hl : Loaded env machine)
include hl

/-- STATUS: `runs384` where the text lies in memory with its SVE instructions. -/
theorem runs_neon384 : ∀ m ∈ modes, ∀ cpu pace, ∀ i < 19, let E := inMode Dumps.neon384 m.1 cpu pace; let g := call machine field384 (E.run i)
    Keeps env machine m.2 g (Promise P384 E neon384 i) ∧ (g.secret → m.1.testBit 3 → UnderDit env machine (aapcs m.2) g true) := fun m hm cpu pace i hi =>
  let h := runs384 (base_loaded hl) m hm cpu pace i hi
  base_call ▸ ⟨keeps_base h.1, fun a b => under_base (h.2 a b)⟩

/-- STATUS: `written384`, the same. -/
theorem written_neon384 : ∀ m ∈ modes, ∀ cpu pace, let E := inMode Dumps.neon384 m.1 cpu pace
    (∀ i < 4, Writes env machine P384 (2 ^ (64 * 6) : ℕ) neon384 field384 m.2 E i) ∧ ∀ n ≤ Dumps.neon384.form.size,
      Digests env machine (C := P384) neon384 field384 m.2 E n ∧ (m.1.testBit 3 → UnderDit env machine (aapcs m.2) (call machine field384 (digestRun E n)) false) := fun m hm cpu pace =>
  let h := written384 (base_loaded hl) m hm cpu pace
  ⟨fun i hi => writes_base (h.1 i hi), fun n hn => ⟨digests_base (h.2 n hn).1, fun b => base_call ▸ under_base ((h.2 n hn).2 b)⟩⟩

/-- STATUS: `wipes384`, the same. -/
theorem wipes_neon384 : ∀ m ∈ modes, ∀ cpu pace, Wipes env machine field384 m.2 (inMode Dumps.neon384 m.1 cpu pace) := fun m hm cpu pace =>
  wipes_base (wipes384 (base_loaded hl) m hm cpu pace)

/-- STATUS: `runs521` where the text lies in memory with its SVE instructions. -/
theorem runs_neon521 : ∀ m ∈ modes, ∀ cpu pace, ∀ i < 19, let E := inMode Dumps.neon521 m.1 cpu pace; let g := call machine field521 (E.run i)
    Keeps env machine m.2 g (Promise P521 E neon521 i) ∧ (g.secret → m.1.testBit 3 → UnderDit env machine (aapcs m.2) g true) := fun m hm cpu pace i hi =>
  let h := runs521 (base_loaded hl) m hm cpu pace i hi
  base_call ▸ ⟨keeps_base h.1, fun a b => under_base (h.2 a b)⟩

/-- STATUS: `written521`, the same. -/
theorem written_neon521 : ∀ m ∈ modes, ∀ cpu pace, let E := inMode Dumps.neon521 m.1 cpu pace
    (∀ i < 4, Writes env machine P521 (2 ^ (64 * 9) : ℕ) neon521 field521 m.2 E i) ∧ ∀ n ≤ Dumps.neon521.form.size,
      Digests env machine (C := P521) neon521 field521 m.2 E n ∧ (m.1.testBit 3 → UnderDit env machine (aapcs m.2) (call machine field521 (digestRun E n)) false) := fun m hm cpu pace =>
  let h := written521 (base_loaded hl) m hm cpu pace
  ⟨fun i hi => writes_base (h.1 i hi), fun n hn => ⟨digests_base (h.2 n hn).1, fun b => base_call ▸ under_base ((h.2 n hn).2 b)⟩⟩

/-- STATUS: `wipes521`, the same. -/
theorem wipes_neon521 : ∀ m ∈ modes, ∀ cpu pace, Wipes env machine field521 m.2 (inMode Dumps.neon521 m.1 cpu pace) := fun m hm cpu pace =>
  wipes_base (wipes521 (base_loaded hl) m hm cpu pace)

/-- STATUS: `runs384w` where the text lies in memory with its SVE instructions. -/
theorem runs_words384 : ∀ m ∈ modes, ∀ cpu pace, ∀ i < 19, let E := inMode Dumps.words384 m.1 cpu pace; let g := call machine field384w (E.run i)
    Keeps env machine m.2 g (Promise P384 E words384 i) ∧ (g.secret → m.1.testBit 3 → UnderDit env machine (aapcs m.2) g true) := fun m hm cpu pace i hi =>
  let h := runs384w (base_loaded hl) m hm cpu pace i hi
  base_call ▸ ⟨keeps_base h.1, fun a b => under_base (h.2 a b)⟩

/-- STATUS: `written384w`, the same. -/
theorem written_words384 : ∀ m ∈ modes, ∀ cpu pace, let E := inMode Dumps.words384 m.1 cpu pace
    (∀ i < 4, Writes env machine P384 (2 ^ (64 * 6) : ℕ) words384 field384w m.2 E i) ∧ ∀ n ≤ Dumps.words384.form.size,
      Digests env machine (C := P384) words384 field384w m.2 E n ∧ (m.1.testBit 3 → UnderDit env machine (aapcs m.2) (call machine field384w (digestRun E n)) false) := fun m hm cpu pace =>
  let h := written384w (base_loaded hl) m hm cpu pace
  ⟨fun i hi => writes_base (h.1 i hi), fun n hn => ⟨digests_base (h.2 n hn).1, fun b => base_call ▸ under_base ((h.2 n hn).2 b)⟩⟩

/-- STATUS: `wipes384w`, the same. -/
theorem wipes_words384 : ∀ m ∈ modes, ∀ cpu pace, Wipes env machine field384w m.2 (inMode Dumps.words384 m.1 cpu pace) := fun m hm cpu pace =>
  wipes_base (wipes384w (base_loaded hl) m hm cpu pace)

end NistP.Small.A64
