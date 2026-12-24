import NistP.Small.A64.Cleared
/-! # What a run on secrets leaves in memory, byte by byte -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.A64
set_option maxRecDepth 100000
variable {env : Env} {p : Program} {g : Call} {dit : W}

/-- A byte of out, or of a cell that the run names as a result -/
def Output (p : Program) (g : Call) (β : ℕ → W) (a : W) : Prop :=
  (∃ o < g.out, a = addr β (p.data.length + 6) o) ∨ ∃ o, o / 8 ∈ g.memOut ∧ a = addr β (p.data.length + 2) o

/-- Two calls at the same addresses, with the same registers of the caller and elements and otherwise any inputs, return, and a byte that did not differ before differs only in the output or below FIELD_AT in the memory (where Clears has zeros). -/
def Unmarked (env : Env) (p : Program) (g : Call) (dit : W) : Prop := ∀ β x x' s s' u u', Begins env p g dit β x s → Begins env p g dit β x' s' →
  (∀ i, i = g.atControl ∨ g.atControl + fieldAt < i → x.getD i 0 = x'.getD i 0) → ∃ n t e n' t' e', Isa.Core.run env n u s = some (t, e) ∧ Isa.Core.run env n' u' s' = some (t', e') ∧ t.rip = x.getD g.nArg 0 ∧ t'.rip = t.rip ∧
    ∀ a, s.mem a = s'.mem a → ¬ Output p g β a → (∀ o < 8 * fieldAt, a ≠ addr β (p.data.length + 2) o) → t.mem a = t'.mem a

theorem unmarked {c f} (v : Isa.Valid env p c f fun _ => True) (o : g.opens (aapcs dit) p.data.length c) (r : g.returns (aapcs dit) p.data.length c) {k} (w : g.wipes (aapcs dit) p.data.length k c) :
    Unmarked env p g dit := fun β x x' s s' u u' b b' ex => by
  obtain ⟨T, v⟩ := v
  obtain ⟨n, t, e, P, -⟩ := v β x s u (b.of o).1 (b.of o).2 trivial
  obtain ⟨n', t', e', P', -⟩ := v β x' s' u' (b'.of o).1 (b'.of o).2 trivial
  have out : c.exit = .inp g.nArg := by simp only [Call.returns, Bool.and_eq_true, beq_iff_eq] at r; exact r.1.1.1.1.2
  have regions : c.regions = g.regions (aapcs dit) p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o; exact o.1.1.1.2
  have far : g.atControl + fieldAt < g.nArg := by simp only [Call.nArg, memoryWords, fieldAt]; omega
  have k := List.all_eq_true.1 (Bool.and_eq_true_iff.1 w).1
  have same {pl v w w'} (m : (pl, v) ∈ c.post) (no : pl ∉ g.outs (aapcs dit) p.data.length) (low : ∀ j < fieldAt, pl ≠ .cell (p.data.length + 2) j)
      (i : Val.Is env β x (f x) v w) (i' : Val.Is env β x' (f x') v w') : w = w' := by
    have z := k _ m
    cases v <;> simp only [Val.Is] at i i' <;> simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at z
    case out j => exact absurd (List.mem_of_getElem? (by simpa using z)) no
    case inp j =>
      refine i.trans ((ex j ?_).trans i'.symm)
      rcases z with (z | z) | z
      exacts [.inr (by omega), .inl z, .inr (by by_contra q; exact low _ (by omega) z.1.2)]
    case low j h => rw [i, i', ex j (.inl z)]
    all_goals exact i.trans i'.symm
  refine ⟨n, t, _, n', t', _, e, e', by simpa [out, Val.Is] using P.rip, ?_, fun a eq res low => ?_⟩
  · have a := P.rip; have a' := P'.rip
    simp only [out, Val.Is] at a a'
    rw [a, a', ex _ (.inr far)]
  · by_cases m : ∃ r ∈ c.regions, r.w = true ∧ ∃ o, r.Has r.base o ∧ a = addr β r.base o ∧ ∃ v, (Place.cell r.base (o / 8), v) ∈ c.post
    · obtain ⟨r, hr, -, o, has, rfl, v, m⟩ := m
      obtain ⟨w, i, j⟩ := P.places _ m
      obtain ⟨w', i', j'⟩ := P'.places _ m
      have q : 8 * (o / 8) + o % 8 = o := Nat.div_add_mod o 8
      have j := j r (List.mem_append_right _ hr) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
      have j' := j' r (List.mem_append_right _ hr) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
      rw [q] at j j'
      rw [j, j', same m (fun z => res ?_) (fun y hy z => ?_) i i']
      · simp only [Call.outs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, reduceCtorEq, false_or, Place.cell.injEq] at z
        rcases z with ⟨_, _, h, _⟩ | ⟨_, y, h, e⟩
        · refine .inl ⟨o, ?_, by rw [h]⟩
          have hr := (List.mem_filter.1 (regions ▸ hr)).1
          have hi := has.2.2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h hi <;> omega
        · exact .inr ⟨o, e ▸ y, by rw [h]⟩
      · injection z with z1 z2
        exact low o (by omega) (by rw [z1])
    · rw [(P.mem a).resolve_right m, (P'.mem a).resolve_right m, eq]

theorem Keeps.unmarked {spec} (h : Keeps env p dit g spec) (s : g.secret) : Unmarked env p g dit := by
  obtain ⟨c, f, v, o, r, -⟩ := h
  rw [ite_eq_left s] at v
  exact A64.unmarked (apart_valid v.1) o r v.2.1
theorem Wipes.unmarked {F D} (h : Wipes env p F dit D) : Unmarked env p (call p F (wipeRun D)) dit :=
  let ⟨_, v, o, r, _, w, _⟩ := h
  A64.unmarked v o r w

def AllUnmarked (env : Env) (F : Field) (E : Dump) (dit : W) : Prop :=
  (∀ i < 19, (E.run i).secret → Unmarked env machine (call machine F (E.run i)) dit) ∧ Unmarked env machine (call machine F (wipeRun E)) dit

/-- STATUS: on all fields and in all modes, a run on secrets, or END 1 alone, leaves nothing that depends on its inputs in memory outside its output and the words that it clears: not among the elements, and not in its frame (frame_kept). -/
theorem unmarked_machine (hl : Loaded env machine) : ∀ x ∈ five, ∀ m ∈ modes, ∀ cpu pace, AllUnmarked env x.1 (inMode x.2 m.1 cpu pace) m.2 := by
  simp only [five, List.forall_mem_cons]
  exact ⟨fun m h u v => ⟨fun i k s => (runs_neon384 hl m h u v i k).1.unmarked s, (wipes_neon384 hl m h u v).unmarked⟩,
    fun m h u v => ⟨fun i k s => (runs_neon521 hl m h u v i k).1.unmarked s, (wipes_neon521 hl m h u v).unmarked⟩,
    fun m h u v => ⟨fun i k s => (runs_words384 hl m h u v i k).1.unmarked s, (wipes_words384 hl m h u v).unmarked⟩,
    fun m h u v => ⟨fun i k s => (runs384s hl m h u v i k).1.unmarked s, (wipes384s hl m h u v).unmarked⟩,
    fun m h u v => ⟨fun i k s => (runs521s hl m h u v i k).1.unmarked s, (wipes521s hl m h u v).unmarked⟩, nofun⟩

theorem addr_ne {c β} (L : Layout env p c β) {r r' o o'} (m : r ∈ c.all p) (m' : r' ∈ c.all p) (w : r.w = true) (b : r.base ≠ r'.base) (h : r.Has r.base o) (h' : r'.Has r'.base o') :
    addr β r.base o ≠ addr β r'.base o' := fun e => by
  have a := L.nowrap r m; have a' := L.nowrap r' m'; have s := L.sep r m r' m' w b
  obtain ⟨-, h1, h2⟩ := h; obtain ⟨-, h3, h4⟩ := h'
  have e := congrArg BitVec.toNat e
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

/-- STATUS: witness: where a call that names no cell as a result begins, no byte of its stack, the frame included, is among the bytes that Unmarked excepts. -/
theorem frame_kept {β x s} (h : Begins env p g dit β x s) (none : g.memOut = []) : ∀ o < g.stack,
    ¬ Output p g β (addr β p.data.length o) ∧ ∀ k < 8 * fieldAt, addr β p.data.length o ≠ addr β (p.data.length + 2) k := fun o ho => by
  obtain ⟨c, op, L, -⟩ := h
  have regions : c.regions = g.regions (aapcs dit) p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at op; exact op.1.1.1.2
  have mem {r : Region} (h : r ∈ g.regions (aapcs dit) p.data.length) : r ∈ c.all p := List.mem_append_right _ (regions ▸ h)
  have st : (⟨p.data.length, 0, g.stack, true⟩ : Region) ∈ c.all p := mem (List.mem_filter.2 ⟨by simp, by simp; omega⟩)
  refine ⟨?_, fun k hk => addr_ne L st (r' := ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩) (mem (List.mem_filter.2 ⟨by simp, by simp [memoryWords]⟩)) rfl (by simp)
    ⟨rfl, Nat.zero_le _, ho⟩ ⟨rfl, Nat.zero_le _, hk.trans (show 8 * fieldAt < 8 * memoryWords by decide)⟩⟩
  rintro (⟨k, hk, e⟩ | ⟨k, hk, -⟩)
  · exact addr_ne L st (r' := ⟨p.data.length + 6, 0, g.out, true⟩) (mem (List.mem_filter.2 ⟨by simp, by simp; omega⟩)) rfl (by simp) ⟨rfl, Nat.zero_le _, ho⟩ ⟨rfl, Nat.zero_le _, hk⟩ e
  · simp [none] at hk

/-- The same for the elements -/
theorem elements_kept {β x s} (h : Begins env p g dit β x s) (none : g.memOut = []) : ∀ o < 8 * memoryWords, ¬ Output p g β (addr β (p.data.length + 2) o) := fun o ho => by
  obtain ⟨c, op, L, -⟩ := h
  have regions : c.regions = g.regions (aapcs dit) p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at op; exact op.1.1.1.2
  have mem {r : Region} (h : r ∈ g.regions (aapcs dit) p.data.length) : r ∈ c.all p := List.mem_append_right _ (regions ▸ h)
  rintro (⟨k, hk, e⟩ | ⟨k, hk, -⟩)
  · exact addr_ne L (r := ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩) (mem (List.mem_filter.2 ⟨by simp, by simp [memoryWords]⟩)) (r' := ⟨p.data.length + 6, 0, g.out, true⟩)
      (mem (List.mem_filter.2 ⟨by simp, by simp; omega⟩)) rfl (by simp) ⟨rfl, Nat.zero_le _, ho⟩ ⟨rfl, Nat.zero_le _, hk⟩ e
  · simp [none] at hk

end NistP.Small.A64
