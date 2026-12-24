import NistP.Small.A64.Ends384
import NistP.Small.A64.Ends384s
import NistP.Small.A64.Ends384w
import NistP.Small.A64.Ends521
import NistP.Small.A64.Ends521s
import NistP.Small.A64.OnMachine
import NistP.Small.A64.Met
/-! # Clearing on the text as it is assembled, in terms of states -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86 Isa.A64
set_option maxRecDepth 100000
set_option Elab.async false
variable {env : Env} {p : Program} {g : Call} {dit : W}

theorem offered_base {m} (h : Offered (onlyEnv plain env) base g m) : Offered env machine g m := by
  unfold Offered at h ⊢
  rw [← base_eq, (only_comm (env := env) (p := machine)).1, (only_comm (env := env) (p := machine)).2] at h
  obtain ⟨c, f, v, r⟩ := h
  exact ⟨c, f, v.imp only_over only_valid, r⟩

def allOf (E : Dump) : List Run := (List.range 19).map E.run ++ ((List.range 4).flatMap E.pieces).map (writerRun E ·.1) ++ (List.range (E.form.size + 1)).map (digestRun E) ++ [wipeRun E]

/-- STATUS: `offeredN` for all fields, where the text lies in memory with its SVE instructions. -/
theorem offered_machine (hl : Loaded env machine) : ∀ x ∈ five, ∀ m ∈ modes, ∀ cpu pace, ∀ r ∈ allOf (inMode x.2 m.1 cpu pace), Offered env machine (call machine x.1 r) m := by
  simp only [five, List.forall_mem_cons]
  exact ⟨fun m h a b r k => base_call ▸ offered_base (offered384 (base_loaded hl) m h a b r k), fun m h a b r k => base_call ▸ offered_base (offered521 (base_loaded hl) m h a b r k),
    fun m h a b r k => base_call ▸ offered_base (offered384w (base_loaded hl) m h a b r k), offered384s hl, offered521s hl, nofun⟩

theorem cut_plain : only plain (cutAt machine) = cutAt base := by rw [machineC_eq, baseC_eq, baseC_plain]
theorem arrive_base {F E} (h : AllArrive (onlyEnv plain env) base F E dit) : AllArrive env machine F E dit := by
  have one {g o} (h : Arrives (onlyEnv plain env) (cutAt base) (authAt base) g dit o) : Arrives env (cutAt machine) (authAt machine) g dit o := by
    rw [auth_base, ← cut_plain] at h
    obtain ⟨c, f, v, r⟩ := h
    refine ⟨c, f, ?_, r⟩
    cases o
    exacts [only_valid v, only_over v]
  exact ⟨fun i hi => base_call ▸ one (h.1 i hi), fun r hr => base_call ▸ one (h.2 r hr)⟩

/-- STATUS: `arrivesN` for all fields, on the text with its SVE instructions. -/
theorem arrives_machine (hl : Loaded env (cutAt machine)) : ∀ x ∈ five, ∀ m ∈ modes, ∀ cpu pace, AllArrive env machine x.1 (inMode x.2 m.1 cpu pace) m.2 := by
  have b : Loaded (onlyEnv plain env) (cutAt base) := cut_plain ▸ only_loaded hl
  simp only [five, List.forall_mem_cons]
  exact ⟨fun m h a c => arrive_base (arrives384 b m h a c), fun m h a c => arrive_base (arrives521 b m h a c), fun m h a c => arrive_base (arrives384w b m h a c), arrives384s hl, arrives521s hl, nofun⟩

/-! ## The digest -/

/-- The state s begins the call, with these addresses and inputs. -/
def Begins (env : Env) (p : Program) (g : Call) (dit : W) (β : ℕ → W) (x : List W) (s : State) : Prop :=
  ∃ c, g.opens (aapcs dit) p.data.length c ∧ Layout env p c β ∧ c.Pre env p β x s

theorem Begins.of {β x s c} (h : Begins env p g dit β x s) (o : g.opens (aapcs dit) p.data.length c) : Layout env p c β ∧ c.Pre env p β x s := by
  obtain ⟨c', o', l, q⟩ := h
  simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o o'
  obtain ⟨⟨⟨⟨a, b⟩, d⟩, e⟩, -⟩ := o
  obtain ⟨⟨⟨⟨a', b'⟩, d'⟩, e'⟩, -⟩ := o'
  have all : c.all p = c'.all p := by rw [Contract.all, Contract.all, b, b']
  exact ⟨⟨l.1, all ▸ l.2, (d.trans d'.symm) ▸ l.3, all ▸ l.4⟩, (a.trans a'.symm) ▸ q.1, q.2, all ▸ (e.trans e'.symm) ▸ q.3⟩

/-- A byte of T2 -/
def InT2 (p : Program) (β : ℕ → W) (a : W) : Prop := ∃ o, 8 * slot 19 ≤ o ∧ o < 8 * (slot 19 + 9) ∧ a = addr β (p.data.length + 2) o

/-- Two calls at the same addresses, with the same registers and any inputs, return in states that differ only in the status, in the registers that calls on secrets clear, in T2, and where the memory differed before. -/
def Confines (env : Env) (p : Program) (g : Call) (dit : W) : Prop := ∀ β x x' s s' u u', Begins env p g dit β x s → Begins env p g dit β x' s' → s.reg = s'.reg → (∀ i, g.nArg ≤ i → x.getD i 0 = x'.getD i 0) →
  ∃ n t e n' t' e', Isa.Core.run env n u s = some (t, e) ∧ Isa.Core.run env n' u' s' = some (t', e') ∧ t.rip = x.getD g.nArg 0 ∧ t'.rip = t.rip ∧
    (∀ l, l ≠ xLoc 0 → l ∉ scratch (aapcs 0) false → t.reg l = t'.reg l) ∧ ∀ a, s.mem a = s'.mem a → ¬ InT2 p β a → t.mem a = t'.mem a

theorem tame_eq {β x x' y y' v w w'} (h : tame g v) (e : ∀ i, g.nArg ≤ i → x.getD i 0 = x'.getD i 0) (a : Val.Is env β x y v w) (b : Val.Is env β x' y' v w') : w = w' := by
  cases v <;> simp only [tame, Bool.false_eq_true, decide_eq_true_eq] at h <;> simp only [Val.Is] at a b
  exacts [a.trans b.symm, a.trans b.symm, a.trans b.symm, a.trans ((e _ h).trans b.symm)]

theorem Stacks.confines (h : Stacks env p g dit) : Confines env p g dit := fun β x x' s s' u u' b b' er ex => by
  obtain ⟨c, f, ⟨T, v⟩, o, r, -, k⟩ := h
  obtain ⟨n, t, e, P, -⟩ := v β x s u (b.of o).1 (b.of o).2 trivial
  obtain ⟨n', t', e', P', -⟩ := v β x' s' u' (b'.of o).1 (b'.of o).2 trivial
  have out : c.exit = .inp g.nArg := by simp only [Call.returns, Bool.and_eq_true, beq_iff_eq] at r; exact r.1.1.1.1.2
  have k := List.all_eq_true.1 k
  refine ⟨n, t, _, n', t', _, e, e', by simpa [out, Val.Is] using P.rip, ?_, fun l h0 hs => ?_, fun a same ht => ?_⟩
  · exact tame_eq (g := g) (by simp [out, tame]) (fun i h => (ex i h).symm) P'.rip P.rip
  · by_cases m : ∃ v, (Place.reg l, v) ∈ c.post
    · obtain ⟨v, m⟩ := m
      have z := k _ m
      simp only [Bool.or_eq_true, beq_iff_eq, h0, or_false, List.contains_iff_mem, hs] at z
      exact tame_eq z ex (P.places _ m) (P'.places _ m)
    · rw [P.regs l fun v z => m ⟨v, z⟩, P'.regs l fun v z => m ⟨v, z⟩, er]
  · by_cases m : ∃ r ∈ c.regions, r.w = true ∧ ∃ o, r.Has r.base o ∧ a = addr β r.base o ∧ ∃ v, (Place.cell r.base (o / 8), v) ∈ c.post
    · obtain ⟨r, hr, -, o, has, rfl, v, m⟩ := m
      have z := k _ m
      obtain ⟨w, i, j⟩ := P.places _ m
      obtain ⟨w', i', j'⟩ := P'.places _ m
      have q : 8 * (o / 8) + o % 8 = o := Nat.div_add_mod o 8
      have j := j r (List.mem_append_right _ hr) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
      have j' := j' r (List.mem_append_right _ hr) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
      rw [q] at j j'
      simp only at z
      split at z
      · rw [j, j', tame_eq z ex i i']
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at z
        exact absurd ⟨o, by omega, by omega, by rw [z.1.1]⟩ ht
    · rw [(P.mem a).resolve_right m, (P'.mem a).resolve_right m, same]

/-- From any state that begins it, with out apart from the inputs, the call returns with zeros in these registers, in the slots, digits and scratch of the memory, T2 among them, and in 16 KiB of the stack below its frame, or more behind a routine. -/
def Clears (env : Env) (p : Program) (g : Call) (dit : W) : Prop := ∀ β x s u, Begins env p g dit β x s →
  ∃ n t e, Isa.Core.run env n u s = some (t, e) ∧ t.rip = x.getD g.nArg 0 ∧ (∀ l ∈ scratch (aapcs 0) false, t.reg l = 0) ∧ t.reg (xLoc 18) = s.reg (xLoc 18) ∧
    (∀ o < 8 * fieldAt, t.mem (addr β (p.data.length + 2) o) = 0) ∧ (∀ a, InT2 p β a → t.mem a = 0) ∧ ∀ o < deep g.toRun, t.mem (addr β p.data.length o) = 0

theorem clears {c f} (v : Isa.Valid env p c f fun _ => True) (o : g.opens (aapcs dit) p.data.length c) (r : g.returns (aapcs dit) p.data.length c) (k : keeps dit c)
    (w : g.wipes (aapcs dit) p.data.length (deep g.toRun) c) (z : zeroed (scratch (aapcs dit) false) c) (room : deep g.toRun ≤ g.stack) : Clears env p g dit := fun β x s u b => by
  obtain ⟨T, v⟩ := v
  have eight : deep g.toRun % 8 = 0 ∧ 0 < deep g.toRun := by unfold deep; dsimp only; split_ifs <;> omega
  obtain ⟨n, t, e, P, -⟩ := v β x s u (b.of o).1 (b.of o).2 trivial
  have out : c.exit = .inp g.nArg := by simp only [Call.returns, Bool.and_eq_true, beq_iff_eq] at r; exact r.1.1.1.1.2
  simp only [Call.wipes, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at w
  have regions : c.regions = g.regions (aapcs dit) p.data.length := by simp only [Call.opens, Bool.and_eq_true, beq_iff_eq] at o; exact o.1.1.1.2
  have cell {b o} (R : Region) (hR : R ∈ g.regions (aapcs dit) p.data.length) (has : R.Has b o)
      (m : Place.cell b (o / 8) ∈ (List.range fieldAt ++ g.memIn).map (Place.cell (p.data.length + 2)) ++ (List.range (deep g.toRun / 8)).map (Place.cell p.data.length)) : t.mem (addr β b o) = 0 := by
    obtain ⟨y, hy, ey⟩ := List.mem_filterMap.1 (Sym.placeTrie_mem (w.2 _ m))
    obtain ⟨pl, val⟩ := y
    split at ey <;> cases ey
    rename_i c0
    cases (show val = .c 0 by simpa using c0)
    have q : 8 * (o / 8) + o % 8 = o := Nat.div_add_mod o 8
    obtain ⟨_, i, j⟩ := show Place.Is env β (c.all p) x (f x) t (.cell b (o / 8), .c 0) from P.places _ hy
    have j := j R (List.mem_append_right _ (regions ▸ hR)) (o % 8) (Nat.mod_lt _ (by decide)) (q.symm ▸ has)
    rw [q, show _ = (0 : W) from i] at j
    exact j.trans ((by decide : ∀ i < 8, byteOf [0] i = 0) _ (Nat.mod_lt _ (by decide)))
  have low (o) (h : o < 8 * fieldAt) := cell (b := p.data.length + 2) (o := o) ⟨p.data.length + 2, 0, 8 * memoryWords, true⟩ (List.mem_filter.2 ⟨by simp, by simp [memoryWords]⟩)
    ⟨rfl, Nat.zero_le _, h.trans (show 8 * fieldAt < 8 * memoryWords by decide)⟩ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ (List.mem_range.2 (by omega)))))
  refine ⟨n, t, _, e, by simpa [out, Val.Is] using P.rip, fun l hl => P.places _ (lookup_mem (eq_of_beq (List.all_eq_true.1 z l hl))), P.regs _ fun v m => ?_, low,
    fun a ⟨o, _, h, e⟩ => e ▸ low o (h.trans (by decide)), fun o h => cell ⟨p.data.length, 0, g.stack, true⟩ (List.mem_filter.2 ⟨by simp, by simp; omega⟩) ⟨rfl, Nat.zero_le _, by simp; omega⟩
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 (by omega))))⟩
  simp only [keeps, Bool.and_eq_true, Option.isNone_iff_eq_none, List.lookup_eq_none_iff] at k
  simpa using k.1.1 _ m

/-- Two calls at the same addresses, with the same registers of the caller and elements and otherwise any inputs, leave the same in all registers but the status x0, where they did not differ before. -/
def Blind (env : Env) (p : Program) (g : Call) (dit : W) : Prop := ∀ β x x' s s' u u', Begins env p g dit β x s → Begins env p g dit β x' s' →
  (∀ i, i = g.atControl ∨ g.atControl + fieldAt < i → x.getD i 0 = x'.getD i 0) → ∃ n t e n' t' e', Isa.Core.run env n u s = some (t, e) ∧ Isa.Core.run env n' u' s' = some (t', e') ∧ t.rip = x.getD g.nArg 0 ∧ t'.rip = t.rip ∧
    (∀ l, l ≠ xLoc 0 → s.reg l = s'.reg l → t.reg l = t'.reg l)

theorem blind {c f} (v : Isa.Valid env p c f fun _ => True) (o : g.opens (aapcs dit) p.data.length c) (r : g.returns (aapcs dit) p.data.length c) {k} (w : g.wipes (aapcs dit) p.data.length k c) :
    Blind env p g dit := fun β x x' s s' u u' b b' ex => by
  obtain ⟨T, v⟩ := v
  obtain ⟨n, t, e, P, -⟩ := v β x s u (b.of o).1 (b.of o).2 trivial
  obtain ⟨n', t', e', P', -⟩ := v β x' s' u' (b'.of o).1 (b'.of o).2 trivial
  have out : c.exit = .inp g.nArg := by simp only [Call.returns, Bool.and_eq_true, beq_iff_eq] at r; exact r.1.1.1.1.2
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
  refine ⟨n, t, _, n', t', _, e, e', by simpa [out, Val.Is] using P.rip, ?_, fun l h0 er => ?_⟩
  · have a := P.rip; have a' := P'.rip
    simp only [out, Val.Is] at a a'
    rw [a, a', ex _ (.inr far)]
  · by_cases m : ∃ v, (Place.reg l, v) ∈ c.post
    · exact let ⟨_, m⟩ := m; same m (by simpa [Call.outs, aapcs] using h0) (fun _ _ => nofun) (P.places _ m) (P'.places _ m)
    · rw [P.regs l fun v z => m ⟨v, z⟩, P'.regs l fun v z => m ⟨v, z⟩, er]

theorem apart_valid {c o i f} (h : ValidOver env p c o i f) : Isa.Valid env p c f fun _ => True :=
  let ⟨T, h⟩ := h
  ⟨T, fun β x s u L q _ =>
    have sub {l r} (m : r ∈ Contract.all { c with regions := apartFrom l c.regions } p) : r ∈ c.all p := List.mem_append.2 ((all_without.1 m).imp id (·.1))
    have lay (l) : Layout env p { c with regions := apartFrom l c.regions } β := ⟨L.1, fun r m => L.2 r (sub m), L.3, fun r m r' m' => L.4 r (sub m) r' (sub m')⟩
    h β x s u (lay _) (lay _) q⟩

theorem Keeps.clears {spec} (h : Keeps env p dit g spec) (s : g.secret) (room : deep g.toRun ≤ g.stack) : Clears env p g dit ∧ Blind env p g dit := by
  obtain ⟨c, f, v, o, r, k, -⟩ := h
  rw [if_pos s] at v
  exact ⟨A64.clears (apart_valid v.1) o r k v.2.1 v.2.2 room, blind (apart_valid v.1) o r v.2.1⟩
theorem Wipes.clears {F D} (h : Wipes env p F dit D) : Clears env p (call p F (wipeRun D)) dit ∧ Blind env p (call p F (wipeRun D)) dit :=
  let ⟨_, v, o, r, k, w, _, z⟩ := h
  ⟨A64.clears v o r k ((deep_wipe p F D).symm ▸ w) z (by rw [deep_wipe]; show _ ≤ deep (call p F (wipeRun D)).toRun + 16 + _; rw [deep_wipe]; omega), blind v o r w⟩

theorem stacks_base (h : Stacks (onlyEnv plain env) base g dit) : Stacks env machine g dit := by
  rw [← base_eq] at h
  obtain ⟨c, f, v, r⟩ := h
  exact ⟨c, f, only_valid v, r⟩

/-- What is proved of a field: the digest stays where the next run on secrets, or END 1 alone, writes zeros. -/
def Forgets (env : Env) (F : Field) (E : Dump) (dit : W) : Prop :=
  (∀ n ≤ E.form.size, Confines env machine (call machine F { digestRun E n with keeps := [] }) dit) ∧
    (∀ i < 19, (E.run i).secret → Clears env machine (call machine F (E.run i)) dit ∧ Blind env machine (call machine F (E.run i)) dit) ∧
    Clears env machine (call machine F (wipeRun E)) dit ∧ Blind env machine (call machine F (wipeRun E)) dit

theorem forgets {F E C X} (a : ∀ n ≤ E.form.size, Stacks env machine (call machine F { digestRun E n with keeps := [] }) dit)
    (b : ∀ i < 19, Keeps env machine dit (call machine F (E.run i)) (Promise C E X i)) (c : Wipes env machine F dit E) : Forgets env F E dit :=
  ⟨fun n h => (a n h).confines, fun i h s => (b i h).clears s ((Nat.le_add_right _ 16).trans (Nat.le_add_right _ (frame machine))), c.clears⟩

/-- STATUS: on all fields and in all modes, the run that reads the digest leaves it only in T2, x0 and the scratch registers (x5 and v31 among them).  Each run on secrets, and END 1 alone, leaves zeros in T2 and these registers,
in the slots, digits and scratch and in 16 KiB of the stack, and in other registers nothing that depends on its inputs but its status in x0 (for the memory see `unmarked_machine`).  What compiled code does between the runs, and verification, are not covered. -/
theorem digest_forgotten (hl : Loaded env machine) : ∀ x ∈ five, ∀ m ∈ modes, ∀ cpu pace, Forgets env x.1 (inMode x.2 m.1 cpu pace) m.2 := by
  have b := base_loaded hl
  simp only [five, List.forall_mem_cons]
  exact ⟨fun m h u v => forgets (fun n k => base_call ▸ stacks_base (stacks384 b m h u v n k)) (fun i k => (runs_neon384 hl m h u v i k).1) (wipes_neon384 hl m h u v),
    fun m h u v => forgets (fun n k => base_call ▸ stacks_base (stacks521 b m h u v n k)) (fun i k => (runs_neon521 hl m h u v i k).1) (wipes_neon521 hl m h u v),
    fun m h u v => forgets (fun n k => base_call ▸ stacks_base (stacks384w b m h u v n k)) (fun i k => (runs_words384 hl m h u v i k).1) (wipes_words384 hl m h u v),
    fun m h u v => forgets (stacks384s hl m h u v) (fun i k => (runs384s hl m h u v i k).1) (wipes384s hl m h u v),
    fun m h u v => forgets (stacks521s hl m h u v) (fun i k => (runs521s hl m h u v i k).1) (wipes521s hl m h u v), nofun⟩

/-- STATUS: witness: the premises hold together, for the runs that read digests and, with the trap in its place, for END 1 alone and for signing. -/
theorem begun : ∀ x ∈ five, ∀ m dit cpu pace, let E := inMode x.2 m cpu pace
    (∀ n ≤ x.2.form.size, ∃ env β y s, Loaded env machine ∧ Begins env machine (call machine x.1 { digestRun E n with keeps := [] }) dit β y s) ∧
      ∀ r ∈ [wipeRun E, E.run 2], Met (cutAt machine) dit (call machine x.1 r) := fun x hx m dit cpu pace => by
  have a : (loads machine && frame machine == 624) = true := by kernel_decide
  have b : five.all (fun x => sized { x.2.run 2 with entry := 0, stack := 0 } && x.2.form.size ≤ 66) = true := by kernel_decide
  have b := List.all_eq_true.1 b x hx
  simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, beq_iff_eq] at a b
  have n : loads (cutAt machine) := by simpa only [loads, cutAt, List.length_set] using a.1
  refine ⟨fun k hn => ?_, List.forall_mem_cons.2 ⟨met n (by simp [sized, call, a.2, wipeRun, deep_sized]) _, List.forall_mem_cons.2 ⟨met n ?_ _, nofun⟩⟩⟩
  · generalize e : call machine x.1 { digestRun (inMode x.2 m cpu pace) k with keeps := [] } = g
    have s : sized g := by subst e; simp [sized, call, a.2, digestRun, deep_sized]; omega
    let c : Contract := ⟨g.entry, g.regions (aapcs dit) machine.data.length, g.aligns (aapcs dit) machine.data.length, g.pre (aapcs dit) machine.data.length, [], .any, g.pubs⟩
    have o : g.opens (aapcs dit) machine.data.length c := by simp [Call.opens, c]
    obtain ⟨env, β, l, L, -, k⟩ := met a.1 s dit c o
    exact let ⟨t, k⟩ := k []; ⟨env, β, [], t, l, c, o, L, k⟩
  · rw [show (inMode x.2 m cpu pace).run 2 = _ from run_with x.2 _ 2]
    simpa [sized, call, a.2, deep_sized] using b.1

/-- STATUS: the runs on secrets name no cell of the memory as a result. -/
theorem secret_results : five.all (fun x => [0, 1, 2, 12].all fun i => (x.2.run i).memOut.isEmpty) = true := by kernel_decide

/-- STATUS: witness: x1 to x17 and both halves of v31 are among the registers that are cleared. -/
theorem scratch_has : ((List.range' 1 17).map xLoc ++ [Loc.v 31 0, Loc.v 31 1]).all (scratch (aapcs 0) false).contains = true := by decide +kernel

end NistP.Small.A64
