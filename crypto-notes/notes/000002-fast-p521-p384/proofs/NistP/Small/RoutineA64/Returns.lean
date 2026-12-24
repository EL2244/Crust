import NistP.Small.RoutineA64.Linked
import Isa.Sym.Extract
import Isa.RelocSound
/-! # The way through a routine: from its paciasp to its autiasp, and above sp -/
namespace NistP.Small.A64.Routed
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word Isa.Word Isa.A64

/-- As `quiet`, and sp is not written. -/
def level (i : Instr) : Bool := quiet i && (sem i).all fun μ => μ.sets.all (·.1 != spLoc) && !μ.undef.contains spLoc

/-- From the entry of c, under its premises, the run has only instructions with q and touches only the regions of c.  It arrives at instruction goal with sp so many bytes above the floor of the stack and with the registers of keep as they were. -/
def Goes (env : Env) (p : Program) (q : Instr → Bool) (c : Contract) (goal sp : ℕ) (keep : List Loc) : Prop :=
  ∀ β x s u, Layout env p c β → c.Pre env p β x s → ∃ n s' tr, Isa.Core.run env n u s = some (s', tr) ∧ (∀ i ∈ instrsOf env tr, q i) ∧ (∀ e ∈ tr, Event.Safe β (c.all p) e) ∧
    s'.rip = env.sym (.code goal) ∧ s'.reg spLoc = addr β p.data.length sp ∧ ∀ l ∈ keep, s'.reg l = s.reg l

/-- The place of the routine's autiasp: the next nop behind its entry -/
def authOf (p : Program) (g : Sig) : ℕ := g.entry + 1 + (p.code.drop (g.entry + 1)).findIdx (·.mn == .a .nop)
/-- The call of the routine, from the instruction behind paciasp; the lowest words of its stack, which hold any words, have names. -/
def signed (g : Sig) (nD : ℕ) : Contract :=
  let c := contract g nD false
  { c with entry := g.entry + 1, pre := c.pre ++ (List.range 20).map fun k => (.cell nD k, .inp (c.pre.length + k)) }
/-- A stretch from instruction i on, with sp at byte sp of the stack and, of the stack, the bytes from sp up to hi, which hold any words -/
def stretch (nD i sp hi : ℕ) : Contract := ⟨i, if sp < hi then [⟨nD, sp, hi, true⟩] else [], [(nD, 16, 0)], (.reg spLoc, .ptr nD (.ofNat 64 sp)) :: (if sp = 0 then [] else (List.range ((hi - sp) / 8)).map fun k => (.cell nD (sp / 8 + k), .inp k)), [], .any, []⟩
/-- The stretch between the frame's making and its end, which has the arguments and the buffers of the call -/
def inner (g : Sig) (nD : ℕ) : Contract :=
  let (c, d) := (signed g nD, stretch nD (g.entry + 14) 0 (g.stack - 160))
  { d with regions := d.regions ++ c.regions.filter (·.base != nD), pre := d.pre ++ c.pre.filter fun e => e.1 != .reg spLoc && e.1 != .reg link }

/-- The routine begins with paciasp, and goes to the autiasp before its return, past no other of the two, with x30 and sp as at the call. -/
def Returns (env : Env) (p : Program) (g : Sig) : Prop :=
  p.code[g.entry]?.map (·.mn) = some (.a .nop) ∧ p.code[authOf p g + 1]?.map (·.mn) = some (.a .ret) ∧ Goes env p quiet (signed g p.data.length) (authOf p g) g.stack [link]

/-- The way in seven stretches.  Those that write sp touch no memory, and the others nothing of the stack below sp. -/
def Above (env : Env) (p : Program) (g : Sig) : Prop :=
  let (nD, e, a, top, args) := (p.data.length, g.entry, authOf p g, g.stack - 160, [xLoc 0, xLoc 1, xLoc 2])
  Goes env p quiet (stretch nD (e + 1) g.stack 0) (e + 2) top args ∧ Goes env p level (stretch nD (e + 2) top g.stack) (e + 12) top args ∧ Goes env p quiet (stretch nD (e + 12) top 0) (e + 14) 0 args ∧
    Goes env p level (inner g nD) (a - 13) 0 [] ∧
    Goes env p quiet (stretch nD (a - 13) 0 0) (a - 11) top [] ∧ Goes env p level (stretch nD (a - 11) top g.stack) (a - 1) top [] ∧ Goes env p quiet (stretch nD (a - 1) top 0) a g.stack []

/-! ## Checks -/

def holds (c : Contract) (l : Loc) (v : Val) : Bool := c.post.contains (.reg l, v) || c.post.all (·.1 != .reg l) && c.pre.contains (.reg l, v)
def goesOk (nD : ℕ) (c want : Contract) (goal sp : ℕ) (keep : List Loc) : Bool :=
  c.entry == want.entry && c.regions == want.regions && c.aligns == want.aligns && c.pre == want.pre && c.exit == .code goal && holds c spLoc (.ptr nD (.ofNat 64 sp)) &&
    keep.all fun l => c.post.all (·.1 != .reg l) || (c.pre.lookup (.reg l)).any fun v => v.inp?.isSome && c.post.contains (.reg l, v)
/-- The job for the contract c, with the units and hints of j -/
def jobOf (c : Contract) (steps : ℕ) (j : Job := default) : Job := { j with entry := c.entry, regions := c.regions, aligns := c.aligns, pre := c.pre, pub := [], outs := [], steps }
/-- A stretch of n instructions -/
def short (P : Program) (c : Contract) (n goal sp : ℕ) (keep : List Loc) : Bool :=
  (check P (jobOf c n)).any fun r => noAssert r.2.body && callsBelow 0 r.2.body && goesOk P.data.length r.1 c goal sp keep
/-- A stretch of the routine's own program q, which lies in P -/
def long (q : Program) (at' : Reloc) (j : Job) (k nD : ℕ) (want : Contract) (goal sp : ℕ) (keep : List Loc) : Bool :=
  (check q j).any fun r => noAssert r.2.body && callsBelow k r.2.body && goesOk nD (at'.contract r.1) want goal sp keep

/-- Q and L are the text under `quiet` and `level`, q and l the routine's own, with the signature h and the job j for a whole call, which calls units below k. -/
def ways (Q L q l : Program) (at' : Reloc) (h : Sig) (j : Job) (k : ℕ) (g : Sig) (a : ℕ) : Bool :=
  let (nD, e, top, args) := (Q.data.length, g.entry, g.stack - 160, [xLoc 0, xLoc 1, xLoc 2])
  at'.ok q Q && at'.ok l L && long q at' (jobOf (signed h q.data.length) (j.steps - 3) j) k nD (signed g nD) a g.stack [link] && long l at' (jobOf (inner h q.data.length) (j.steps - 29) j) k nD (inner g nD) (a - 13) 0 [] &&
    short Q (stretch nD (e + 1) g.stack 0) 1 (e + 2) top args && short L (stretch nD (e + 2) top g.stack) 10 (e + 12) top args && short Q (stretch nD (e + 12) top 0) 2 (e + 14) 0 args &&
    short Q (stretch nD (a - 13) 0 0) 2 (a - 11) top [] && short L (stretch nD (a - 11) top g.stack) 10 (a - 1) top [] && short Q (stretch nD (a - 1) top 0) 1 a g.stack []

variable {env : Env} {p P : Program} {q : Instr → Bool} {c want : Contract} {goal sp : ℕ} {keep : List Loc}

theorem goes_of {f} (v : Isa.Valid (onlyEnv q env) (only q p) c f fun _ => True) (k : goesOk p.data.length c want goal sp keep) : Goes env p q want goal sp keep := by
  simp only [goesOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true (l := keep)] at k
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := k
  obtain ⟨T, v⟩ := v
  intro β x s u l pre
  have al : c.all (only q p) = want.all p := by simp only [Contract.all, a2]; rfl
  obtain ⟨n, s', r, post, safe⟩ := v β x s u ⟨l.1, al ▸ l.2, a3 ▸ l.3, al ▸ l.4⟩ ⟨a1 ▸ pre.1, pre.2, fun e he => by
    have := pre.3 e (a4 ▸ he); rw [al]; obtain ⟨_ | _, _⟩ := e <;> exact this⟩ trivial
  have same {l} (h : c.post.all (·.1 != .reg l)) : s'.reg l = s.reg l := post.regs l fun v m => by simpa using List.all_eq_true.1 h _ m
  refine ⟨n, s', _, (only_run r).1, (only_run r).2, al ▸ safe, by have := post.rip; rw [a5] at this; exact this, ?_, fun l hl => ?_⟩
  · simp only [holds, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at a6
    exact a6.elim (fun m => post.places _ m) fun m => (same m.1).trans (by exact pre.3 _ (a4 ▸ m.2))
  · rcases Bool.or_eq_true_iff.1 (a7 l hl) with h | h
    · exact same h
    · obtain ⟨v, e, h⟩ := Option.any_eq_true .. |>.1 h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      have b := pre.3 _ (a4 ▸ lookup_mem e)
      have d := post.places _ h.2
      cases v <;> simp [Val.inp?] at h
      exact Eq.trans d (Eq.symm b)

theorem short_goes {n} (hl : Loaded env p) (e : only q p = P) (h : short P c n goal sp keep) : Goes env p q c goal sp keep := by
  subst e
  obtain ⟨r, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true] at h
  exact goes_of ((check_sound (F := ⟨fun _ _ => [], fun _ _ => True⟩) (only_loaded hl) w nofun).mono (fun x _ => pre_of_noAssert h.1.1 h.1.2 nofun x) fun _ _ => rfl) h.2

/-- The units us of the routine's program o hold wherever it is loaded. -/
def Hold (o : Program) (us : List Sym.Use) : Prop := ∀ env, Loaded env o → ∃ F : Calls, (∀ i x, F.pre i x) ∧ ∀ u ∈ us, u.Valid env o F

theorem long_goes {o at' j k} (hl : Loaded env p) (e : only q p = P) (l : Reloc.ok at' o P) (U : Hold o j.uses) (h : long o at' j k p.data.length want goal sp keep) : Goes env p q want goal sp keep := by
  subst e
  obtain ⟨r, w, h⟩ := Option.any_eq_true .. |>.1 h
  simp only [Bool.and_eq_true] at h
  have m := Reloc.loaded (only_loaded hl) l
  obtain ⟨F, hp, hu⟩ := U _ m
  exact goes_of (Reloc.valid (only_loaded hl) l ((check_sound m w hu).mono (fun x _ => pre_of_noAssert h.1.1 h.1.2 (fun g _ => hp g) x) fun _ _ => rfl)) h.2

theorem Hold.less {o us} (h : Hold (only q o) us) : Hold o us := fun _ hl => let ⟨F, a, b⟩ := h _ (only_loaded hl); ⟨F, a, fun u m => only_valid (b u m)⟩

theorem ways_sound {Q L q l at' h j k g a} (hl : Loaded env p) (eQ : only quiet p = Q) (eL : only level p = L) (e : only level q = l) (U : Hold l j.uses) (ea : authOf p g = a) (w : ways Q L q l at' h j k g a) :
    Goes env p quiet (signed g p.data.length) (authOf p g) g.stack [link] ∧ Above env p g := by
  simp only [ways, Bool.and_eq_true, and_assoc, ← show p.data.length = Q.data.length from eQ ▸ rfl, ← ea] at w
  obtain ⟨x, y, a, b, c, d, e', f, g, h⟩ := w
  exact ⟨long_goes hl eQ x (by exact Hold.less (e ▸ U)) a, short_goes hl eQ c, short_goes hl eL d, short_goes hl eQ e', long_goes hl eL y (by exact U) b, short_goes hl eQ f, short_goes hl eL g, short_goes hl eQ h⟩

/-- The meaning of the units -/
def calls (t : Table) : Calls := close ⟨fun _ _ => [], fun _ _ => True⟩ 0 t
theorem calls_pre {t : Table} (w : wfTable 0 t) (n : t.noAssert) : ∀ i x, (calls t).pre i x :=
  (close_implements _ t w).pre_all w n fun i h x => by rw [(close_open _ t i h).2]; trivial
theorem calls_impl {t : Table} (w : wfTable 0 t) {i f} (e : t[i]? = some (some f)) : Impl (calls t) i f :=
  ⟨fun x => (close_implements _ t w i f e x).1, fun x => (close_implements _ t w i f e x).2.1⟩

end NistP.Small.A64.Routed
