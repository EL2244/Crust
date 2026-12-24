import NistP.Small.Aeneas.Join.Machines
import NistP.Small.Routine.Serves
/-! # From the theorems on a field of x86-64 to the contract, under any word CHOICE -/
namespace NistP.Small.Aeneas.Join
open fastp Isa Isa.Core Isa.X86 Prep Isa.Core X86
set_option maxRecDepth 100000
variable {env : Isa.Core.Env} {C : Curve} {R : ℕ} {X : Format C.p} {D : Dump} {f : String}

def entry86 (p : Isa.Core.Program) (f : String) : ℕ := (p.labels.lookup ("fastprun_" ++ f)).getD 0
/-- The deepest call: with routines (TUNED), twelve pages and 256 bytes below the frame -/
def stack86 (cpu : ℕ) : ℕ := (if cpu.testBit 16 then 12 * 4096 + 256 else margin) + 120
/-- The same under set s -/
def stackOf (s : ℕ) : ℕ := stack86 (if s = 0 then 0 else 65536)
theorem tuned {k cpu} (h : setOf k cpu ≠ 0) : cpu.testBit 16 := by by_contra n; simp [setOf, n] at h
theorem _root_.NistP.Small.Aeneas.Extern.ofSet {p As e cpu run} (k) (h : Extern env p As e (stack86 cpu) run) : Extern env p As e (stackOf (setOf k cpu)) run := by
  unfold stackOf; split
  · exact fun a b c d e f => (h a b c d e f).imp fun _ => And.imp_right fun x => x.less (by decide) (by unfold stack86; cases cpu.testBit 16 <;> decide) (by unfold stack86; cases cpu.testBit 16 <;> decide)
  · simpa only [stack86, tuned ‹_›, show Nat.testBit 65536 16 from rfl] using h
/-- The stack s has room for the runs under the word c. -/
def Room (c s : ℕ) : Prop := 16384 ≤ s ∧ 4096 * (c % 256) + 256 ≤ s ∧ 4096 * (c / 256 % 256) + 256 ≤ s ∧ s % 16 = 0
instance (c s) : Decidable (Room c s) := by unfold Room; infer_instance
theorem byte_le {c s l} (h : Room c s) (z : brief l) : 4096 * (c / 256 ^ ((decode (l.getLastD 0)).n - 2) % 256) + 256 ≤ s := by
  rcases (show (decode (l.getLastD 0)).n - 2 = 0 ∨ (decode (l.getLastD 0)).n - 2 = 1 by have := of_decide_eq_true z; omega) with e | e <;> rw [e]
  exacts [by simpa using h.2.1, by simpa using h.2.2.1]

theorem choice_word {k : List ℕ} {c} (h : ∀ x, k[169]? = some x → x = c) (q : ℕ × ℕ → Bool) :
    let w := (((k.zipIdx.map (·.swap)).filter q).lookup 169).getD 0; w = 0 ∨ w = c := by
  intro w
  cases e : ((k.zipIdx.map (·.swap)).filter q).lookup 169 with
  | none => exact .inl (by simp only [w, e]; rfl)
  | some x =>
    obtain ⟨a, b, e', -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨⟨y, i⟩, m, z⟩ := List.mem_map.1 (List.mem_filter.1 (e' ▸ List.mem_append_right a List.mem_cons_self)).1
    cases z
    exact .inr (by simp only [w, e]; exact h _ (List.mem_zipIdx_iff_getElem?.1 m))
theorem chosen_word {c v} (x) (h : (paced (D.chosen c) v).constants[169]? = some x) : x = c := by
  simp only [Dump.chosen, List.getElem?_set_ne (show 119 ≠ 169 by decide), List.getElem?_set, if_true] at h
  split at h <;> cases h; rfl

abbrev free86 (f : String) (r : Run) : List ℕ := [109, 129] ++ (if (field f).ifma then [] else [119]) ++ if routed r then [] else [169]
abbrev more86 (f : String) (r : Run) : List ℕ := (if (field f).ifma then [] else [119]) ++ if routed r then [] else [169]
/-- d bytes lie at the top of a stack of s. -/
def atop (s d : ℕ) : Bool := 0 < d && d ≤ s && (s - d) % 16 == 0 && d % 8 == 0
def deep86 (p : Isa.Core.Program) (f : String) (s : ℕ) (r : Run) : ℕ := let d := (call p (field f) r).stack; if atop s d then d else s
def base86 (p : Isa.Core.Program) (f e : String) (s : ℕ) : Call := { call p (field f) default with entry := entry86 p e, stack := s }
abbrev at86 (p : Isa.Core.Program) (f e : String) (s : ℕ) : Run → Call := callOf (base86 p f e s) (free86 f) (more86 f) (deep86 p f s)
theorem shaped86 {p : Isa.Core.Program} {e s} (hs : atop s s) (r : Run) : Shaped (base86 p f e s) (free86 f) (more86 f) (deep86 p f s) [109, 119, 129] r := by
  refine ⟨by simp, by unfold free86 more86; cases (field f).ifma <;> cases routed r <;> simp, ?_⟩
  simp only [deep86, base86]; split
  · rename_i h; simp only [atop, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact ⟨h.1.1.1, fun _ => ⟨h.1.1.2, h.1.2⟩, h.2⟩
  · simpa [atop] using hs

/-- The run starts at the entry e, and its stack fits, under the word c or none. -/
def sits (f e : String) (s c : ℕ) (r : Run) : Bool := (if !r.secret && r.opens then "open384" else (field f).name) == e && [0, c].all fun w => atop s (depth { r with consts := [(169, w)] } + 120)
theorem at86_eq {p : Isa.Core.Program} {e s c} {r : Run} (h : sits f e s c r) (v) : let r' := { r with consts := (paced (D.chosen c) v).constants.zipIdx.map (·.swap) }; at86 p f e s r' = call p (field f) r' := by
  intro r'
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain rfl := eq_of_beq h1
  have q : r'.consts.filter (fun e => e.1 != 109 && e.1 != 129 && ((field f).ifma || e.1 != 119) && (routed r' || e.1 != 169)) = r'.consts.filter (!(free86 f r').contains ·.1) :=
    List.filter_congr fun e _ => by unfold free86; cases (field f).ifma <;> cases routed r' <;> rw [Bool.eq_iff_iff] <;> simp <;> tauto
  have d : deep86 p f s r' = (call p (field f) r').stack := by
    have := choice_word (chosen_word (D := D) (c := c) (v := v)) fun e => e.1 != 109 && e.1 != 129 && ((field f).ifma || e.1 != 119) && (routed r' || e.1 != 169)
    have e (k w) (z : (k.lookup 169).getD 0 = w) : depth { r with consts := k } = depth { r with consts := [(169, w)] } := by subst z; rfl
    exact if_pos (this.elim (fun z => (congrArg (atop s <| · + 120) (e _ _ z)).trans (List.all_eq_true.1 h2 0 (by simp))) fun z => (congrArg (atop s <| · + 120) (e _ _ z)).trans (List.all_eq_true.1 h2 c (by simp)))
  rw [at86, callOf, d]
  simp only [call, base86, q, entry86]; rfl

/-- The runs that call a routine, and with TIMES run 15, which may be idle -/
abbrev owed (E : Dump) : List ℕ := E.own ++ if E.has 3 then [15] else []
/-- What a set of routines owes -/
def Own (env : Isa.Core.Env) (p : Isa.Core.Program) (f : String) (C : Curve) (E : Dump) (R : ℕ) (X : Format C.p) : Prop :=
  ∀ i ∈ owed E, ∀ v, v / 16 ∈ E.highs i → ∃ _ : Routines, Wholes C E.consts ∧ Serves env p sysV (call p (field f)) C (E.paced v) R X i

/-- The same, where the bits of PACE that the routines see are those of k -/
def OwnAt (env : Isa.Core.Env) (p : Isa.Core.Program) (f : String) (C : Curve) (E : Dump) (R : ℕ) (X : Format C.p) (mask k : ℕ) : Prop :=
  ∃ _ : Routines, Wholes C E.consts ∧ ∀ i ∈ owed E, ∀ v ∈ Routine.pacesAt E mask k i, Serves env p sysV (call p (field f)) C (E.paced v) R X i
theorem OwnAt.of {p E mask k} {P Q S : Routines → Prop} (h : ∃ T : Routines, E.Ok C R ∧ P T ∧ Q T ∧ S T ∧ ∀ i ∈ E.numbers, ∀ v ∈ Routine.pacesAt E mask k i, Serves env p sysV (call p (field f)) C (E.paced v) R X i) : OwnAt env p f C E R X mask k :=
  let ⟨T, ok, _, _, _, s⟩ := h
  ⟨T, ok.2, fun i hi => s i (List.mem_append_left _ (by unfold owed Dump.own at hi; split_ifs at hi <;> simp at hi ⊢ <;> omega))⟩
theorem Own.of {p E} (mask) (h : ∀ v, OwnAt env p f C E R X mask (v &&& mask)) : Own env p f C E R X ∧ ∃ _ : Routines, Wholes C E.consts := by
  refine ⟨fun i hi v hv => (h v).imp fun _ => And.imp_right fun s => s i hi v ?_, (h 0).imp fun _ => And.left⟩
  have m : v ∈ ((E.highs i).flatMap fun h => List.range' (16 * h) 16).filter fun u => !(i < 99 && routed (E.run i)) || u &&& mask == v &&& mask :=
    List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, hv, List.mem_range'_1.2 (by omega)⟩, by simp⟩
  simpa only [Routine.pacesAt, if_neg (List.ne_nil_of_mem m)] using m

/-- The other runs do not read CHOICE, and come with values of PACE that are covered without routines. -/
def apart (f : String) (s : ℕ) (D : Dump) (up : Bool) (c : ℕ) : Bool := (99 :: D.numbers).all (fun i => (owed (D.chosen c)).contains i || !routed (D.runOf i) && ((D.chosen c).highs i).all fun h => (List.range' (16 * h) 16).all fun u => (pacesOf i).contains u || up && (D.divides || i != 99) && (Routine.higher i).contains u) &&
  [0, 1, 3].all (fun i => (D.pieces i).all fun x => !routed (writerRun D x.1)) && atop s s && !D.has 2 && !D.has 3 && !D.has 6 &&
  (D.numbers.all fun i => sits f (if (D.chosen c).has 6 && i == 18 then "open384" else f) s c ((D.chosen c).runOf i)) && sits f f s c (wipeRun D) && [0, 1, 3].all fun i => (D.pieces i).all fun x => sits f f s c (writerRun D x.1)

theorem serves_at86 [Routines] {p e n c i v} {R : C.S} (h : sits f e n c ((D.chosen c).runOf i))
    (s : Serves env p sysV (call p (field f)) C ((D.chosen c).paced v) R X i) : Serves env p sysV (at86 p f e n) C ((D.chosen c).paced v) R X i := by
  have : at86 p f e n (((D.chosen c).paced v).runOf i) = call p (field f) (((D.chosen c).paced v).runOf i) := by rw [run_paced]; exact at86_eq h v
  exact s.imp fun _ => And.imp_left (this ▸ ·)

theorem served86 {p cpu run n c wide} (up : Bool) (k : apart f n D up c) (fit : fit C R (D.chosen c) ((D.chosen c).form.unit == 12)) (wh : ∃ _ : Routines, Wholes C (D.chosen c).consts)
    (low : ∀ [Routines], ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Serves env p sysV (call p (field f)) C (D.paced v) R X i)
    (high : ∀ [Routines], up → ∀ i ∈ D.numbers, ∀ v ∈ Routine.higher i, Serves env p sysV (call p (field f)) C (D.paced v) R X i)
    (wipe : ∀ v, v ∈ pacesOf 99 ∨ up ∧ D.divides ∧ v ∈ Routine.higher 99 → Cleans env p sysV (call p (field f) (wipeRun (D.paced v))) wide)
    (own : Own env p f C (D.chosen c) R X)
    (writes : ∀ x ∈ (field f).each [0, 1, 3], Stepped (fun l g => ∀ v ∈ x.1, Performs env p sysV (call p (field f) (writerRun (D.paced v) l)) 0 g) C R X D (X86.state D) (inState D) x.2)
    (ext : Extern env p [sysV] (entry86 p f) n run) : Obeys C (forCpu (D.chosen c) cpu) X run [109, 119, 129] := by
  simp only [apart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k, plain⟩, top⟩, p2⟩, p3⟩, p6⟩, s1⟩, s2⟩, s3⟩ := k
  have p0 := And.intro p2 (And.intro p3 p6)
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at k
  have mem (v) : v ∈ List.range' (16 * (v / 16)) 16 := List.mem_range'_1.2 (by omega)
  refine x86_obeys (g := base86 p f f n) (groups := (field f).paces) fit rfl (fun r _ => shaped86 top r) (fun v i hi lt hv => ?_) (fun v hv => ?_) (fun x hx lo => ?_) ?_ ext
  · have s := List.all_eq_true.1 s1 i hi
    rw [if_neg (by unfold Dump.count at lt; intro z; simp only [Bool.and_eq_true, beq_iff_eq] at z; simp [z.1, z.2] at lt)] at s
    refine Exists.imp (fun _ => And.imp_right (serves_at86 s)) ?_
    by_cases o : i ∈ owed (D.chosen c); · exact own i o v hv
    obtain ⟨a, b⟩ := (k i (.tail _ hi)).resolve_left o
    obtain ⟨rt, wh⟩ := wh
    refine ⟨rt, wh, ?_⟩
    show Serves _ _ _ _ _ ((D.chosen c).paced v) _ _ _
    rw [Routine.paced_chosen]
    exact Serves.chosen p0 (fun z => o (List.mem_append_left _ z)) (by rw [run_paced]; exact Routine.call_chosen (D := D.paced v) a c) ((b _ hv v (mem v)).elim (low i hi v) fun x => high x.1.1 i hi v x.2)
  · have := wipe v (((k 99 (.head _)).resolve_left (by unfold owed Dump.own; split_ifs <;> decide)).2 _ hv v (mem v) |>.imp_right fun x => ⟨x.1.1, x.1.2.resolve_right (by decide), x.2⟩)
    refine (congrArg (Ends env p sysV) (at86_eq (D := D) s2 v)).mpr (?_ : Ends _ _ _ (call _ _ (wipeRun ((D.chosen c).paced v))))
    rw [Routine.paced_chosen]
    obtain ⟨_, _, u, a, b, d, _⟩ := (Routine.call_chosen (r := wipeRun D) (D := D.paced v) rfl c).symm ▸ this
    exact ⟨u, _, a, b, d⟩
  · obtain ⟨g, hg, hj⟩ := List.mem_flatMap.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    obtain ⟨steps, a, b⟩ := writes (g, i) (List.mem_flatMap.2 ⟨g, hg, List.mem_map_of_mem (List.mem_filter.2 ⟨hi, by rw [decide_eq_true (show g.headD 0 < 16 from lo)]; rfl⟩)⟩)
    refine ⟨steps, (List.forall₂_and_left ..).2 ⟨fun _ h => h, a⟩ |>.imp fun x _ ⟨m, w, u, q, s⟩ => ⟨w, u, fun v hv => ?_, s⟩, b⟩
    refine (congrArg (Performs env p sysV · 0 u) (at86_eq (D := D) (List.all_eq_true.1 (List.all_eq_true.1 s3 i hi) x m) v)).mpr (?_ : Performs _ _ _ (call _ _ (writerRun ((D.chosen c).paced v) x.1)) _ _)
    rw [Routine.paced_chosen]
    exact (Routine.call_chosen (r := writerRun D x.1) (D := D.paced v) (by simpa using List.all_eq_true.1 (List.all_eq_true.1 plain i hi) x m) c).symm ▸ q v hv
  · unfold Field.paces; split_ifs <;> decide

/-- The run that multiplies public numbers, at its own entry -/
theorem opened86 {p cpu run n c up} (k : apart f n D up c) (fit : fit C R (D.chosen c) ((D.chosen c).form.unit == 12)) (own : Own env p f C (D.chosen c) R X) (h : (D.chosen c).has 6)
    (ext : Extern env p [sysV] (entry86 p "open384") n run) : Runs C (forCpu (D.chosen c) cpu) X run [109, 119, 129] 18 := by
  simp only [apart, Bool.and_eq_true] at k
  have s := List.all_eq_true.1 k.1.1.2 18 (List.mem_append_left _ (by decide))
  rw [if_pos (by simp [h])] at s
  refine x86_runs (g := base86 p f "open384" n) (by decide) fit (fun r _ => shaped86 k.1.1.1.1.1.1.2 r) (fun v hv => ?_) ext
  exact (own 18 (by simp [Dump.own, h]) v hv).imp fun _ => And.imp_right (serves_at86 s)

end NistP.Small.Aeneas.Join
