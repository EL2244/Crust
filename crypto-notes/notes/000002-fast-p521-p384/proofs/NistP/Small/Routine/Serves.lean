import NistP.Small.Routine.Sound
import NistP.Small.Text.AnyJoin
import NistP.Small.Served.Wiping
import NistP.Small.Served.Chosen
/-! # All runs of a curve that has routines -/
namespace NistP.Small.X86.Routine
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {F : Field} {d w : Done} {D : Dump} {paces : ℕ → List ℕ} {one : List ℕ}

omit [Routines] in
theorem each_elim {l k i v} {q : List ℕ × ℕ → Bool} (h : (each one paces k l).all q) (hi : i ∈ l) (hv : v ∈ paces (k + i)) : ∃ vs, v ∈ vs ∧ q (vs, i) := by
  have g (vs) (m : vs ∈ groups (one.contains (k + i)) (paces (k + i))) : q (vs, i) := List.all_eq_true.1 h _ (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem m⟩)
  unfold groups at g; split at g
  · exact ⟨[v], .head _, g _ (List.mem_map_of_mem hv)⟩
  · have m : v ∈ (paces (k + i)).filter (fun u => u / 2 % 8 + u / 128 % 2 * 8 == v / 2 % 8 + v / 128 % 2 * 8) := by simp [hv]
    exact ⟨_, m, g _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨_, List.mem_range.2 (show v / 2 % 8 + v / 128 % 2 * 8 < 16 by omega), rfl⟩, by simpa using List.ne_nil_of_mem m⟩)⟩

omit [Routines] in
theorem each_all {l k} {q : List ℕ × ℕ → Bool} (h : ∀ i ∈ l, (each one paces k [i]).all q) : (each one paces k l).all q := List.all_eq_true.2 fun x hx =>
  let ⟨i, hi, b⟩ := List.mem_flatMap.1 hx
  List.all_eq_true.1 (h i hi) x (List.mem_flatMap.2 ⟨i, .head _, b⟩)

theorem below_ready (hl : Loaded env p) {R : C.S} {l : List (ℕ × Contract)} (h : l.all (belowOk p F)) : ∀ z ∈ l.map (askReady ·.2), z.Ok X (ideal C R) env p := List.forall_mem_map.2 fun x m =>
  ⟨fun _ => [], Inv.lined_sound hl (Bool.and_eq_true_iff.1 (List.all_eq_true.1 h x m)).1, fun _ _ => nofun⟩

variable {l : List ℕ}
theorem keeps_at (hl : Loaded env p) (P : Planned env p C R X F d) (ok : D.Ok C R) (a : (each one paces 0 l).all (caseOk p F X.le d D)) : ∀ i ∈ l, ∀ v ∈ paces i, Keeps env p C X F (D.paced v) i := fun i hi v hv =>
  let ⟨_, m, k⟩ := each_elim a hi (by rwa [Nat.zero_add])
  caseOk_sound hl P (ok_paced ok v) k m
theorem serves_at (hl : Loaded env p) (P : Planned env p C R X F d) (lt : ∀ i ∈ l, i < 100) (a : (each one paces 0 l).all (caseOk p F X.le d D)) : ∀ i ∈ l, ∀ v ∈ paces i, Serves env p sysV (call p F) C (D.paced v) R X i := fun i hi v hv =>
  let ⟨_, m, k⟩ := each_elim a hi (by rwa [Nat.zero_add])
  caseOk_serves hl P k m (lt i hi)
theorem leaves_at (hl : Loaded env p) (W : Planned env p C R X F w) (ok : D.Ok C R) (lt : ∀ i ∈ l, i < 100) (b : (each one paces 0 l).all (settledOk p F X.le w D)) : ∀ i ∈ l, ∀ v ∈ paces i, Leaves env p C R X F (D.paced v) i := fun i hi v hv =>
  let ⟨_, m, k⟩ := each_elim b hi (by rwa [Nat.zero_add])
  settledOk_sound hl W (ok_paced ok v) k m (lt i hi)

/-- The runs that no set changes, at the higher values of PACE -/
theorem higher_at (hl : Loaded env p) (P : Planned env p C R X F d) (b : ∀ i ∈ [3, 7, 8, 11], ∀ v ∈ higher i, Leaves env p C R X F (D.paced v) i)
    (c : (each [] higher 100 (List.range (D.form.size + 1))).all (digestOk p F X.le d D)) : ∀ i ∈ D.numbers, ∀ v ∈ higher i, Serves env p sysV (call p F) C (D.paced v) R X i := by
  intro i hi v hv
  rcases List.mem_append.1 hi with h | h
  · have lt := List.mem_range.1 h
    by_cases z : i ∈ [3, 7, 8, 11]
    · exact (b i z v hv).serves (by omega)
    · rw [higher, ite_eq_right (by omega), ite_eq_right (by simp at z ⊢; omega), ite_eq_right (by simp at z ⊢; omega)] at hv; cases hv
  · obtain ⟨n, hn, rfl⟩ := List.mem_range'.1 h
    obtain ⟨vs, m, k⟩ := each_elim c (List.mem_range.2 hn) (by rwa [Nat.one_mul] at hv)
    exact (Nat.one_mul n).symm ▸ digestOk_serves hl P k m

/-- With TIMES alone run 15 is idle, and may find RUNS. -/
def above (i : ℕ) : List ℕ := higher i ++ if i = 15 then List.range' 256 16 else []
theorem above_at {R : C.S} (a : ∀ i ∈ D.numbers, ∀ v ∈ higher i, Serves env p sysV (call p F) C (D.paced v) R X i) (b : ∀ v ∈ above 15, Serves env p sysV (call p F) C (D.paced v) R X 15) :
    ∀ i ∈ D.numbers, ∀ v ∈ above i, Serves env p sysV (call p F) C (D.paced v) R X i := fun i hi v hv => if e : i = 15 then e ▸ b v (e ▸ hv) else a i hi v (by simpa [above, e] using hv)

theorem lower {R : C.S} (a : ∀ v < 16, ∀ i ∈ D.numbers, Serves env p sysV (call p F) C (D.paced v) R X i) (b : ∀ v ∈ pacesOf 2, Serves env p sysV (call p F) C (D.paced v) R X 2)
    (c : ∀ v ∈ pacesOf 100, ∀ n ≤ D.form.size, Serves env p sysV (call p F) C (D.paced v) R X (100 + n)) : ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Serves env p sysV (call p F) C (D.paced v) R X i := fun i hi v hv => by
  rw [pacesOf] at hv
  split at hv <;> rename_i h; swap; · exact a v (List.mem_range.1 hv) i hi
  rcases List.mem_append.1 hi with k | k
  · have := List.mem_range.1 k
    obtain rfl : i = 2 := by omega
    exact b v hv
  · obtain ⟨n, hn, rfl⟩ := List.mem_range'.1 k
    exact (Nat.one_mul n).symm ▸ c v hv n (by omega)

omit [Routines] in
theorem call_chosen {r : Run} (h : routed r = false) (c) : call p F { r with consts := (D.chosen c).constants.zipIdx.map (·.swap) } = call p F { r with consts := D.constants.zipIdx.map (·.swap) } := by
  have (q : ℕ → Bool) (l : List ℕ) (k n a) : ((l.set k a).zipIdx n |>.map (·.swap)).filter (fun e => q e.1 && e.1 != n + k) = (l.zipIdx n |>.map (·.swap)).filter fun e => q e.1 && e.1 != n + k := by
    induction l generalizing k n with
    | nil => rfl
    | cons x l ih => cases k <;> simp [List.filter_cons, ← Nat.add_assoc, Nat.add_right_comm n _ 1, ih]
  have h' (x) : routed { r with consts := x } = false := h
  simp only [call, h', Dump.chosen, Bool.false_or]
  rw [this (fun i => i != 109 && i != 129 && (F.ifma || i != 119)) _ 169 0 c]; rfl
omit [Routines] in
theorem paced_chosen (c v) : (D.chosen c).paced v = (D.paced v).chosen c := by simp only [Dump.chosen, Dump.paced, List.set_comm _ _ (show 169 ≠ 119 by decide)]

/-- Without IFMA the calls do not ask for PACE. -/
theorem unpaced {R : C.S} {i} (h : F.ifma = false) (k : Serves env p sysV (call p F) C (D.paced 0) R X i) (v) : Serves env p sysV (call p F) C (D.paced v) R X i := by
  obtain ⟨w, m, e⟩ := Field.tried_elim (p := p) (F := F) (D := D) (vs := [v]) (.head _)
  obtain rfl : w = 0 := by simpa [Field.tried, h] using m
  obtain ⟨f, a, b⟩ := k
  exact ⟨f, by rw [run_paced] at a ⊢; exact (e _).symm ▸ a, fun x => computes_paced (v := 0) (by simpa only [Dump.paced, List.set_set] using b x)⟩

omit [Routines] in
theorem others {c} (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (k : D.numbers.all fun i => (D.chosen c).own.contains i || !routed (D.runOf i)) :
    ∀ i ∈ D.numbers, i ∉ (D.chosen c).own → ∀ u, call p F (((D.chosen c).paced u).runOf i) = call p F ((D.paced u).runOf i) := fun i hi o u => by
  have a : routed (D.runOf i) = false := by simpa [o] using List.all_eq_true.1 k i hi
  rw [paced_chosen, run_chosen (D := D.paced u) p0 o, run_paced]
  exact call_chosen (D := D.paced u) a c

/-- Under the word c: the set's own runs, and the others as without routines -/
theorem served {R : C.S} {c mask v wide} (p0 : D.has 2 = false ∧ D.has 3 = false ∧ D.has 6 = false) (low : ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Serves env p sysV (call p F) C (D.paced v) R X i)
    (high : ∀ i ∈ D.numbers, ∀ v ∈ above i, Serves env p sysV (call p F) C (D.paced v) R X i)
    (wipe : ∀ v, v ∈ pacesOf 99 ∨ D.divides ∧ v ∈ higher 99 → Cleans env p sysV (call p F (wipeRun (D.paced v))) wide)
    (own : ∀ i ∈ (D.chosen c).own, ∀ u ∈ pacesAt (D.chosen c) mask v i, Serves env p sysV (call p F) C ((D.chosen c).paced u) R X i)
    (k : (99 :: D.numbers).all fun i => (D.chosen c).own.contains i || !routed (D.runOf i) && (pacesAt (D.chosen c) mask v i).all fun u => (pacesOf i).contains u || (D.divides || i != 99) && (above i).contains u) :
    (∀ u ∈ pacesAt (D.chosen c) mask v 99, Cleans env p sysV (call p F (wipeRun ((D.chosen c).paced u))) wide) ∧
      ∀ i ∈ (D.chosen c).numbers, ∀ u ∈ pacesAt (D.chosen c) mask v i, Serves env p sysV (call p F) C ((D.chosen c).paced u) R X i := by
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at k
  refine ⟨fun u hu => ?_, fun i hi u hu => ?_⟩
  · have := wipe u (((k 99 (.head _)).resolve_left (by unfold Dump.own; split_ifs <;> decide)).2 u hu |>.imp_right (.imp_left (·.resolve_right (by decide))))
    rw [paced_chosen]
    exact (call_chosen (r := wipeRun D) (D := D.paced u) rfl c).symm ▸ this
  by_cases o : i ∈ (D.chosen c).own; · exact own i o u hu
  obtain ⟨a, b⟩ := (k i (.tail _ hi)).resolve_left o
  rw [paced_chosen]
  exact Serves.chosen p0 o (by rw [run_paced] ; exact call_chosen (D := D.paced u) a c) ((b u hu).elim (low i hi u) fun x => high i hi u x.2)

omit [Routines] in
theorem some_pace {mask v} (i) : pacesAt D mask v i ≠ [] := by unfold pacesAt; dsimp only; split; exacts [List.cons_ne_nil _ _, ‹_›]

theorem joined {R : C.S} {wide} (ne : ∀ i, paces i ≠ []) (h : (∀ u ∈ paces 99, Cleans env p sysV (call p F (wipeRun (D.paced u))) wide) ∧ ∀ i ∈ D.numbers, ∀ u ∈ paces i, Serves env p sysV (call p F) C (D.paced u) R X i)
    (f : Text.fit D) : Text.JoinedAt env p sysV (call p F) C D R X wide paces ∧ Text.JoinedAny env p sysV (call p F) C D D R X wide paces :=
  ⟨.of ne h.1 h.2 f fun _ => rfl, .of ⟨_, rfl, rfl⟩ ne h.1 h.2 f fun _ => rfl⟩

end NistP.Small.X86.Routine
