import NistP.Small.Across.Further
import NistP.Small.Text.AnyJoin
import NistP.Small.Extra.Text
import NistP.Small.Extra.Unchosen
import NistP.Small.Extra.Counts
import NistP.Small.Check.ExtraClaims
import NistP.Small.Check.ExtraMultiples
import NistP.Small.Check.ExtraGroup
/-! # The further calls joined to the assembly, for all values of cpu -/
namespace NistP.Small.Extra
variable [Routines]
open Isa Isa.Core Isa.X86 Across Text
set_option maxRecDepth 8000

/-- As `JoinedAny`, for the runs l of fastp_extend beside the others: functions outside the text that yield what the calls of the assembly perform are `Obeying`, for any list of these runs.
Run 98 reads digests, and leaves the memory as the runs from 100 on do. -/
def JoinedFor (env : Env) (p : Program) (A : Abi) (call : Run → Call) (C : Curve) (D D₀ : Dump) (R : C.S) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) [Paces] : Prop :=
  (∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ reach D, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) (if i = 98 then 100 else i) (g v i)) ∧
    ∀ J control, (∀ i x, (J i x).length = memoryWords) → let f i x := (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)
      ∀ runs, (∀ i ∈ runs, i ∈ reach D) → Obeying runs (outsideOf D f J control) C D₀ R X f J control

variable {env : Env} {p : Program} {A : Abi} {call : Run → Call} {C : Curve} {D D₀ : Dump} {R : C.S} {X : Format C.p} {wide : Bool} {paces : ℕ → List ℕ} {l : List ℕ}

/-- The results of the runs l are among the words that they give. -/
def within (l : List ℕ) (D : Dump) : Bool := l.all fun i => (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)

/-- The runs that the theorems on the text name, but for those of sign8 -/
def used (D : Dump) : List ℕ := [2, 3, 6].flatMap (fun c => [6, 7, 8, 10].flatMap fun a => (form D a c).runs) ++ liftRuns ++ (group D default).runs ++
  (List.range (D.form.size + 1)).flatMap fun n => [2, 3, 6].flatMap (fun c => (multiplesForm D c n).runs) ++ (claimForm D 12 n).runs ++ (claimForm D 13 n).runs

omit [Routines] in
theorem runOf_with (D : Dump) (k i) : Dump.runOf { D with constants := k } i = { D.runOf i with consts := k.zipIdx.map (·.swap) } := by
  unfold Dump.runOf; split
  exacts [run_with D k i, rfl]

theorem computes_with {k i x y} (e : Dump.key { D with constants := k } = D.key) (h : Computes C { D with constants := k } R X i x y) : Computes C D R X i x y := by
  have c : Dump.consts { D with constants := k } = D.consts := by rw [Dump.consts_key, e, ← Dump.consts_key]
  have n : Dump.constant { D with constants := k } 4 = D.constant 4 := congrArg (·.n) c
  simpa only [Computes, Dump.givenOf, Dump.wantOf, Dump.refusing, run_with, c, Spoilt, Bad, Bad8, n] using h

omit [Routines] in
theorem within_with (h : within l D) (k) : within l { D with constants := k } := by
  simpa only [within, Dump.wantOf, Dump.refusing, Dump.runOf, run_with D k, digestRun, Run.results, apply_ite Run.out, apply_ite Run.memOut] using h

theorem joined {h D₁} (j : JoinedAny env p A call C D D₁ R X wide paces) (n : ℕ) (d : ∃ k, D = { D₀ with constants := k } ∧ (D.strided n).key = (D₀.strided n).key) (d₁ : ∃ k, D₁ = { D₀ with constants := k } ∧ D₁.key = D₀.key) (ne : ∀ i, paces i ≠ [])
    (s : ∀ i ∈ l, ∀ v ∈ paces i, if i = 98 then Serves8 env p A call C ((D.strided n).paced v) R X else Serves env p A call C (D.paced v) R X i) (c : within l (D₀.strided n)) (e : ∀ r, (call r).nArg = r.all) :
    @JoinedFor _ env p A call C (D.strided n) (D₀.strided n) R X wide paces (.beside l h) := by
  obtain ⟨w, g, a, b⟩ := j
  obtain ⟨k, hk, key⟩ := d
  obtain ⟨k₁, rfl, key₁⟩ := d₁
  have q (v) {i} (ne : i ≠ 98) : ((D.strided n).paced v).runOf i = (D.paced v).runOf i := (run_strided (D.paced v) n ne).1
  have s (i) (hi : i ∈ l) (v) (hv : v ∈ paces i) :
      ∃ f, Performs env p A (call (((D.strided n).paced v).runOf i)) (if i = 98 then 100 else i) f ∧ ∀ x, Computes C ((D.strided n).paced v) R X i x (f x) := by
    have := s i hi v hv
    split at this
    · subst i; rw [if_pos rfl, Dump.runOf, if_pos (by decide)]; exact this
    · obtain ⟨f, y, z⟩ := this
      exact ⟨f, by rw [if_neg ‹_›, q v ‹_›]; exact y, fun x => computes_strided (D := D.paced v) ‹_› (z x)⟩
  choose! g' hg using s
  have ne' {i} (hi : i ∈ D.numbers) : i ≠ 98 := by
    simp only [Dump.numbers, List.mem_append, List.mem_range, List.mem_range'_1] at hi; omega
  have cases {i} (hi : i ∈ l ++ D.numbers) : i ∈ l ∨ i ∉ l ∧ i ∈ D.numbers := (em _).imp_right fun m => ⟨m, (List.mem_append.1 hi).resolve_left m⟩
  have hs : D.strided n = { D₀.strided n with constants := k } := by rw [hk]; rfl
  have r (i) : (D.strided n).runOf i = _ := hs ▸ runOf_with (D₀.strided n) k i
  letI := Paces.beside l h
  refine ⟨w, fun v i => if i ∈ l then g' i v else g v i, fun i hi v hv => ⟨by rw [e, run_paced]; rfl, ?_⟩, fun J control lj => ?_⟩
  · rcases cases hi with m | ⟨m, hi⟩
    · simp only [if_pos m]; exact (hg i m v hv).1
    · simp only [if_neg m, if_neg (ne' hi), q v (ne' hi)]; exact (a i hi v hv).2
  intro f runs hr
  obtain ⟨y, z, t⟩ := outsideOf_yields (D := D.strided n) (f := f) (control := control) (namedOf_all _) (fun _ _ _ => by simp [f]) lj
  refine ⟨fun i hi => ⟨⟨?_, fun x => ⟨?_, by simp [f, r, Run.results]⟩⟩, ?_⟩, t⟩
  · simpa only [machineSum, r, Run.all, Run.results, Run.nArg, Run.in1At, Run.in0At, Run.tableAt] using y i (hr i hi)
  · rcases cases (hr i hi) with m | ⟨m, hi⟩
    · simp only [f, if_pos m]
      rw [show ((D.strided n).runOf i).results = ((D₀.strided n).runOf i).results by rw [r]; rfl]
      refine Computes.within (computes_with (hs ▸ key) (hs ▸ computes_paced ((hg i m _ ?_).2 x))) (List.all_eq_true.1 c i m)
      unfold paceOf; dsimp only; split
      · assumption
      · have := ne i; cases e : paces i <;> simp_all
    · simp only [f, if_neg m, (run_strided D n (ne' hi)).1]
      exact computes_strided (ne' hi) (computes_with key₁ (((b J control lj).1 i (by rw [hk] at hi; exact hi)).2 x).1)
  · simpa only [leftSum, r, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt] using z i (hr i hi)

theorem joined' {h D₁} (j : JoinedAny env p A call C D D₁ R X wide paces) (d : ∃ k, D = { D₀ with constants := k } ∧ D.key = D₀.key) (d₁ : ∃ k, D₁ = { D₀ with constants := k } ∧ D₁.key = D₀.key) (ne : ∀ i, paces i ≠ [])
    (no : 98 ∉ l) (s : ∀ i ∈ l, ∀ v ∈ paces i, Serves env p A call C (D.paced v) R X i) (c : within l D₀) (e : ∀ r, (call r).nArg = r.all) : @JoinedFor _ env p A call C D D₀ R X wide paces (.beside l h) := by
  obtain ⟨k, rfl, key⟩ := d
  exact joined (D₀ := D₀) j D₀.stride ⟨k, rfl, key⟩ d₁ ne (fun i hi v hv => by rw [if_neg fun e : i = 98 => no (e ▸ hi)]; exact s i hi v hv) c e

/-- The runs of fastp_extend but that for digests -/
def rest (long : Bool) : List ℕ := extraSecrets ++ Across.inner long ++ extraOutputs
omit [Routines] in
theorem low_of {long i v} (hi : i ∈ rest long ++ []) (hv : v ∈ pacesOf i) : i ∈ rest long ∧ v < 16 := by
  rw [List.append_nil] at hi
  have : ¬ (i = 2 ∨ 99 ≤ i) := by clear hv; revert i; cases long <;> decide
  exact ⟨hi, by simpa only [pacesOf, if_neg this, List.mem_range] using hv⟩
omit [Routines] in
theorem eighth {long} {q : ℕ → ℕ → Prop} {r : ℕ → Prop} (a : ∀ v < 16, r v) (b : ∀ v < 16, ∀ i ∈ rest long, q v i) : ∀ i ∈ [98] ++ (rest long ++ []), ∀ v ∈ pacesOf i, if i = 98 then r v else q v i := fun i hi v hv => by
  split
  · subst i; exact a v (List.mem_range.1 hv)
  · have := low_of ((List.mem_append.1 hi).resolve_left (by simpa)) hv
    exact b v this.2 i this.1

section
variable (hD : D ∈ dumps) {i long} (hi : i ∈ rest long) (c : ℕ)
include hD hi

omit [Routines] in
theorem unrouted_run : i ∉ (D.chosen c).own ∧ i < 100 ∧ X86.routed (D.run i) = false ∧ (D.run i).asksChoice = false := by
  have b : 20 ≤ i ∧ i < 100 ∧ i ∈ [9, 10, 38, 39, 44, 45, 61] ++ extraSecrets ++ extraLong := by revert i; cases long <;> decide
  refine ⟨fun h => ?_, b.2.1, unrouted_elim hD (List.mem_append_left _ (List.mem_map_of_mem b.2.2))⟩
  unfold Dump.own at h; split_ifs at h <;> simp at h <;> omega

theorem routed_x86 {F v} (h : Serves env p A (X86.call p F) C (D.paced v) R X i) : Serves env p A (X86.call p F) C ((D.chosen c).paced v) R X i := by
  obtain ⟨o, lt, a, -⟩ := unrouted_run hD hi c
  rw [X86.Routine.paced_chosen]
  exact Serves.chosen (plain D hD) o (by rw [run_paced]; exact X86.Routine.call_chosen (D := D.paced v) (by rw [Dump.runOf, if_pos lt]; exact a) c) h

theorem routed_a64 {F cpu pace} (h : Serves env p A (A64.call p F) C (A64.forCpu D cpu pace) R X i) :
    Serves env p A (A64.call p F) C ((Dump.chosen { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } c).paced pace) R X i := by
  obtain ⟨o, lt, -, a⟩ := unrouted_run hD hi c
  have r : (A64.forCpu D cpu pace).runOf i = { D.run i with consts := (A64.forCpu D cpu pace).constants.zipIdx.map (·.swap) } := by rw [Dump.runOf, if_pos lt]; exact A64.run_with ..
  rw [X86.Routine.paced_chosen]
  exact h.chosen (plain D hD) o (A64.Routed.call_chosen (D := A64.forCpu D cpu pace) (r := (A64.forCpu D cpu pace).runOf i) (by rw [r]; exact a) (by rw [r]))
end

end NistP.Small.Extra
