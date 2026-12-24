import NistP.Small.Init.Joins
import NistP.Small.Init.Behind
/-! # The joins, for every return address and all saved registers -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 NistP.Small.Prep
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
section
variable [Routines]
variable {C : Curve} {D : Dump} {X : Format C.p}

/-- As the last parts of Prep.Joined and Init.Joined, where call k on the words x finds the return address and the saved registers e k x. -/
def Prep.Saved (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D : Dump) (i : ℕ) (now : List ℕ) : Prop :=
  ∃ g : ℕ → List W → List W, (∀ v ∈ now, ∀ k (hk : k < (D.pieces i).length), let c := call (run (D.paced v) (D.pieces i)[k].1)
      c.nArg = st.length + 1 + memoryWords ∧ Performs env p A c 0 (g k)) ∧
    ∀ (J e : ℕ → List W → List W) control P, Prepares C X D P i →
      PreparesWith (Prep.outside (D.pieces i).length (fun k x => merged st (g k) (J k) (trailed (1 + memoryWords) (e k x) x)) control) C X D P i
def Init.Saved (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (X : Format C.p) (D : Dump) (now : List ℕ) : Prop :=
  ∃ g : ℕ → ℕ → List W → List W, (∀ i ∈ [0, 1], ∀ v ∈ now, ∀ k (hk : k < (D.pieces i).length), let c := call (run (D.paced v) (D.pieces i)[k].1)
      c.nArg = st.length + 1 + memoryWords ∧ Performs env p A c 0 (g i k)) ∧
    ∀ (J e : ℕ → List W → List W) control P head known, Init.Makes C X D P head known →
      Init.MakesWith (Prep.outside ((Init.both D).pieces 0).length (fun k x => merged st (if k < (D.pieces 0).length then g 0 k else g 1 (k - (D.pieces 0).length)) (J k) (trailed (1 + memoryWords) (e k x) x)) control) C X D P head known
/-- As the last part of Text.JoinedAt, where run i on the words x finds e i x. -/
def Text.Saved (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) : Prop :=
  ∃ g : ℕ → ℕ → List W → List W, (∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ (J e : ℕ → List W → List W) control, (∀ i x, (J i x).length = memoryWords) → ∀ P a n, Text.AnswersOver C D R X P a n →
      Text.AnswersWith (Small.outside D (fun i x => (List.range (D.runOf i).results).map ((g (Small.paceOf (pacesOf i) (D.runOf i) x) i (trailed (D.runOf i).all (e i x) x)).getD · 0)) J control) C D X P a n

variable {env : Isa.Core.Env} {p : Isa.Core.Program} {A : Abi} {call : Run → Call} {run : Dump → List ℕ → Run} {st all now : List ℕ} {wide : Bool}

/-- STATUS: every `Prep.Joined` holds for all return addresses and saved registers. -/
theorem Prep.Joined.saved {i} (j : Prep.Joined env p A call run st C X D i wide all now) : Prep.Saved env p A call run st C X D i now := by
  obtain ⟨-, g, a, b, -⟩ := j
  exact ⟨g, fun v hv k hk => ⟨congrArg (·.2.2.2) (a v hv k hk).1, (a v hv k hk).2⟩, fun J e control P h =>
    h _ _ control (Prep.outside_serves (Prep.named_all _) fun _ _ => by simp [merged, Nat.add_comm 1]) ((b J).behind e)⟩

/-- STATUS: and so do the two writers of init in a row. -/
theorem Init.saved (j : ∀ i ∈ [0, 1, 3], Prep.Joined env p A call run st C X D i wide all now) (pos : 0 < (D.pieces 0).length) : Init.Saved env p A call run st C X D now := by
  obtain ⟨-, g0, a0, b0, -⟩ := j 0 (by decide)
  obtain ⟨-, g1, a1, b1, -⟩ := j 1 (by decide)
  refine ⟨fun i => if i = 0 then g0 else g1, fun i hi v hv k hk => ?_, fun J e control P head known m =>
    m _ _ control (Prep.outside_serves (Prep.named_all _) fun _ _ => by simp [merged, Nat.add_comm 1]) (Init.Builds.congr ((b0 J).behind e) pos fun k hk => by simp only [hk, ite_true]) (by
      simp only [Nat.not_lt.2 (Nat.le_add_right ..), ite_false, Nat.add_sub_cancel_left, show ¬ (1 : ℕ) = 0 by decide]
      exact (b1 fun k => J ((D.pieces 0).length + k)).behind fun k => e ((D.pieces 0).length + k))⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by simpa using hi
  · exact ⟨congrArg (·.2.2.2) (a0 v hv k hk).1, (a0 v hv k hk).2⟩
  · exact ⟨congrArg (·.2.2.2) (a1 v hv k hk).1, (a1 v hv k hk).2⟩

/-- STATUS: where the assembly serves all runs (serves_F), the six functions answer for all return addresses and saved registers of the runs. -/
theorem Text.saved {R} (h : ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Serves env p A call C (D.paced v) R X i) (c : Text.fit D)
    (b : D.numbers.all fun i => (D.givenOf i).all (·.below (D.runOf i).all)) : Text.Saved env p A call C D R X := by
  choose! g hg using h
  refine ⟨fun v i => g i v, fun i hi v hv => (hg i hi v hv).1, fun J e control lj P a n k => ?_⟩
  obtain ⟨u, w⟩ := outside_yields (f := fun i x => (List.range (D.runOf i).results).map ((g i (Small.paceOf (pacesOf i) (D.runOf i) x) (trailed (D.runOf i).all (e i x) x)).getD · 0)) (control := control) (Small.named_all D) (fun _ _ _ => by simp) lj
  refine k _ _ J control (fun i hi => ⟨u i hi, fun x => ⟨Computes.within ((computes_paced ((hg i hi _ ?_).2 _)).behind (List.all_eq_true.1 b i hi)) (List.all_eq_true.1 c i hi), by simp⟩⟩) w
  unfold Small.paceOf; dsimp only; split
  · assumption
  · have := Text.pacesOf_ne i; cases e : pacesOf i <;> simp_all

def roomy (D : Dump) : Bool := 0 < (D.pieces 0).length && Text.fit D && D.numbers.all fun i => (D.givenOf i).all (·.below (D.runOf i).all)
theorem below_with {D : Dump} (h : roomy D) (l) : roomy { D with constants := l } := by
  simp only [roomy, Bool.and_eq_true] at h ⊢
  refine ⟨⟨h.1.1, Text.fit_with h.1.2 l⟩, ?_⟩
  have r := Text.run_with D l
  simpa only [Dump.numbers, Dump.givenOf, Dump.runOf, r, digestRun, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, apply_ite Run.out, apply_ite Run.memIn, apply_ite Run.tables, apply_ite Run.in0, apply_ite Run.in1] using h.2
open Dumps in
theorem all_below : ∀ D ∈ [ifma384, ifma521, ifma128384, ifma128521, mulx384, mulx521, avx2384, avx2521, Dumps.neon384, Dumps.neon521, Dumps.sve384, Dumps.sve521, Dumps.words384], roomy D := List.all_eq_true.1 (by kernel_decide)

/-- The three joins, for all return addresses and saved registers. -/
def Saved (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (run : Dump → List ℕ → Run) (st : List ℕ) (C : Curve) (R : C.S) (X : Format C.p) (D : Dump) (now : List ℕ) : Prop :=
  (∀ i ∈ [0, 3], Prep.Saved env p A call run st C X D i now) ∧ Init.Saved env p A call run st C X D now ∧ Text.Saved env p A call C D R X
theorem Saved.of {R : C.S} (j : ∀ i ∈ [0, 1, 3], Prep.Joined env p A call run st C X D i wide all now) (h : ∀ i ∈ D.numbers, ∀ v ∈ pacesOf i, Serves env p A call C (D.paced v) R X i) (b : roomy D) :
    Saved env p A call run st C R X D now := by
  simp only [roomy, Bool.and_eq_true, decide_eq_true_eq] at b
  exact ⟨fun i hi => (j i (by revert i; decide)).saved, Init.saved j b.1.1, Text.saved h b.1.2 b.2⟩
end

variable {env : Isa.Core.Env}

/-- STATUS: over ifma521. -/
theorem saved_ifma521 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "ifma521")) X86.writerRun (X86.state Dumps.ifma521) P521 (2 ^ (64 * 9) : ℕ) X86.formatIfma521 Dumps.ifma521 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_ifma521 hl cpu) (Text.paced_runs (X86.serves_ifma521 hl) (X86.signs_ifma521 hl) (X86.digested_ifma521 hl)) (all_below _ (by simp))
/-- STATUS: over ifma128521. -/
theorem saved_ifma128521 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "ifma128521")) X86.writerRun (X86.state Dumps.ifma128521) P521 (2 ^ (64 * 9) : ℕ) X86.formatIfma521 Dumps.ifma128521 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_ifma128521 hl cpu) (Text.paced_runs (X86.serves_ifma128521 hl) (X86.signs_ifma128521 hl) (X86.digested_ifma128521 hl)) (all_below _ (by simp))
/-- STATUS: over ifma384. -/
theorem saved_ifma384 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "ifma384")) X86.writerRun (X86.state Dumps.ifma384) P384 (2 ^ (64 * 6) : ℕ) X86.formatIfma384 Dumps.ifma384 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_ifma384 hl cpu) (Text.paced_runs (X86.serves_ifma384 hl) (X86.signs_ifma384 hl) (X86.digested_ifma384 hl)) (all_below _ (by simp))
/-- STATUS: over ifma128384. -/
theorem saved_ifma128384 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "ifma128384")) X86.writerRun (X86.state Dumps.ifma128384) P384 (2 ^ (64 * 6) : ℕ) X86.formatIfma384 Dumps.ifma128384 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_ifma128384 hl cpu) (Text.paced_runs (X86.serves_ifma128384 hl) (X86.signs_ifma128384 hl) (X86.digested_ifma128384 hl)) (all_below _ (by simp))
/-- STATUS: over avx2521. -/
theorem saved_avx2521 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "avx2521")) X86.writerRun (X86.state Dumps.avx2521) P521 (2 ^ (64 * 9) : ℕ) X86.formatAvx2521 Dumps.avx2521 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_avx2521 hl cpu) (Text.paced_runs (X86.serves_avx2521 hl) (X86.signs_avx2521 hl) (X86.digested_avx2521 hl)) (all_below _ (by simp))
/-- STATUS: over avx2384. -/
theorem saved_avx2384 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "avx2384")) X86.writerRun (X86.state Dumps.avx2384) P384 (2 ^ (64 * 6) : ℕ) Avx2.format384 Dumps.avx2384 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_avx2384 hl cpu) (Text.paced_runs (X86.serves_avx2384 hl) (X86.signs_avx2384 hl) (X86.digested_avx2384 hl)) (all_below _ (by simp))
/-- STATUS: over mulx521. -/
theorem saved_mulx521 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "mulx521")) X86.writerRun (X86.state Dumps.mulx521) P521 (2 ^ (64 * 9) : ℕ) X86.formatMulx521 Dumps.mulx521 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_mulx521 hl cpu) (Text.paced_runs (X86.serves_mulx521 hl) (X86.signs_mulx521 hl) (X86.digested_mulx521 hl)) (all_below _ (by simp))
/-- STATUS: over mulx384. -/
theorem saved_mulx384 (hl : Loaded env X86.machine) (cpu) : Saved env X86.machine sysV (X86.call X86.machine (X86.field "mulx384")) X86.writerRun (X86.state Dumps.mulx384) P384 (2 ^ (64 * 6) : ℕ) formatMulx384 Dumps.mulx384 [Prep.paceOf cpu, Prep.paceOf cpu + 4] :=
  .of (Prep.joined_mulx384 hl cpu) (Text.paced_runs (X86.serves_mulx384 hl) (X86.signs_mulx384 hl) (X86.digested_mulx384 hl)) (all_below _ (by simp))
/-- STATUS: over neon521. -/
theorem saved_neon521 (hl : Loaded env A64.machine) (cpu) : ∀ dit ∈ [0, 1], Saved env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field521) A64.writerRun A64.state P521 (2 ^ (64 * 9) : ℕ) neon521 (Text.Neon521.dump cpu) (List.range 16) := fun dit h =>
  .of (Prep.joined_neon521 hl cpu dit h) (fun i hi v _ => A64.serves_neon521 hl cpu h v i hi) (below_with (D := Dumps.neon521) (all_below _ (by simp)) _)
/-- STATUS: over neon384. -/
theorem saved_neon384 (hl : Loaded env A64.machine) (cpu) : ∀ dit ∈ [0, 1], Saved env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field384) A64.writerRun A64.state P384 (2 ^ (64 * 6) : ℕ) neon384 (Text.Neon384.dump cpu) (List.range 16) := fun dit h =>
  .of (Prep.joined_neon384 hl cpu dit h) (fun i hi v _ => A64.serves_neon384 hl cpu h v i hi) (below_with (D := Dumps.neon384) (all_below _ (by simp)) _)
/-- STATUS: over words384. -/
theorem saved_words384 (hl : Loaded env A64.machine) (cpu) : ∀ dit ∈ [0, 1], Saved env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field384w) A64.writerRun A64.state P384 (2 ^ (64 * 6) : ℕ) words384 (Text.Words384.dump cpu) (List.range 16) := fun dit h =>
  .of (Prep.joined_words384 hl cpu dit h) (fun i hi v _ => A64.serves_words384 hl cpu h v i hi) (below_with (D := Dumps.words384) (all_below _ (by simp)) _)
/-- STATUS: over sve521. -/
theorem saved_sve521 (hl : Loaded env A64.machine) (cpu) : ∀ dit ∈ [0, 1], Saved env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field521s) A64.writerRun A64.state P521 (2 ^ (64 * 9) : ℕ) sve521 (Text.Sve521.dump cpu) (List.range 16) := fun dit h =>
  .of (Prep.joined_sve521 hl cpu dit h) (fun i hi v _ => A64.serves_sve521 hl cpu h v i hi) (below_with (D := Dumps.sve521) (all_below _ (by simp)) _)
/-- STATUS: over sve384. -/
theorem saved_sve384 (hl : Loaded env A64.machine) (cpu) : ∀ dit ∈ [0, 1], Saved env A64.machine (A64.aapcs dit) (A64.call A64.machine A64.field384s) A64.writerRun A64.state P384 (2 ^ (64 * 6) : ℕ) sve384 (Text.Sve384.dump cpu) (List.range 16) := fun dit h =>
  .of (Prep.joined_sve384 hl cpu dit h) (fun i hi v _ => A64.serves_sve384 hl cpu h v i hi) (below_with (D := Dumps.sve384) (all_below _ (by simp)) _)

end NistP.Small
