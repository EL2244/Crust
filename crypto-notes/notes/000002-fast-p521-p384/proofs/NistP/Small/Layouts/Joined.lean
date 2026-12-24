import NistP.Small.Served.Paced
/-! # The assembly under the C text, for the runs that some calls make -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 NistP.Edge NistP.Edge.Sym NistP.SmallBase NistP.SmallBase.Trace Expect

def Consts.over (K L : Consts) : Consts :=
  { K with shape := fun j => if j = 1 ∨ j = 3 then L.shape j else K.shape j, offset := fun j => if j = 1 ∨ j = 3 then L.offset j else K.offset j, top := L.top }

theorem program_over {α δ} (S : Sig α δ) {K L : Consts} (m : K.method = 0) (t : K.times = false) (o : K.opens = false) {i : ℕ} (hi : i < 19) (a : i ∉ [0, 2, 12]) (b : i ∈ [4, 5] → L.top = K.top) :
    program S (K.over L) i = program S K i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, top, _, _, _, _, _, _, _, _⟩ := K
  cases m; cases t; cases o
  interval_cases i <;> first | (exfalso; revert a; decide) | rfl | (unfold Consts.over; rw [b (by decide)]; rfl)

/-- The two dumps differ at most in combs 1 and 3 and in where a sum begins, and run i is given and gives the same. -/
def Dump.beside (D E : Dump) (i : ℕ) : Bool :=
  [0, 4, 8, 9, 12, 16].all (fun j => E.constant j = D.constant j) && E.form.size = D.form.size && E.form.bits = D.form.bits && E.b = D.b && E.windows = D.windows && E.has 2 = D.has 2 && E.divides = D.divides &&
  E.stride = D.stride && E.extra = D.extra && [D, E].all (fun x => x.method = 0 && !x.has 3 && !x.has 6 && x.combs.length = 4) &&
  [0, 2].all (fun j => (E.comb j).shape = (D.comb j).shape && E.constant (E.comb j).offset = D.constant (D.comb j).offset) &&
  E.givenOf i = D.givenOf i && E.wantOf i = D.wantOf i && E.refusing i = D.refusing i && i ∉ [0, 2, 12] && (i ∉ [4, 5] || E.top = D.top) && (i < 19 || 100 ≤ i)

theorem computes_beside [Routines] {C D E R X i x y} (h : D.beside E i) (c : Computes C D R X i x y) : Computes C E R X i x y := by
  simp only [Dump.beside, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, c4, c8, c9, c12, c16⟩, s⟩, bits⟩, b⟩, w⟩, h2⟩, dv⟩, st⟩, ex⟩, ⟨⟨⟨m, h3⟩, h6⟩, l⟩, ⟨⟨m', h3'⟩, h6'⟩, l'⟩, ⟨s0, o0⟩, s2, o2⟩, g⟩, wa⟩, re⟩, a⟩, top⟩, lt⟩ := h
  have far (j) (hj : 4 ≤ j) : E.comb j = default ∧ D.comb j = default := by simp only [Dump.comb, List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]; exact ⟨rfl, rfl⟩
  have e : E.consts = D.consts.over E.consts := by
    simp only [Dump.consts, Consts.over, c0, c4, c8, c9, c12, c16, s, bits, b, w, h2, dv, st, ex, m, m', h3, h3', h6, h6']
    have near (j) (a : ¬ (j = 1 ∨ j = 3)) : (E.comb j).shape = (D.comb j).shape ∧ E.constant (E.comb j).offset = D.constant (D.comb j).offset := by
      by_cases k : 4 ≤ j
      · rw [(far j k).1, (far j k).2]; exact ⟨rfl, c0⟩
      · obtain rfl | rfl : j = 0 ∨ j = 2 := by omega
        exacts [⟨s0, o0⟩, ⟨s2, o2⟩]
    congr 1 <;> funext j <;> split <;> first | rfl | exact (near j ‹_›).1 | exact (near j ‹_›).2
  have t {α δ : Type} (S : Sig α δ) : treeOf E.consts i S = treeOf D.consts i S := by
    unfold treeOf; split
    · rw [e]; exact program_over S m h3 h6 (by omega) a fun k => top.resolve_left (not_not.2 k)
    · rfl
  have sp : Spoilt E i = Spoilt D i := by funext z; simp only [Spoilt, show ¬ (i = 21 ∨ i = 22) by omega, if_false, Bad, s, c4]
  simpa only [Computes, g, wa, re, t, sp] using c

namespace Text
variable [Routines]
/-- `JoinedAt` for the runs of l alone: what is shown over functions that obey holds over functions that are those of the assembly in these runs. -/
def JoinedOn (l : List ℕ) (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) : Prop :=
  (∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ l, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ J control, (∀ i x, (J i x).length = memoryWords) → ∀ P a n, AnswersOver C D R X P a n →
      AnswersWith (outside D (fun i x => (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)) J control) C D X P a n

/-- STATUS: key generation, signing on a digest of n bytes and ECDH with a prepared peer have stand-ins for these runs only. -/
theorem runs_made (D : Dump) (n : ℕ) : (runsFor D 0 n).map (·.1) = [0] ∧ (runsFor D 2 n).map (·.1) = [2, 100 + n] ∧ (runsFor D 5 n).map (·.1) = [12] := by
  simp [runsFor, runsOf, used, allowed, List.range_succ, List.filter_cons]; omega

theorem JoinedOn.of {l env p A call C D R X wide} {paces : ℕ → List ℕ} (ne : ∀ i, paces i ≠ []) (w : ∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide)
    (h : ∀ i ∈ l, ∀ v ∈ paces i, Serves env p A call C (D.paced v) R X i) (o : ∀ i ∈ D.numbers, i ∉ l → ∃ f : List W → List W, ∀ x, Computes C D R X i x (f x)) (c : fit D) (e : ∀ r, (call r).nArg = r.all) :
    JoinedOn l env p A call C D R X wide paces := by
  have : ∀ i v, ∃ f : List W → List W, (i ∈ l → v ∈ paces i → Performs env p A (call ((D.paced v).runOf i)) i f) ∧ (i ∈ D.numbers → v ∈ paces i → ∀ x, Computes C D R X i x (f x)) := fun i v => by
    by_cases a : i ∈ l
    · by_cases b : v ∈ paces i
      · exact let ⟨f, x, y⟩ := h i a v b; ⟨f, fun _ _ => x, fun _ _ z => computes_paced (y z)⟩
      · exact ⟨id, fun _ k => absurd k b, fun _ k => absurd k b⟩
    · by_cases b : i ∈ D.numbers
      · exact let ⟨f, x⟩ := o i b a; ⟨f, fun k => absurd k a, fun _ _ => x⟩
      · exact ⟨id, fun k => absurd k a, fun k => absurd k b⟩
  choose g hg using this
  refine ⟨w, fun v i => g i v, fun i hi v hv => ⟨by rw [e, run_paced]; rfl, (hg i v).1 hi hv⟩, fun J control lj P a n k => ?_⟩
  obtain ⟨a, b⟩ := outside_yields (f := fun i x => (List.range (D.runOf i).results).map ((g i (paceOf (paces i) (D.runOf i) x) x).getD · 0)) (control := control) (named_all D) (fun _ _ _ => by simp) lj
  refine k _ _ J control (fun i hi => ⟨a i hi, fun x => ⟨Computes.within ((hg i _).2 hi ?_ x) (List.all_eq_true.1 c i hi), by simp⟩⟩) b
  unfold paceOf; dsimp only; split
  · assumption
  · have := ne i; cases e : paces i <;> simp_all

/-- What the assembly computes under the first layout serves as a function that obeys, in the runs that do not differ. -/
theorem others {l : List ℕ} {env p A call C D E R X} (s : ∀ i ∈ D.numbers, Serves env p A call C D R X i) (h : E.numbers.all fun i => l.contains i || D.numbers.contains i && D.beside E i) :
    ∀ i ∈ E.numbers, i ∉ l → ∃ f : List W → List W, ∀ x, Computes C E R X i x (f x) := fun i hi n => by
  have := List.all_eq_true.1 h i hi
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, n, false_or] at this
  exact let ⟨f, _, y⟩ := s i this.1; ⟨f, fun x => computes_beside this.2 (y x)⟩

end Text
end NistP.Small
