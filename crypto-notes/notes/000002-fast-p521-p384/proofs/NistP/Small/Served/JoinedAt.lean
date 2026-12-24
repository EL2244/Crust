import NistP.Small.Served.Joined
/-! # The assembly under the C text, where each run has its own values of PACE -/
namespace NistP.Small
variable [Routines]
open Isa Isa.Core Isa.X86 NistP.Edge NistP.Edge.Sym
variable {C : Curve} {D : Dump} {R : C.S} {X : Format C.p}

/-- STATUS: `Serves.obeys` where the calls ask for words PACE that depend on the run. -/
theorem Serves.pacedAt {env p A call} {paces : ℕ → List ℕ} (ne : ∀ i, paces i ≠ []) (h : ∀ i ∈ D.numbers, ∀ v ∈ paces i, Serves env p A call C (D.paced v) R X i) (n : named D)
    (c : D.numbers.all fun i => (D.wantOf i ++ if i < 100 then D.refusing i else []).all (Arg.inside (D.runOf i).results)) :
    ∃ g : ℕ → ℕ → List W → List W, (∀ i ∈ D.numbers, ∀ v ∈ paces i, Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
      let f i x := (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)
      ∀ J control, (∀ i x, (J i x).length = memoryWords) → Obeys (outside D f J control) C D R X f ∧ Leaves (outside D f J control) D J control := by
  choose! g' hg using h
  let g v i := g' i v
  refine ⟨g, fun i hi v hv => (hg i hi v hv).1, fun J control lj => ?_⟩
  obtain ⟨a, b⟩ := outside_yields (f := fun i x => (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)) (control := control) n (fun _ _ _ => by simp) lj
  refine ⟨fun i hi => ⟨a i hi, fun x => ⟨Computes.within (computes_paced ((hg i hi _ ?_).2 x)) (List.all_eq_true.1 c i hi), by simp⟩⟩, b⟩
  unfold paceOf; dsimp only; split
  · assumption
  · have := ne i; cases e : paces i <;> simp_all

namespace Text
/-- With each word v of paces i in PACE (of paces 99 for END 1 alone) the calls i of the assembly perform functions g v on all their words.  With functions outside the C text that yield the results of g v
for the v that they find, whatever else the calls leave (J) and whatever the control word, what is shown over functions that obey holds.
END 1 alone does what the shims put in its place. -/
def JoinedAt (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D : Dump) (R : C.S) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) : Prop :=
  (∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ D.numbers, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ J control, (∀ i x, (J i x).length = memoryWords) → ∀ P a n, AnswersOver C D R X P a n →
      AnswersWith (outside D (fun i x => (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)) J control) C D X P a n

theorem JoinedAt.of {env p A call C D R X wide} {paces : ℕ → List ℕ} (ne : ∀ i, paces i ≠ []) (w : ∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide)
    (h : ∀ i ∈ D.numbers, ∀ v ∈ paces i, Serves env p A call C (D.paced v) R X i) (c : fit D) (e : ∀ r, (call r).nArg = r.all) : JoinedAt env p A call C D R X wide paces := by
  obtain ⟨g, a, b⟩ := Serves.pacedAt ne h (named_all D) c
  exact ⟨w, g, fun i hi v hv => ⟨by rw [e, run_paced]; rfl, a i hi v hv⟩, fun J control l P a n k => k _ _ J control (b J control l).1 (b J control l).2⟩

end Text
end NistP.Small
