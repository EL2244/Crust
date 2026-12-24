import NistP.Small.Init.Behind
import NistP.Small.Text.AnyJoin
/-! # The joins for all values of cpu and with routines, for every return address and all saved registers -/
namespace NistP.Small.Text
variable [Routines]
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
variable {C : Curve} {D D₀ : Dump} {X : Format C.p}

/-- As the last parts of JoinedAt and JoinedAny, where run i on the words x finds the return address and the saved registers e i x. -/
def SavedAny (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D D₀ : Dump) (R : C.S) (X : Format C.p) (paces : ℕ → List ℕ) : Prop :=
  ∃ g : ℕ → ℕ → List W → List W, (∀ i ∈ D.numbers, ∀ v ∈ paces i, Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ (J e : ℕ → List W → List W) control, (∀ i x, (J i x).length = memoryWords) →
      let Y := outside D (fun i x => (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i (trailed (D.runOf i).all (e i x) x)).getD · 0)) J control
      (∀ P a n, AnswersOver C D R X P a n → AnswersWith Y C D X P a n) ∧ ∀ P a short, AnswersAny C D₀ R X P a short → AnyWith Y C D₀ X P a short

def below (D : Dump) : Bool := D.numbers.all fun i => (D.givenOf i).all (·.below (D.runOf i).all)
omit [Routines] in
theorem below_with (h : below D) (l) : below { D with constants := l } := by
  have r := run_with D l
  simpa only [below, Dump.numbers, Dump.givenOf, Dump.runOf, r, digestRun, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, apply_ite Run.out, apply_ite Run.memIn, apply_ite Run.tables, apply_ite Run.in0, apply_ite Run.in1] using h

theorem JoinedAny.behind {env p A call R wide paces} (j : JoinedAny env p A call C D D₀ R X wide paces) (d : ∃ l, D = { D₀ with constants := l } ∧ D.key = D₀.key) (b : below D₀) :
    ∃ g : ℕ → ℕ → List W → List W, (∀ i ∈ D.numbers, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
      ∀ (J e : ℕ → List W → List W) control, (∀ i x, (J i x).length = memoryWords) →
        let f i x := (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i (trailed (D.runOf i).all (e i x) x)).getD · 0)
        Obeys (outside D f J control) C D₀ R X f ∧ (∀ P a n, AnswersOver C D R X P a n → AnswersWith (outside D f J control) C D X P a n) ∧
          ∀ P a short, AnswersAny C D₀ R X P a short → AnyWith (outside D f J control) C D₀ X P a short := by
  obtain ⟨-, g, a, o⟩ := j
  obtain ⟨l, rfl, k⟩ := d
  refine ⟨g, a, fun J e control lj => ?_⟩
  intro f
  let Y := outside { D₀ with constants := l } f J control
  have c : Dump.consts { D₀ with constants := l } = D₀.consts := by rw [Dump.consts_key, k, ← Dump.consts_key]
  have n : Dump.constant { D₀ with constants := l } 4 = D₀.constant 4 := congrArg (·.n) c
  have cw {i x y} (h : Computes C D₀ R X i x y) : Computes C { D₀ with constants := l } R X i x y := by
    simpa only [Computes, Dump.givenOf, Dump.wantOf, Dump.refusing, run_with, c, Spoilt, Bad, Bad8, n] using h
  obtain ⟨u, w⟩ := outside_yields (f := fun i x => (List.range (Dump.runOf { D₀ with constants := l } i).results).map ((g (paceOf (paces i) (Dump.runOf { D₀ with constants := l } i) x) i
    (trailed (Dump.runOf { D₀ with constants := l } i).all (e i x) x)).getD · 0)) (control := control) (named_all { D₀ with constants := l }) (fun _ _ _ => by simp) lj
  have O : Obeys Y C { D₀ with constants := l } R X _ := fun i hi => ⟨u i hi, fun x => ⟨by
    have := (cw (((o J control lj).1 i hi).2 (trailed (Dump.runOf { D₀ with constants := l } i).all (e i x) x)).1).behind (List.all_eq_true.1 (below_with b l) i hi)
    have q (r : Run) : paceOf (paces i) r (trailed r.all (e i x) x) = paceOf (paces i) r x := by
      simp only [paceOf]; rw [behind_getD (by simp only [Run.all, memoryWords]; omega)]
    simpa only [q] using this, by simp⟩⟩
  have o₀ := obeys_with k O w
  exact ⟨o₀.1, fun P a n h => h _ _ J control O w, fun P a s h => h _ _ J control o₀.1 o₀.2⟩

/-- STATUS: every `JoinedAny`, with routines or without, holds for all return addresses and saved registers, and so does what `JoinedAt` says of its dump. -/
theorem JoinedAny.saved {env p A call R wide paces} (j : JoinedAny env p A call C D D₀ R X wide paces) (d : ∃ l, D = { D₀ with constants := l } ∧ D.key = D₀.key) (b : below D₀) :
    SavedAny env p A call C D D₀ R X paces :=
  let ⟨g, a, o⟩ := j.behind d b
  ⟨g, fun i hi v hv => (a i hi v hv).2, fun J e control lj => (o J e control lj).2⟩

end NistP.Small.Text
