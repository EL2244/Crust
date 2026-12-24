import NistP.Small.Served.Paced
import NistP.Small.Text.Any
/-! # The theorems for all values of cpu and all lengths, over the functions that the calls of the assembly perform -/
namespace NistP.Small.Text
variable [Routines]
open Isa Isa.Core Isa.X86
set_option maxRecDepth 100000
set_option exponentiation.threshold 700

/-- As JoinedAt, for theorems over the dump D₀ of one value of cpu; D is the dump of the value that the driver is given.  The functions obey, so that `digest_same` holds of them. -/
def JoinedAny (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D D₀ : Dump) (R : C.S) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) : Prop :=
  (∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ D.numbers, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ J control, (∀ i x, (J i x).length = memoryWords) → let f i x := (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i x).getD · 0)
      Obeys (outside D f J control) C D₀ R X f ∧ ∀ P a short, AnswersAny C D₀ R X P a short → AnyWith (outside D f J control) C D₀ X P a short

theorem obeys_with {C : Curve} {D : Dump} {R X Y f J control l} (k : Dump.key { D with constants := l } = D.key) (O : Obeys Y C { D with constants := l } R X f) (L : Leaves Y { D with constants := l } J control) :
    Obeys Y C D R X f ∧ Leaves Y D J control := by
  have r (i) : Dump.runOf { D with constants := l } i = { D.runOf i with consts := l.zipIdx.map (·.swap) } := by
    unfold Dump.runOf; split
    exacts [run_with D l i, rfl]
  have c : Dump.consts { D with constants := l } = D.consts := by rw [Dump.consts_key, k, ← Dump.consts_key]
  have n : Dump.constant { D with constants := l } 4 = D.constant 4 := congrArg (·.n) c
  constructor
  · intro i hi
    simpa only [machineSum, r, Run.all, Run.results, Run.nArg, Run.in1At, Run.in0At, Run.tableAt, Computes, Dump.givenOf, Dump.wantOf, Dump.refusing, run_with, c, Spoilt, Bad, Bad8, n] using O i hi
  · exact ⟨fun i hi => by simpa only [leftSum, r, Run.all, Run.nArg, Run.in1At, Run.in0At, Run.tableAt] using L.1 i hi, L.2⟩

theorem JoinedAny.of {env p A call C D D₀ R X wide} {paces : ℕ → List ℕ} (d : ∃ l, D = { D₀ with constants := l } ∧ D.key = D₀.key) (ne : ∀ i, paces i ≠ []) (w : ∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide)
    (h : ∀ i ∈ D.numbers, ∀ v ∈ paces i, Serves env p A call C (D.paced v) R X i) (c : fit D) (e : ∀ r, (call r).nArg = r.all) : JoinedAny env p A call C D D₀ R X wide paces := by
  obtain ⟨g, a, b⟩ := Serves.pacedAt ne h (named_all D) c
  obtain ⟨l, rfl, k⟩ := d
  exact ⟨w, g, fun i hi v hv => ⟨by rw [e, run_paced]; rfl, a i hi v hv⟩, fun J control l => have o := obeys_with k (b J control l).1 (b J control l).2; ⟨o.1, fun P a n q => q _ _ J control o.1 o.2⟩⟩

end NistP.Small.Text
