import NistP.Small.Init.SavedBy
import NistP.Small.Text.AnyCases
import NistP.Small.Check.Routine
import NistP.Kernel.All
/-! # The functions of fastp.h over the functions that the calls of the assembly perform, with the routines in place -/
namespace NistP.Small.Text
open Isa Isa.Core Isa.X86

/-- The run that reads a digest gives what the run on the digest with zeros before it gives (`digest_same`). -/
def Padded {p : ℕ} (D : Dump) (X : Format p) (f : ℕ → List W → List W) : Prop :=
  ∀ n z, z + n ≤ D.form.size → ∀ h : Bytes, h.length = n → ∀ ι ι' x x', ι 0 = values h → ι' 0 = values (.replicate z 0 ++ h) →
    (∀ g ∈ D.givenOf (100 + n), g.Holds X ι x) → (∀ g ∈ D.givenOf (100 + (z + n)), g.Holds X ι' x') → f (100 + n) x = f (100 + (z + n)) x'

/-- As `JoinedAny`, for the texts of l, each with its function and kind of length: nothing is asked of routines any more.  Run i on the words x finds the return address and the saved registers e i x. -/
def Ends (env : Isa.Core.Env) (p : Isa.Core.Program) (A : Abi) (call : Run → Call) (C : Curve) (D D₀ : Dump) (X : Format C.p) (wide : Bool) (paces : ℕ → List ℕ) (l : List (Edge.Program × ℕ × Bool)) : Prop :=
  (∀ v ∈ paces 99, Cleans env p A (call (wipeRun (D.paced v))) wide) ∧ ∃ g : ℕ → ℕ → List W → List W,
    (∀ i ∈ D.numbers, ∀ v ∈ paces i, (call ((D.paced v).runOf i)).nArg = (D.runOf i).all ∧ Performs env p A (call ((D.paced v).runOf i)) i (g v i)) ∧
    ∀ (J e : ℕ → List W → List W) control, (∀ i x, (J i x).length = memoryWords) →
      let f i x := (List.range (D.runOf i).results).map ((g (paceOf (paces i) (D.runOf i) x) i (trailed (D.runOf i).all (e i x) x)).getD · 0)
      Padded D₀ X f ∧ ∀ x ∈ l, AnyWith (outside D f J control) C D₀ X x.1 x.2.1 x.2.2

theorem JoinedAny.ends [Routines] {env p A call C D D₀ R X wide paces l} (j : JoinedAny env p A call C D D₀ R X wide paces) (d : ∃ l, D = { D₀ with constants := l } ∧ D.key = D₀.key) (b : below D₀)
    (h : ∀ x ∈ l, AnswersAny C D₀ R X x.1 x.2.1 x.2.2) : Ends env p A call C D D₀ X wide paces l :=
  let ⟨g, a, o⟩ := j.behind d b
  ⟨j.1, g, a, fun J e control k => ⟨fun _ _ le _ l _ _ _ _ => digest_same (o J e control k).1 le l, fun x m => (o J e control k).2.2 _ _ _ (h x m)⟩⟩

/-- STATUS: the values of PACE of a set are all that the shims let pass in a run, where the routines find the bits v. -/
theorem paces_cover {D : Dump} {mask v i u} (h : u / 16 ∈ D.highs i) (r : i < 99 → X86.routed (D.run i) → u &&& mask = v) : u ∈ X86.Routine.pacesAt D mask v i := by
  have m : u ∈ ((D.highs i).flatMap fun h => List.range' (16 * h) 16).filter fun u => !(i < 99 && X86.routed (D.run i)) || u &&& mask == v :=
    List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨_, h, List.mem_range'_1.2 (by omega)⟩, by by_cases a : i < 99 <;> by_cases b : X86.routed (D.run i) <;> simp_all⟩
  unfold X86.Routine.pacesAt; dsimp only; split
  · rename_i e; exact absurd (e ▸ m) List.not_mem_nil
  · exact m

open Lean Elab in
/-- The text, function and kind of length of a theorem that ends in `AnswersAny` -/
elab "case_of% " n:ident : term => do
  let some t := (← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)).type.find? (·.isAppOf ``AnswersAny) | throwError "no case"
  let a := t.getAppArgs
  Meta.mkAppM ``Prod.mk #[a[5]!, ← Meta.mkAppM ``Prod.mk #[a[6]!, a[7]!]]

end NistP.Small.Text
