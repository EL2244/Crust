import SeedEngine.Witness.GameSmall
import SeedEngine.Proof.Honest
/-! # An honest batch on the small setting

The premises of the claim on honest batches can be met, and a batch with one input gives its owner the value that it put in. -/
noncomputable section
namespace SeedEngine.Witness.Small
open Common Finset Function Classical Setting
open scoped ENNReal

/-- The program with one input of holder 1, whose wire is the output, among four targets. -/
def inputProgram : G.Program := prog univ Role.input.get none fun _ => some ⟨inputWire, none, {1}⟩

/-- The plan with any known streams and private values. -/
def plan (known : G.Table) (x : Fin 4 → Z) : G.Plan where
  prog := inputProgram
  known := known
  lasting _ l := l.elim
  priv := x
  salt _ := default
  name ν := ⟨false, ν, default, default, false⟩
  source _ _ := (default, false)
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := m (.prog ())
  lead := 0

theorem input_good : inputProgram.Good (matching inputProgram) (profile fun _ => inputProgram) :=
  good_input (subset_univ _) _ fun _ _ k => by obtain rfl := Option.some.inj k; exact ⟨rfl, Subset.refl _⟩

theorem plan_fits (known x) : (plan known x).Fits (profile fun _ => inputProgram) where
  parse _ _ := rfl
  fresh _ _ := rfl
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ := fun ⟨k, _⟩ => congrArg some (funext fun y => by
    cases y with
    | prog p => rfl
    | nbit j t _ => exact t.2.elim0
    | note j t => exact t.2.elim0
    | kbit j t _ => exact t.2.elim0
    | part j i => exact i.elim0
    | level c i _ => exact i.elim0
    | bundle b => exact b.elim
    | coin b =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg Finset.not_nonempty_empty))).symm
    | opened c s =>
      rw [← k]
      exact (if_neg fun c => c.2.1 (c.1.symm.trans (if_neg fun f => f rfl))).symm)

theorem not_refused (known x t a) : ¬ (plan known x).Refused t a := by
  rintro (⟨_, _, _, _, k⟩ | ⟨_, k, _⟩)
  exacts [k trivial, Finset.not_nonempty_empty k]

/-- **An honest batch passes,** with an outsider and a corrupt preparer: all honest targets get a result, and holder 1 finds its
private value at the output. -/
theorem honest_input (known hid : G.Table) (x : Fin 4 → Z) :
    ∀ r ∈ (lawWith (real (profile fun _ => inputProgram)).answer ((plan known x).run (profile fun _ => inputProgram))
      (Real.first hid, fun _ => none)).support,
      (∀ j ≠ 0, (r.1.2.2 j).isSome) ∧ ((r.1.2.2 1).bind fun o => (o.held () true).bind (·.value)) = some (x 1) := by
  have := Proof.Honest.passes G ok _ _ (plan known x) input_good (plan_fits known x) hid
  rw [show (plan known x).prog.nodeChance = 0 by simp [Program.nodeChance, plan, inputProgram], nonpos_iff_eq_zero,
    mean_ind_eq_zero] at this
  intro r hr
  obtain ⟨-, -, g, y, -, out⟩ := (not_not.1 (this r hr)).resolve_right (not_refused _ _ _ _)
  refine ⟨fun j hj => by rw [out j ⟨mem_univ j, by simpa using hj⟩]; rfl, ?_⟩
  rw [out 1 ⟨mem_univ _, by decide⟩]
  have (h : G.Hand) (e : G.Replies) : inputProgram.wire inputWire none h (inputProgram.run h x e 1) = x 1 := by
    rw [inputProgram, inputWire, wire_none]
    erw [run_input]
    simp
  rw [Option.bind_some]
  dsimp only
  rw [show (plan known x).prog.out () true = some ⟨inputWire, none, {1}⟩ from rfl, Option.map_some,
    Option.bind_some]
  dsimp only
  rw [if_pos (mem_singleton_self _)]
  exact congrArg some (this _ _)

end SeedEngine.Witness.Small
