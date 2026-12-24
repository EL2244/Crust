import Potluck.Spec.Inverters
import Faest.Proof.LevelsIdle
/-! The theorem `InvertersTest` of `Potluck/Spec/Inverters.lean`. -/
namespace Faest
open Prog Levels

theorem Ctx.advOW_find {C : Ctx} (h : ∀ pk, C.validKey pk (.allOnes _) = false) (p : PK C.P → Prog C.O (List C.Key)) :
    C.advOW (fun pk => ((p pk).simulate lazyRO []).bind fun r => .pure ((r.1.find? (C.validKey pk)).getD (.allOnes _))) =
      C.hits p := by
  simp only [Ctx.advOW, Ctx.hits, probROM, prob_eq, bind_eq, pure_eq, expect_bind, expect_pure, simulate_bind, simulate_pure]
  refine congrArg _ (funext fun kp => congrArg _ (funext fun r => ?_))
  congr 2
  cases e : r.1.find? (C.validKey kp.2) with
  | none => simpa [h] using List.find?_eq_none.1 e
  | some a => exact (List.find?_some e).trans (List.any_eq_true.2 ⟨a, List.mem_of_find?_eq_some e, List.find?_some e⟩).symm

theorem invertersTest : InvertersTest := fun s T b =>
  have h := (spoilt_of (C := faest s T b) s rfl).2.2
  ⟨fun _ => ⟨Ctx.advOW_find h _, Ctx.advOW_find h _⟩, fun _ _ => Ctx.advOW_find h _⟩

end Faest
