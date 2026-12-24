import Gyre.Async.Witness.Control.EndsFour

namespace Gyre.Async

namespace Wit

def planBare : Plan := ⟨fun r => decide (r ≠ 3), fun r => decide (r = 2), fun r => decide (r ≠ 0)⟩

def circBare : Circ Z Z ℕ :=
  { circE false planBare with
    attemptSet := 4
    forms := fun _ _ m vals st => match st with
      | .w r => [one (.a 1 r 0)]
      | .psi r => [⟨(if planBare.live r && !planBare.voids r then 1 else 0 : Z) • LinearMap.proj (Wire.a 1 r 1) +
          ((valsAt vals (.w r)).headD 0 + (m.getD 0 : ℕ)) • LinearMap.proj (Wire.key 0), 0⟩]
      | .lam r => [⟨LinearMap.proj (Wire.a 1 r 0) +
          (if planBare.accepts r then 0 else 1 : Z) • LinearMap.proj (Wire.a 1 r 1), 0⟩]
      | _ => [] }

def ctxBare : Ctx Z Z ℕ := { ctxE false planBare with circ := circBare }

theorem goodBare : ctxBare.Good :=
  { goodE (stop := false) (p := planBare) with
    attemptOnly := by
      intro s η m vals st r x y hst hk hw φ hφ
      have h0 : x (.a 1 r 0) = y (.a 1 r 0) := hw _ (by simp [ctxBare, circBare, circE])
      have h1 : x (.a 1 r 1) = y (.a 1 r 1) := hw _ (by simp [ctxBare, circBare, circE])
      cases st <;> simp only [Step.attemptNo, Option.some.injEq, reduceCtorEq] at hst <;> subst hst <;>
        simp only [ctxBare, circBare, List.mem_singleton] at hφ <;> subst hφ <;>
        simp [one, h0, hk 0]
      all_goals split <;> simp [h1]
    attemptSet_size := by simp [ctxBare, circBare] }

theorem preFreeBare : PreFree ctxBare := preFreeE (stop := false) (p := planBare)

def readsEight (σ : St) (r : ℕ) : Bool :=
  (fourReads σ 16 (.w r)).any fun w => (fourReads σ 11 (.psi r)).any fun y => (fourReads σ 16 (.lam r)).any fun l =>
    decide (w + 5 ≠ 0 ∧ y - (l - w) = (w + 5) * keygenS1)

end Wit

end Gyre.Async
