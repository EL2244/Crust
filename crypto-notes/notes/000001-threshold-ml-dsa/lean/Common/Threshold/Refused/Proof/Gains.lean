import Common.Threshold.Refused.Proof.Swapped
import Common.Hops.Main
/-! # The swap keeps the gains of an adversary on the oracles -/
noncomputable section
namespace Common.Threshold.Refused
open Classical Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}
variable (S α) in
/-- The swap as a layer with no private oracle. -/
def swapLayer : Layer (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α (τ.Pub × (τ.Id → Option S.State))
    (Move.Reply (S := S)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (y, ())
  host
    | .step i run x, s => .ask (.inl (.step i run (voided x))) fun y => .ret (y, s)
    | x, s => .ask (.inl x) fun y => .ret (y, s)
  last a _ := pure a
theorem swapLayer_run (A : Adversary S α) : (swapLayer α S).run A = S.swap.run A := by
  funext y
  have (p : Prog (Move S) Move.Reply α) (T) :
      Prod.fst <$> (p.serve (swapLayer α S).host () >>= fun r => (swapLayer α S).last r.1 r.2).serve (keeps (swapLayer α S).ν) T =
      Prod.fst <$> p.serve Proof.swapHost () := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih => cases x <;> exact congrArg (Prog.ask _) (funext ih)
  exact this (A y) _
theorem swap_gains {A : Adversary S α} {M} {v : Gains} (h : Sends Move.isOracle A M)
    (hv : v.Bounds Move.isOracle A) : v.Bounds Move.isOracle (S.swap.run A) := by
  have profile : (swapLayer α S).Profile Move.isOracle Move.isOracle id := fun x s u => by
    cases x with
    | oracle z => exact ⟨.ask (.inl (.oracle z)) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  have steps : (swapLayer α S).Steps Move.isOracle (onBelow Move.isOracle) (fun _ => True) 0 := ⟨fun _ => trivial, fun x s u _ => by
    cases x with
    | oracle z => exact (u rfl).elim
    | _ => exact ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  have own := (Hop.owns _ _ _ _ _ _ _ _ (swapLayer α S) _ _ A M h).1 _ _ steps
  have := (Hop.passes _ _ _ _ _ _ _ _ (swapLayer α S) _ _ _ profile).1 ⟨()⟩ A v _ own hv
  rwa [zero_mul, show v.under id 0 = v by cases v; simp [Gains.under], swapLayer_run] at this
end Common.Threshold.Refused
