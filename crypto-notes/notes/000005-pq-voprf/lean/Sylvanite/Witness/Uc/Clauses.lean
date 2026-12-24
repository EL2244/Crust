import Sylvanite.Spec.Uc.Functionality
/-! The functionality on small inputs: what an answer is worth, and what the simulator is told. -/
namespace Sylvanite.Witness.UcClauses
open Final Uc
def f₀ : Fn := { keys := [some [9], some [8]] }
/-- One answer gives one value, and none for another tag or key. -/
theorem one_ticket : (f₀.grant id 1 0 [] [2]).tickets 0 [] = 1 ∧
    (f₀.grant id 1 0 [] [2]).tickets 0 [5] = 0 ∧ (f₀.grant id 1 0 [] [2]).tickets 1 [] = 0 := by decide

/-- A repeated request gives nothing, and nothing is spent that was not given. -/
theorem repeat_no_ticket : ({ f₀ with answers := [((0, [], [2]), [])] }.grant id 1 0 [] [2]).tickets 0 [] = 0 ∧
    (f₀.spend 0 [] 1).isNone := by decide

/-- The simulator cannot refuse the honest response. -/
theorem honest_settles : ({ f₀ with answers := [((0, [], [2]), [3])] }.settle id false ⟨[9], [], [2], [[7]], true⟩ [3] none).isSome := by
  decide

noncomputable def W₀ : World Empty Empty.elim Unit :=
  { M := fixed fun | .inl q => q.elim | .inr _ => (), gate := fun _ e => e.elim, bytes := fun _ => [], blank := () }
/-- A simulator that writes down the numbers that it is given. -/
noncomputable def spy : Simulator (fixed (Q := Empty) (R := Empty.elim) fun q => q.elim) W₀ Unit where
  σ := List ℕ
  init := []
  step
    | .inl (.inl e), _ | .inl (.inr e), _ => e.elim
    | .inr (.permit _ _ n), s => pure (([], false), n :: s)
    | .inr (.finish j _), s => pure (([], none), j :: s)
    | .inr (.key _), s | .inr (.upkeep _), s | .inr (.load _), s | .inr (.start ..), s => pure (([], none), s)
    | .inr (.corrupt _), s => pure (none, s)
    | .inr (.accept ..), s => pure (([], false), s)
    | .inr (.respond ..), s | .inr (.verdict ..), s => pure ([], s)
variable (S : Scheme Empty Empty.elim Unit)
/-- Value and Check tell the simulator the length of the input, Finalize the number of the session. -/
theorem value_tells : (·.2.1) <$> functionality S spy false ⊤ (free := fun _ => False) (.value 0 [] [7, 7, 7]) ([], f₀) =
    pure [3] := rfl
theorem check_tells : (·.2.1) <$> functionality S spy false ⊤ (free := fun _ => False) (.check 0 [] [7, 7, 7] []) ([], f₀) =
    pure [3] := rfl
theorem finish_tells : (·.2.1) <$> functionality S spy false ⊤ (free := fun _ => False) (.cli (.finish 1 []))
    ([], { f₀ with sessions := [none, some ⟨[9], [], [2], [[7]], false⟩] }) = pure [1] := rfl

end Sylvanite.Witness.UcClauses
