import Common.Channels.Statement
/-! # The premise on budgets can be met

A protocol whose parties commit, release and ask for the verdict in turn makes one act a step, and an adversary that
makes three steps and calls no hash meets the budget. -/
noncomputable section
namespace Common.Channels.Witness
open Common.Threshold
abbrev plainTypes : Types := { Id := ℕ, Card := ℕ, Pub := Unit, Key := Unit, Msg := Unit, Sig := Unit }
variable {ρ : Rounds ℕ} (a : ρ.At)
/-- One check: a command starts it, and each reply moves it on. The party outputs the verdict. -/
def oneCheck : Protocol plainTypes Empty (fun _ => Unit) ρ where
  In := Bool
  Out := Prop
  State := ρ.D
  setup := pure ((), fun _ => 0, ())
  card _ i := i
  coins := .pure ()
  step _ _ x _ δ := match x with
    | .inl _ => .ask (.inr (.commit a δ)) fun _ => .ret ((False, []), δ)
    | .inr false => .ask (.inr (.release a)) fun r => .ret ((r, []), δ)
    | .inr true => .ask (.inr (.passes a)) fun r => .ret ((r, []), δ)
  ideal _ _ x := x.elim
  verify _ _ _ _ := pure False
/-- Three steps at party 0, on any lists of commitments and openings. -/
def threeSteps (Γ : Suite ρ) (e e' : Γ.Proof) : Adversary (Real (oneCheck a) Γ) Unit := fun _ =>
  .ask (.step 0 0 (.inl (.other ()))) fun _ => .ask (.step 0 0 (.inr (false, e))) fun _ =>
    .ask (.step 0 0 (.inr (true, e'))) fun _ => .ret ()
theorem budget (Γ : Suite ρ) (e e' : Γ.Proof) : Budget (oneCheck a) Γ (threeSteps a Γ e e') 3 0 1 :=
  ⟨fun _ => ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    fun _ _ x _ _ => by rcases x with _ | _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩⟩
end Common.Channels.Witness
