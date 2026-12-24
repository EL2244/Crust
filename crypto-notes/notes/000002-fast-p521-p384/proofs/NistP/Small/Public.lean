import NistP.Small.Plan
import NistP.Small.Flow
import Mathlib.Data.Nat.ModEq
import Isa.ReachLemmas
/-! # Calls on public data -/
namespace NistP.Small
open Isa Isa.Core Isa.X86 Isa.Sym
open NistP.SmallBase.Trace (Ideal)
variable {q : ℕ} {X : Format q} {D : Ideal} {F : Calls} {env : Env} {p : Program} {d : Done} {A : Abi} {g : Call} {steps c f}

/-- STATUS: a whole call that the check accepts meets spec; nothing is stated on time and clearing. -/
theorem Done.public_call (hl : Loaded env p) (hp : ∀ i x, F.pre i x) (G : d.Good X D F env p) (h : d.whole p A g steps = some (c, f)) {spec : List W → List W → Prop}
    (s : (∀ i args k, .app i args k ∈ f.body → Means X D (F.fn i) k (d.means i)) → ∀ x, spec x (f.eval F x)) : PublicCall env p A g spec :=
  let ⟨v, a, b, m⟩ := Done.whole_sound hl hp G h
  ⟨c, v.toR.mono (fun _ => id) fun x _ _ e => e ▸ s m x, a, b⟩

/-- STATUS: such a call is a step of a flow. -/
theorem Done.public_step (hl : Loaded env p) (hp : ∀ i x, F.pre i x) (G : d.Good X D F env p) (h : d.whole p A g steps = some (c, f)) (k want) :
    PublicCall env p A g fun x y => ∃ σ, Step.Leads X D k ⟨f, d.means, want⟩ x (y.drop 1) σ :=
  Done.public_call hl hp G h fun m x => ⟨_, F, x, fun _ _ => rfl, m, rfl, rfl⟩

end NistP.Small
