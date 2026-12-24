import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.Statement.Rows
noncomputable section
namespace Rime.Estimates.Bound
open Classical Function Shared.Games Common
theorem even {β : Type} {p : PMF β} {f : Fintype β} (h : ∀ n : Nonempty β, p = @unif β f n) :
    ∃ (_ : Fintype β) (_ : Nonempty β), p = unif β := ⟨f, ⟨p.support_nonempty.some⟩, h _⟩
theorem flat_laws {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}
    (h : Flat ν) (h' : Flat ν') : Flat (laws ν ν') := fun | .inl z => h z | .inr z => h' z
theorem flat_none {V : Empty → Type} (ν : (z : Empty) → PMF (V z)) : Flat ν := fun z => z.elim
theorem flat_use : Flat Use.law := fun u => by cases u <;> exact even fun _ => rfl
variable {G : Setting}
theorem flat_name : Flat (DrawName.law (G := G)) := fun u => by cases u <;> exact even fun _ => rfl
theorem flat_deal : Flat (Deal.law (G := G)) := fun u => by cases u <;> exact even fun _ => rfl
end Rime.Estimates.Bound
