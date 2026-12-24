import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Cost.Proof.Join
import Cost.Proof.Table
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedSectionVars false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)]
  [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] {E : Library} {M : Reduction}
  {o : Q → Bool} {ρ D D' a g b b' : ℕ} {ok ok' : Val → Prop}

theorem Reduction.Own.more (hok : ∀ v, ok v → ok' v) (e : b ≤ b') (p : Prog Q R α) :
    ∀ {v k k'}, M.Own α' R' E o ρ b ok p v k → k ≤ k' → M.Own α' R' E o ρ b' ok' p v k' := by
  induction p with
  | ret a => exact fun h e => ⟨hok _ h.1, Ends.mono (fun r j ⟨h1, h2, h3⟩ => ⟨by omega, h2, by omega⟩) h.2⟩
  | draw l f ih => exact fun h e => ⟨hok _ h.1, fun b hb => ih b (h.2 b hb) e⟩
  | ask x f ih =>
    refine fun h e' => ⟨hok _ h.1, ?_⟩
    have h2 := h.2
    change ite _ _ _ at h2 ⊢
    split_ifs at h2 ⊢
    · exact fun r => ih r (h2 r) e'
    · exact Ends.mono (fun r j ⟨h1, h2, h3⟩ => ⟨by omega, ⟨h2.1, h2.2.trans e⟩, ih _ h3 (by omega)⟩) h2
theorem Reduction.Costs.more {A : I → Prog Q R α} {ι T T' : ℕ} (h : M.Costs I' α' R' E o ρ b A ι T ok) (hok : ∀ v, ok v → ok' v)
    (e : b ≤ b') (e' : T ≤ T') : M.Costs I' α' R' E o ρ b' A ι T' ok' := fun i hi =>
  Ends.mono (fun r j ⟨h1, h2, h3⟩ => ⟨by omega, ⟨h2.1, h2.2.trans e⟩, Own.more hok e _ h3 (by omega)⟩) (h i hi)

end Cost
