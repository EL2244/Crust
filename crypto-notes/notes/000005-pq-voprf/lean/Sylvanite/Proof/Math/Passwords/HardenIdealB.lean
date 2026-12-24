import Sylvanite.Proof.Math.Passwords.HardenIdealA
/-! Settling a session leaves the corrupt keys of the functionality unchanged. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Uc Final.Model Sylvanite.Comp
variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par}

theorem settle_corrupt {f g : Uc.Fn} {pre v s r o is} (e : f.settle pre v s r o = some (is, g)) :
    g.corrupt = f.corrupt := by
  have sp : ∀ {i t k g}, f.spend i t k = some g → g.corrupt = f.corrupt := fun e => by
    unfold Uc.Fn.spend at e
    split_ifs at e <;> cases e <;> rfl
  simp only [Uc.Fn.settle, Option.bind_eq_bind] at e
  split_ifs at e
  all_goals
    simp only [Option.bind_eq_some_iff] at e
    obtain ⟨ls, -, _, -, e⟩ := e
    split at e
    · split_ifs at e
      · cases e; rfl
      · obtain ⟨g', e', e⟩ := Option.bind_eq_some_iff.1 e
        cases e; exact sp e'
    · cases e; rfl

end Sylvanite.Pw.Harden
