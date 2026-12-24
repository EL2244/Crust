import Sylvanite.Proof.Math.Passwords.HardenDefs
import Sylvanite.Proof.Math.Passwords.LinHarden
import Sylvanite.Proof.Math.Passwords.HardenSyncBase
/-! Bisimilar programs run against the same stateful handler give coupled results with the same final state. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Uc Final.Model

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak α β : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {shape : Bytes → Option Shape} {rates : Rate × Rate}
  {π : Par}

theorem Bis.lift {Q σ : Type} {R : Q → Type} {γ δ} {Φ : γ → δ → Prop} {c : Comp Q R γ} {c' : Comp Q R δ}
    (h : Bis Φ c c') (k : ∀ q, σ → PMF (R q × σ)) (t : σ) :
    Lift (fun o o' => Φ o.1 o'.1 ∧ o.2 = o'.2) 0 (c.run k t) (c'.run k t) := by
  induction h generalizing t with
  | pure h => exact .pure ⟨h, rfl⟩
  | query q _ ih => exact .bind_same _ fun o _ => ih o.1 o.2
  | sample p _ ih => exact .bind_same _ fun o _ => ih o t

end Sylvanite.Pw.Harden
