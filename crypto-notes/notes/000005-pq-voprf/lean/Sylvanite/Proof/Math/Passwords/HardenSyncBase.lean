import Sylvanite.Proof.Math.Passwords.HardenDefs
import Sylvanite.Proof.Math.Passwords.BridgeCostHarden
import Sylvanite.Proof.Math.Passwords.EncRun
/-!
Lemmas for the two modes of the thief's game: runs that are equal until both sides are bad, and what `spend` does to
the functionality.
-/
open ENNReal
namespace Sylvanite
namespace Comp
variable {Q : Type} {R : Q → Type} {α σ τ : Type} {h : ∀ q, σ → PMF (R q × σ)} {h' : ∀ q, τ → PMF (R q × τ)}

/-- Equal until both sides are bad. -/
theorem run_until_both (Φ : σ → τ → Prop) (bad : σ → Prop) (bad' : τ → Prop)
    (hb : ∀ q s, bad s → ∀ o ∈ (h q s).support, bad o.2) (hb' : ∀ q t, bad' t → ∀ o ∈ (h' q t).support, bad' o.2)
    (step : ∀ q s t, Φ s t → Lift (fun o o' => (bad o.2 ∧ bad' o'.2) ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (h q s) (h' q t))
    (c : Comp Q R α) {s t} (e : Φ s t) :
    Lift (fun o o' => (bad o.2 ∧ bad' o'.2) ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0 (c.run h s) (c.run h' t) := by
  induction c generalizing s t with
  | pure a => exact .pure (.inr ⟨rfl, e⟩)
  | sample p k ih => exact .bind_same p fun b _ => ih b e
  | query q k ih =>
    refine zero_add (0 : ℝ≥0∞) ▸ (step q s t e).bind ?_
    rintro ⟨a, s⟩ - ⟨b, t⟩ - (⟨x, y⟩ | ⟨rfl, x⟩)
    · exact .of_forall fun o ho o' ho' => .inl ⟨run_inv _ bad hb _ _ x o ho, run_inv _ bad' hb' _ _ y o' ho'⟩
    · exact ih _ x
end Comp

namespace Pw.Harden.Sync
open Final Final.Uc Final.Model Sylvanite.Comp

variable {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {ob : O → Bytes} {blank : O}
  {hard : Stretch → Bytes → Bytes → Bytes} {Leak : Type} {M : Model Bytes H} {S : Scheme Bytes H Leak}
  {X : Uc.Simulator M (ef.world ob blank) Leak} {ver : Bool} {π : Par}

theorem spend_fn {f g : Uc.Fn} {i t n} (e : f.spend i t n = some g) : g = { f with tickets := g.tickets } := by
  unfold Fn.spend at e; split_ifs at e <;> cases e <;> rfl

end Pw.Harden.Sync
end Sylvanite
