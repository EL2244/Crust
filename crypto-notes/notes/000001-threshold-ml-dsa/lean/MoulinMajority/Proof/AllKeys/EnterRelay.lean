import MoulinMajority.Proof.AllKeys.Plan
import MoulinMajority.Proof.Reduction.TopBuilt
open Common.Hop Shared.Gauss.Core MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common (Layer Nothing)
open Shared.Gauss.Core (calls_map calls_if)

def ansKeys (_ : Unit) : (x : Call) → Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) x.Reply
  | .ora (.h y) => call (Sum.inl (Ask.f y))
  | .ora (.a rho) => call (Sum.inr (Ora.a rho))
  | .ora (.tie rid ω) => call (Sum.inr (Ora.tie rid ω))
  | .key _ => pure none
  | .under .. => pure none
theorem reads_keys (C : Caps) : (toKeys C).Reads Call.isOra Ask.isOra (fun _ => ()) ansKeys (max · 1) := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x <;> first | rfl | cases h
  · rcases x with (y | rho | ⟨rid, ω⟩) | cls | x
    · exact weigh_below rfl (le_max_left ..)
    · exact weigh_side _ (le_max_right ..)
    · exact weigh_side _ (le_max_right ..)
    all_goals cases h
theorem calls_side {α : Type} {p : X α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (onBelow Ask.isOra) (side p) 0 := by
  have := calls_via (c' := onBelow Ask.isOra) (k := 0)
    (r := fun z => (call (Sum.inr z) : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) _)) h fun z => calls_call (Sum.inr z) (Nat.le_of_eq rfl)
  rw [side]; simpa using this
theorem calls_keys (C : Caps) (x : Call) (s) (hx : ¬ Call.isOra x) :
    Law.Calls (onBelow Ask.isOra) ((toKeys C).host x s) 0 := by
  rcases x with z | cls | ⟨κ, x⟩
  · exact (hx rfl).elim
  · exact Shared.Gauss.Core.calls_map _ (calls_side (calls_answer ..))
  · cases x with
    | use u => exact calls_ite ⟨le_rfl, fun _ => trivial⟩ trivial
    | publish =>
      refine calls_add (n := 0) (m := 0) (calls_side (calls_answer ..)) fun r => ?_
      split
      · exact ⟨le_rfl, fun _ => trivial⟩
      · trivial
    | _ => exact Shared.Gauss.Core.calls_map _ (calls_side (calls_answer ..))
theorem relays' : Relays := fun C =>
  ⟨⟨_, reads_keys C⟩, ⟨fun _ => trivial, fun x s h _ => Chain.spends_any (calls_keys C x s h), fun _ _ _ => trivial⟩⟩
end MoulinMajority.AllKeys
