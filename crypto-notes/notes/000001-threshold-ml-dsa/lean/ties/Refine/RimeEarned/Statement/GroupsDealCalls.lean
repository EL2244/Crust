import Refine.RimeEarned.Statement.GroupsDeal
import Refine.RimeEarned.Statement.Values
import Rust.RimeEarnedGroups.Funs
/-! # The claims on the deal of a key on small groups

Each claim says that the call returns on all incoming bytes, and it fixes the whole result. The one premise is Deal.Ends, for
Deal::new: where the tests of step 3 pass, the stream of the shares holds enough good words. Deals, digests and receivers have
private fields, so the claims say that relations exist which the first calls set up. -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.groups
namespace Refine.RimeEarned.Groups
section
variable [rime_earned.Ext] (φ : Fns)
structure Dealing where
  (dealer : deal.Deal → Deal → Prop) (digest : deal.Drawn → Digest → Prop) (receiver : deal.Receiver → Receiver → Prop)
/-- Take on the receiver x of party i ends as the text says. A receiver that stays is x itself. -/
def Takes (x : deal.Receiver) (i : ℕ) : core.result.Result deal.Taken deal.NotTaken → Take → Prop
  | .Ok t, .taken kid string => deal.Taken.impl.kid t ⦃ (bytes ·.val = kid) ⦄ ∧ deal.Taken.party t ⦃ (·.val = i) ⦄ ∧
      deal.Taken.impl.string t ⦃ (bytes ·.val = string) ⦄
  | .Err (.Stays x' e), .stays w => x' = x ∧ why e = w
  | .Err (.Ended e), .ended w => why e = w
  | _, _ => False
/-- Ask, Deal and Take. The draws of the shares reject words, so Deal returns where the stream holds enough good ones. -/
structure DealClaims (R : Dealing) : Prop where
  ask : ∀ seed (d : Slice U8) fresh, deal.Receiver.start seed d fresh
    ⦃ (Gives (Sends R.receiver) · (Receiver.start φ (bytes seed.val) (bytes d.val) (bytes fresh.val))) ⦄
  new : ∀ seed (d : Slice U8) (asks : Slice (alloc.vec.Vec U8)) fresh,
    Deal.Ends φ (bytes seed.val) (bytes d.val) (owned asks.val) (bytes fresh.val) →
    deal.Deal.new seed d asks fresh ⦃ (Gives R.dealer · (Deal.start φ (bytes seed.val) (bytes d.val) (owned asks.val) (bytes fresh.val))) ⦄
  drawn : ∀ x u (i : Usize), R.dealer x u → deal.Deal.drawn x i ⦃ (Gives R.digest · (u.drawn i.val)) ⦄
  finish : ∀ x u (v : alloc.vec.Vec deal.Drawn) l, R.dealer x u → List.Forall₂ R.digest v.val l → deal.Deal.finish x v
    ⦃ (Gives (fun r y => bytes r.kid.val = y.1 ∧ Same r.record y.2.1 ∧ owned r.parcels.val = y.2.2) · (u.finish φ l)) ⦄
  take : ∀ x u (b : Slice U8) host, R.receiver x u →
    deal.Receiver.take x b host ⦃ (Takes x u.i · (u.take φ (bytes b.val) (bytes host.val))) ⦄
  reason : ∀ x e, deal.NotTaken.why (.Stays x e) = ok e ∧ deal.NotTaken.why (.Ended e) = ok e
end
/-- The deal, for the dealer and for a party. -/
def Deals : Prop := ∀ [rime_earned.Ext] φ, Computes φ → ∃ R, DealClaims φ R
end Refine.RimeEarned.Groups
