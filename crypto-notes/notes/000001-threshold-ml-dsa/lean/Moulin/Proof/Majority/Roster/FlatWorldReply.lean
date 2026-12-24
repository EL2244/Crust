import Moulin.Proof.Majority.Roster.FlatPlanBase
import Moulin.Proof.Majority.Roster.FlatPlanWorld
noncomputable section
namespace Moulin.Engine.Maj.Sides
open Classical Finset Function
open _root_.Common (ofCoins fixed)
open MoulinUnaided.Whole.Marking (Couples)
variable {G : Setup} {F : Face G} {α β γ β' γ' : Type}

inductive Twin (R : β → γ → Prop) : Mid F β → Mid F γ → Prop
  | ret {a b} : R a b → Twin R (.ret a) (.ret b)
  | coin {n k k'} : (∀ i, Twin R (k i) (k' i)) → Twin R (.coin n k) (.coin n k')
  | draw {e l k k'} : (∀ i, Twin R (k i) (k' i)) → Twin R (.ask (.draw e l) k) (.ask (.draw e l) k')
theorem Twin.bind {R : β → γ → Prop} {R' : β' → γ' → Prop} {p : Mid F β} {q k k'} (h : Twin R p q)
    (hk : ∀ a b, R a b → Twin R' (k a) (k' b)) : Twin R' (p >>= k) (q >>= k') := by
  induction h with
  | ret r => exact hk _ _ r
  | coin _ ih => exact .coin ih
  | draw _ ih => exact .draw ih
theorem Twin.couples {R : β → γ → Prop} {p : Mid F β} {q} (h : Twin R p q) (K : After F α) (O z z') :
    Couples (mid K O p z) (mid K O q z') fun o o' => R o.1 o'.1 ∧ o.2 = z ∧ o'.2 = z' := by
  induction h with
  | ret r => exact .pure ⟨r, rfl, rfl⟩
  | coin _ ih => exact (Couples.same _).bind fun i _ e => e ▸ ih i
  | draw _ ih => exact (Couples.same _).bind fun i _ e => e ▸ ih i

end Moulin.Engine.Maj.Sides
