import Common.Laws
import MoulinUnaided.Whole.Pairwise.Prf
open Common Common.Coin
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.Pads
open Classical Finset Function
open scoped ENNReal
variable {α β γ α' β' σ Q : Type} {R : Q → Type}

def Makes (ok : Q → Prop) : Coin.Prog Q R α → Prop
  | .ret _ => True
  | .coin _ k => ∀ i, Makes ok (k i)
  | .ask x k => ok x ∧ ∀ r, Makes ok (k r)
section
variable {ok : Q → Prop}
theorem Makes.bind {p : Coin.Prog Q R α} {k : α → Coin.Prog Q R β} (hp : Makes ok p) (hk : ∀ a, Makes ok (k a)) : Makes ok (p >>= k) := by
  induction p with
  | ret a => exact hk a
  | coin n f ih => exact fun i => ih i (hp i)
  | ask x f ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Makes.map (k : α → β) {p : Coin.Prog Q R α} (hp : Makes ok p) : Makes ok (k <$> p) := hp.bind fun _ => trivial
theorem Makes.call {x : Q} (h : ok x) : Makes ok (Coin.call x : Coin.Prog Q R _) := ⟨h, fun _ => trivial⟩
theorem Makes.ite {c : Prop} [Decidable c] {p p' : Coin.Prog Q R α} (h : Makes ok p) (h' : Makes ok p') :
    Makes ok (if c then p else p') := by split_ifs <;> assumption
theorem Makes.each {n : ℕ} {p : Fin n → Coin.Prog Q R α} (h : ∀ i, Makes ok (p i)) : Makes ok (Common.each n p) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem Makes.family {ι : Type} [Fintype ι] {p : ι → Coin.Prog Q R α} (h : ∀ i, Makes ok (p i)) : Makes ok (Moulin.Engine.family p) :=
  (Makes.each fun _ => h _).map _
theorem Makes.allM {ι : Type} {p : ι → Coin.Prog Q R Bool} (h : ∀ i, Makes ok (p i)) (l : List ι) : Makes ok (l.allM p) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.allM]; exact (h i).bind fun b => by cases b; exacts [trivial, ih]
end

end MoulinUnaided.Whole.Pairwise.Pads
