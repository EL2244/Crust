import Refine.Gyre.Proof.Defs
/-! # The model's side of work.rs: `together` and `bySums` round by round -/
noncomputable section
namespace Refine.Gyre
open Common
open _root_.Gyre _root_.Gyre.Circuit _root_.Gyre.Engine
variable {S α : Type} [CommRing S] [Algebra Fq S]

/-- The gates that a circuit adds to a joint round. -/
def partOf : Circ S α → List (S × S × S) | .ret _ => [] | .ask r _ => gatesOf r
def roundOf : Circ S α → Option (Round S) | .ret _ => none | .ask r _ => some r
/-- What is left of each circuit after the joint round is answered by `u`. -/
def fed (cs : List (Circ S α)) (u : List Fq) : List (Circ S α) :=
  cs.mapIdx fun i c => match c with
    | .ret a => .ret a
    | .ask r k => k ((u.drop ((cs.take i).flatMap partOf).length).take (gatesOf r).length)
/-- The new claims of a round of gates `g` answered by `u`. -/
def claimsOf (g : List (S × S × S)) (u : List Fq) : List (Claim S) :=
  g.mapIdx fun i x => (x.1, x.2.1, held (u.getD i 0) x.2.2)
def Asks (c : Circ S α) : Prop := ∃ r k, c = .ask r k

theorem together_ask (n : ℕ) (cs : List (Circ S α)) (h : ∃ c ∈ cs, Asks c) :
    together true (n + 1) cs = .ask ⟨cs.flatMap partOf, []⟩ fun o => together true n (fed cs o) := by
  have : ¬ ∀ c ∈ cs, c matches .ret _ := by
    obtain ⟨c, hc, r, k, rfl⟩ := h
    exact fun h' => by simpa using h' _ hc
  simp only [together]
  split
  · exact absurd ‹_› this
  · rfl
theorem together_ret (n : ℕ) (cs : List (Circ S α)) (h : ∀ c ∈ cs, ¬ Asks c) : together true n cs = .ret cs := by
  cases n with
  | zero => rfl
  | succ n =>
    have : ∀ c ∈ cs, c matches .ret _ := fun c hc => by
      cases c with
      | ret a => rfl
      | ask r k => exact absurd ⟨r, k, rfl⟩ (h _ hc)
    simp only [together]
    split
    · rfl
    · exact absurd this ‹_›
theorem bySums_ask {β : Type} (K : β → List (Claim S) → Plan S) (r : Round S) (k : List Fq → Circ S β) (cs : List (Claim S)) :
    bySums K (.ask r k) cs = .sum ((gatesOf r).map fun g => g.1 * g.2.1 - g.2.2)
      fun o => bySums K (k o) (cs ++ claimsOf (gatesOf r) o) := rfl
theorem bySums_ret {β : Type} (K : β → List (Claim S) → Plan S) (a : β) (cs : List (Claim S)) : bySums K (.ret a) cs = K a cs := rfl
theorem gatesOf_joint (l : List (S × S × S)) : gatesOf (⟨l, []⟩ : Round S) = l := by simp [gatesOf]
theorem partOf_length (c : Circ S α) : (partOf c).length = ((roundOf c).elim 0 fun r => r.gates.length + r.plain.length) := by
  cases c <;> simp [partOf, roundOf, gatesOf]
theorem claimsOf_append (g g' : List (S × S × S)) (u : List Fq) :
    claimsOf (g ++ g') u = claimsOf g u ++ claimsOf g' (u.drop g.length) := by
  simp only [claimsOf, List.mapIdx_append, List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 1; congr 1; funext i x; rw [Nat.add_comm]
end Refine.Gyre
