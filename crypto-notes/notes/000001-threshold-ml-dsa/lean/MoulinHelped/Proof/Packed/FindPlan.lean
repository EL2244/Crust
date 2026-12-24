import MoulinHelped.Model.Coordinator
import MoulinHelped.Proof.Packed.Plan
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G) (γ : ℕ → Broadcast G) (o : Party G → PartyState G)

def said (n : ℕ) (j : Party G) : Message G := (sentAt t γ j n).body (o j)
def past : RoundLog G := { rounds := [1, 2, 3].map fun n => (said t γ o n, { broadcast := γ n }) }
def due (n : ℕ) (b : Bool) (j : Party G) : Vals := (past t γ o).gives t n (said t γ o n) b j
structure TrueUpTo (N : ℕ) : Prop where
  keys : ∀ i ∈ t.parties, ∀ j ∈ t.parties, i ≠ j → (o i).streams j = ((o j).streams i).swap
  handed : ∀ n, 2 ≤ n → n ≤ N → ∀ b, ∀ j ∈ dealtTo t b, ∀ x < gives t b n,
    ((o j).received b j (place t b n + x)).1 = (due t γ o n b j x).1
  handedQ : ∀ j ∈ dealtTo t true, ∀ x < (count t true).2, ((o j).received true j x).2 = (due t γ o 2 true j x).2
  sums : ∀ n, 2 ≤ n → n ≤ N → (γ n).sum = ∑ j ∈ t.parties, (said t γ o n j).sum ∧ ∀ j ∈ t.parties, (γ n).list j = (said t γ o n j).entry j
  audited : 3 ≤ N → Test t γ 3
  clear : 11 ≤ N → ∀ x < t.slots * openedIn t 11, ((γ 11).word x).1 = ((past t γ o).clear t (said t γ o 11) x).1
def pointsOf (b : Bool) (j : Party G) : Vals := points t j (o j) b
def Unlucky (V : Dealt) : Prop := (∃ g < roots t, ∃ s < t.slots, V false (t.slots * (rest t false + g) + s) = 0) ∨ ch t V true 8 = 0 ∨
  ∃ e ∈ Icc 1 (plan t).k2, ch t V true 24 = (e : Check.Kp)
def TrueFit : Prop := Each fun G t => ∀ γ (o : Party G → PartyState G) N, 2 ≤ N → TrueUpTo t γ o N → ∀ b, ∃ c, ∀ j ∈ dealtTo t b,
  cut (place t b (min N 10 + 1), (count t b).2) (pointsOf t o b j) = curve (degree t b) c (G.point j)
def TrueRun : Prop := Each fun G t => ∀ γ (o : Party G → PartyState G) N, 2 ≤ N → TrueUpTo t γ o N → ¬ Unlucky t (values t (pointsOf t o)) →
  (past t γ o).SquaresOk t (said t γ o 3) ∧ Goes t γ (min N 17) ∧
    (11 ≤ N → Met t (values t (pointsOf t o)) (checked t γ) (spent t γ))
def ReadsAlike : Prop := ∀ (G : Setup) (t : Task G) (h h' : RoundLog G) (n : ℕ) (b b' : Party G → Message G), 2 ≤ n →
  (3 ≤ n → ∀ i ∈ t.parties, h.rounds[1]?.elim 0 (fun y => (y.1 i).toCoordinator) = h'.rounds[1]?.elim 0 fun y => (y.1 i).toCoordinator) →
  (4 ≤ n → h.rounds[2]?.elim ({} : Broadcast G) (·.2.broadcast) = h'.rounds[2]?.elim {} (·.2.broadcast)) →
  (∀ i ∈ t.parties, (b i).covered = (b' i).covered ∧ (b i).deal = (b' i).deal) →
  (3 ≤ n → h.read t n b = h'.read t n b') ∧ h.gives t n b = h'.gives t n b'
end MoulinHelped.Packed
