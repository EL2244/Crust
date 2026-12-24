import MoulinHelped.Model.Selection
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup}

structure Selector.Inv (ρ : ℕ) (L : Finset (Party G)) (p : Selector G) : Prop where
  named : ∀ i ∈ p.blamed, i ∈ L ∧ i ∈ G.members ρ
  nodup : p.blamed.Nodup
  pairs : ∀ e ∈ p.disputes, #e = 2 ∧ e ⊆ G.members ρ ∧ ¬ Disjoint e L
  pairsNodup : p.disputes.Nodup
  matched : ∀ e ∈ p.matched, e ∈ p.disputes
  apart : p.matched.Pairwise Disjoint

def Picked (ρ : ℕ) (p : Selector G) (S : List (Party G)) : Prop :=
  S.Nodup ∧ (∀ i ∈ S, i ∈ G.members ρ ∧ i ∉ p.blamed) ∧ ∀ e ∈ p.disputes, ¬ e ⊆ S.toFinset

def PickInv : Prop := ∀ (G : Setup) ρ (L : Finset (Party G)) (p : Selector G) (z : Search G), p.Inv ρ L →
  (p.pick ρ z).1.Inv ρ L ∧ (∀ S ∈ (p.pick ρ z).2, Picked ρ (p.pick ρ z).1 S) ∧ (p.pick ρ z).1.blamed = p.blamed ∧
    (p.pick ρ z).1.disputes = p.disputes
def NoteInv : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) (p : Selector G) S (y : Finding G), G.Ok → #(L ∩ G.members ρ) ≤ G.f ρ →
  p.Inv ρ L → Picked ρ p S → y.Sound ρ L K S → (Selector.note ρ p S y).Inv ρ L

variable (ρ : ℕ)
def potential (ρ : ℕ) (L : Finset (Party G)) (p : Selector G) : ℕ :=
  ∑ i ∈ L ∩ G.members ρ, if i ∈ p.blamed then G.f ρ + 1 else p.disputes.countP (i ∈ ·)
def Selector.Few (ρ : ℕ) (p : Selector G) : Prop := ∀ i, i ∉ p.blamed → p.disputes.countP (i ∈ ·) ≤ G.f ρ

def FailSeats (z : Search G) (p : Selector G) (S : List (Party G)) (y : Finding G) : Prop :=
  (∃ W, (p.pick ρ z).2 = some W ∧ W <+: S) ∧ S <+: (p.pick ρ z).1.allowed ∧ (y.misfit.isSome → (p.pick ρ z).2 = some S)
def FailOn (z : Search G) (p : Selector G) (W S : List (Party G)) : Prop :=
  (p.pick ρ z).2 = some W ∧ W <+: S ∧ S <+: (p.pick ρ z).1.allowed
def Finding.TrueOn (L K : Finset (Party G)) (W S : List (Party G)) (y : Finding G) : Prop :=
  (∀ i ∈ y.blamed, i ∈ S ∧ i ∈ L) ∧ (∀ e ∈ y.disputes, #e = 2 ∧ e ⊆ S.toFinset ∧ ¬ Disjoint e L) ∧ (y.silent.Nodup ∧ ∀ i ∈ y.silent, i ∈ S ∧ i ∈ K) ∧
  (∀ x ∈ y.misfit, (fit G.point (W.toFinset \ L) (G.f ρ) x).isSome ∧ fit G.point W.toFinset (G.f ρ) x = none)
structure Selector.Held (ρ : ℕ) (K : Finset (Party G)) (p : Selector G) : Prop where
  queue : ∀ i ∈ p.queue, i ∈ K
  narrow : p.wide → p.suspects = []
  stuck : p.stuck = false
  few : p.Few ρ
def PickSome : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) (p : Selector G), G.Ok → (G.members ρ).Nonempty → L ⊆ K →
  K ⊆ G.members ρ → #L ≤ G.f ρ → #K + G.minBatch ρ ≤ #(G.members ρ) → p.Inv ρ L → p.Held ρ K → ∀ z : Search G,
  ∃ S, (p.pick ρ z).2 = some S ∧ ∀ i ∈ p.queue, i ∉ (p.pick ρ z).1.allowed
def WideNames : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) (p : Selector G) (z : Search G) W S (y : Finding G) (b : Bool), G.Ok →
  (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ → #L ≤ G.f ρ → #K + G.minBatch ρ ≤ #(G.members ρ) → p.Inv ρ L → p.Held ρ K → FailOn ρ z p W S →
  y.TrueOn ρ L K W S → (Selector.note ρ { (p.pick ρ z).1 with failed := b } W y).Held ρ K

def CountSmall : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) n p, G.Ok → (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ →
  #L ≤ G.f ρ → #K + G.minBatch ρ ≤ #(G.members ρ) → #K ≤ min (G.f ρ) (#(G.members ρ) - G.minBatch ρ) / 2 → History ρ L K n p → n ≤ #K
def CountLarge : Prop := ∀ (G : Setup) ρ (L K : Finset (Party G)) n p, G.Ok → (G.members ρ).Nonempty → L ⊆ K → K ⊆ G.members ρ →
  #L ≤ G.f ρ → #K + G.minBatch ρ ≤ #(G.members ρ) → min (G.f ρ) (#(G.members ρ) - G.minBatch ρ) / 2 < #K → History ρ L K n p →
  n ≤ maxFailures (G.f ρ) (#(G.members ρ) - G.minBatch ρ) #K
end MoulinHelped
