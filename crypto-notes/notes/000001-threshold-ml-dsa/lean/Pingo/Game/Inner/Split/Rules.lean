import Pingo.Game.Inner.Split.Home

/-! # Pingo: what the rules and the values from tapes read -/
noncomputable section
namespace Pingo.Game.Splitting
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {T T' : Tapes Γ} {L : Layout Γ} {l : Ledger Γ}

/-- The tapes agree on groups with a corrupt member. -/
def Meets (C : Finset (Party Γ)) (T T' : Tapes Γ) : Prop := ∀ G c, ¬ Disjoint G C → T G c = T' G c
/-- The tapes agree on the cells whose names have the layout `L`. -/
def Agree (l : Ledger Γ) (L : Layout Γ) (T T' : Tapes Γ) : Prop := ∀ G c, home l c = some L → T G c = T' G c

namespace Meets
variable (m : Meets C T T')
include m
theorem without {Y : Type} [Zero Y] {p : Place Γ} (hp : L.S p ∈ C) (c : Cell Γ) (φ : c.Ans → Y) :
    (without p fun U => φ (cellsAt T L c U)) = without p fun U => φ (cellsAt T' L c U) := by
  funext U; unfold Pingo.without; split_ifs with h
  · rfl
  · refine congrArg φ (m _ _ fun d => ?_)
    exact disjoint_left.1 d (mem_map_of_mem L.S.toEmbedding (mem_compl.2 h)) hp
theorem values {x : Item Γ} (hp : L.S x.p ∈ C) : x.values T L = x.values T' L := by
  have e (y : Masked Γ) : Pingo.without x.p (piecesAt T L y) = Pingo.without x.p (piecesAt T' L y) :=
    m.without hp (.piece y) fun v => Masks.read (y.size + 43) (Masks.fill v) 0
  have e' pid b k n : (Pingo.without x.p fun U => (((bitsAt T L pid b k x.p n U).toNat : ℕ) : ℤ)) =
      Pingo.without x.p fun U => (((bitsAt T' L pid b k x.p n U).toNat : ℕ) : ℤ) :=
    m.without hp (.bit pid b k x.p n) fun v => ((v.toNat : ℕ) : ℤ)
  simp only [Item.values, Relation.values, masks, Shared.map, masksAt, e, e']
theorem delta {x : Item Γ} (hp : L.S x.p ∈ C) : x.delta T L = x.delta T' L := by
  have e n : Pingo.without x.p (foldsAt T L x.name n) = Pingo.without x.p (foldsAt T' L x.name n) := m.without hp (.elem _) id
  simp only [Item.delta, Item.check, m.values hp, e]
theorem clears (s : Scene Γ) : s.Clears T L C ↔ s.Clears T' L C := by
  unfold Scene.Clears
  rw [sum_congr rfl fun p hp => by rw [m.delta (mem_filter.1 hp).2]]
theorem releasable (pick pid b) (s : Scene Γ) : l.Releasable C T pick pid b L s ↔ l.Releasable C T' pick pid b L s := by
  unfold Ledger.Releasable
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ =>
    forall_congr' fun p => forall_congr' fun hp => ?_
  rw [m.values hp]
/-- The rules read the tapes of groups with a corrupt member only. -/
theorem allows (pick) (x : Inner Γ) : l.Allows C T pick x ↔ l.Allows C T' pick x := by
  cases x
  case part vw j p => simp only [Ledger.Allows, m.clears, m.releasable]
  all_goals rfl
end Meets

namespace Agree
variable (u : Agree l L T T')
include u
theorem cells {c} (h : home l c = some L) : cellsAt T L c = cellsAt T' L c := funext fun _ => u _ _ h
theorem pairs {c} (h : home l c = some L) : pairAt T L c = pairAt T' L c := funext₂ fun _ _ => u _ _ h
theorem pieces {x} (h : home l (.piece x) = some L) : piecesAt T L x = piecesAt T' L x := by
  funext U; unfold piecesAt; rw [u.cells h]
theorem bits {pid} (h : l.layout pid = some L) (b k p) : bitsAt T L pid b k p = bitsAt T' L pid b k p :=
  funext fun _ => u.cells h
variable {ct y} (h : l.place ct = some y) (e : y.2.2 = L)
include h e
theorem masks {n : Name Γ} (h1 : n.pid = y.1) (h2 : n.ct = ct) (p) : masksAt T L n p = masksAt T' L n p := by
  have a : l.layout n.pid = some L := by rw [h1, ← e]; exact layout_of_place h
  have b : (l.place n.ct).map (·.2.2) = some L := by rw [h2, h, ← e]; rfl
  have e1 q t := u.pieces (x := .kappa n.pid q n.i t) a
  have e2 t := u.pieces (x := .leaf n.pid n.b n.i t) a
  have e3 t := u.pieces (x := .later n.ct n.k n.i t) b
  simp only [masksAt, u.bits a, e1, e2, e3]
theorem folds (k i n) : cellsAt T L (.elem (.fold ct k i n)) = cellsAt T' L (.elem (.fold ct k i n)) :=
  u.cells (show (l.place ct).map (·.2.2) = some L by rw [h, ← e]; rfl)
theorem foldMask (k j) : foldMask T L ct k j = foldMask T' L ct k j := by
  funext n; unfold Game.foldMask; rw [u.folds h e]
theorem pointAt {x : Item Γ} (h1 : x.name.pid = y.1) (h2 : x.name.ct = ct) : x.pointAt T L = x.pointAt T' L := by
  subst h2; funext j; simp only [Item.pointAt, Item.check, foldsAt, u.folds h e, u.masks h e h1 rfl]
end Agree
end Pingo.Game.Splitting
