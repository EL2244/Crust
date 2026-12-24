import Pingo.Game.Inner.Ledger.Merge

/-! # Pingo: what reads known tapes alone

`Agree C T T'` says that two lists of tapes agree on the groups with a corrupt member. The rules, and all values of corrupt places,
are the same on both. `Alike L T T'` says that a pool with the layout `L` reads the same cells from both. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Coin Relation
variable {Γ : Family} {C : Finset (Party Γ)} {L : Layout Γ} {T T' T'' : Tapes Γ} {H H' : Hid Γ}

def Agree (C : Finset (Party Γ)) (T T' : Tapes Γ) : Prop := ∀ G, ¬ Disjoint G C → T G = T' G
theorem agree_merge : Agree C (merge C L T H) T := fun _ h => merge_known h
namespace Agree
theorem refl : Agree C T T := fun _ _ => rfl
theorem symm (h : Agree C T T') : Agree C T' T := fun G d => (h G d).symm
theorem trans (h : Agree C T T') (h' : Agree C T' T'') : Agree C T T'' := fun G d => (h G d).trans (h' G d)
variable (h : Agree C T T')
include h
theorem cells_known {U : Sets Γ.row.T Γ.row.f} (u : ¬ Hidden (Seeds.within L.S.toEmbedding C) U) (c : Cell Γ) :
    cellsAt T L c U = cellsAt T' L c U := congrFun (h _ (mt disjoint_group.1 u)) c
theorem pair {p q : Place Γ} (a : L.S p ∈ C ∨ L.S q ∈ C) (c : Cell Γ) : pairAt T L c p q = pairAt T' L c p q :=
  congrFun (h _ fun d => a.elim (disjoint_pair.1 d).1 (disjoint_pair.1 d).2) c
/-- The pads toward a set of corrupt places. -/
theorem pads_to {A : Finset (Place Γ)} (a : ∀ p ∈ A, L.S p ∈ C) (vw : Dig) (j : Place Γ) :
    Seeds.pads (Γ := Vec 5 Fq) A (pairAt T L (.mask vw)) j = Seeds.pads (Γ := Vec 5 Fq) A (pairAt T' L (.mask vw)) j :=
  pads_congr fun l hl => ⟨fun _ => h.pair (.inr (a l hl)) _, fun _ => h.pair (.inl (a l hl)) _⟩
variable {p : Place Γ} (a : L.S p ∈ C)
include a
theorem cells {U : Sets Γ.row.T Γ.row.f} (u : p ∉ U.1) (c : Cell Γ) : cellsAt T L c U = cellsAt T' L c U :=
  h.cells_known (not_hidden a u) c
theorem pieces {U : Sets Γ.row.T Γ.row.f} (u : p ∉ U.1) (x : Masked Γ) : piecesAt T L x U = piecesAt T' L x U := by
  rw [piecesAt, piecesAt, h.cells a u]
theorem without_pieces (x : Masked Γ) : without p (piecesAt T L x) = without p (piecesAt T' L x) :=
  Seeds.Proof.without_congr fun _ u => h.pieces a u x
theorem without_elem (x : Elem Γ) : without (R := F) p (cellsAt T L (.elem x)) = without (R := F) p (cellsAt T' L (.elem x)) :=
  Seeds.Proof.without_congr fun _ u => h.cells a u _
theorem point (x : Elem Γ) : Γ.places.point (cellsAt T L (.elem x)) p = Γ.places.point (cellsAt T' L (.elem x)) p :=
  Seeds.Proof.point_congr _ fun _ u => h.cells a u _
theorem point_without (i : Place Γ) (x : Elem Γ) :
    Γ.places.point (without i (cellsAt T L (.elem x))) p = Γ.places.point (without i (cellsAt T' L (.elem x))) p :=
  Seeds.Proof.point_congr _ fun _ u => by simp only [without, h.cells a u]
theorem key (vw : Dig) : keyAt T L vw p = keyAt T' L vw p := by rw [keyAt, keyAt, h.without_elem a]
theorem mask (pid : Dig) (b k : Serial) (q : Place Γ) : Coin.mask p (bitsAt T L pid b k q) = Coin.mask p (bitsAt T' L pid b k q) :=
  sum_congr rfl fun m _ => by
    rw [maskBit, maskBit, bitSum, bitSum, Seeds.Proof.without_congr fun U u => by rw [bitsAt, h.cells a u]]; rfl
theorem map_masks {R : Type} {φ : (Sets Γ.row.T Γ.row.f → ℤ) → R} (hφ : ∀ x y, (∀ U, p ∉ U.1 → x U = y U) → φ x = φ y)
    (n : Name Γ) (q : Place Γ) : (masksAt T L n q).map φ = (masksAt T' L n q).map φ :=
  Shared.ext (funext fun _ => hφ _ _ fun _ u => h.pieces a u _) (funext fun _ => hφ _ _ fun _ u => h.pieces a u _)
    (funext fun _ => hφ _ _ fun _ u => h.pieces a u _)
    (funext fun _ => hφ _ _ fun _ u => congrArg (fun b : Bool => (b.toNat : ℤ)) (h.cells a u (.bit ..)))
theorem masks (n : Name Γ) (q : Place Γ) : Relation.masks p (masksAt T L n q) = Relation.masks p (masksAt T' L n q) :=
  h.map_masks a (fun _ _ e => congrArg value (Seeds.Proof.without_congr e)) n q
theorem early (pid : Dig) (b : Serial) (x : Fixed) : early T L pid b p x = early T' L pid b p x := by
  simp only [Pingo.early, h.without_pieces a]
theorem pads_elem (x : Elem Γ) (A : Finset (Place Γ)) :
    Seeds.pads (Γ := F) A (pairAt T L (.elem x)) p = Seeds.pads (Γ := F) A (pairAt T' L (.elem x)) p :=
  pads_congr fun _ _ => ⟨fun _ => h.pair (.inl a) _, fun _ => h.pair (.inr a) _⟩
theorem pads_mask (vw : Dig) (A : Finset (Place Γ)) :
    Seeds.pads (Γ := Vec 5 Fq) A (pairAt T L (.mask vw)) p = Seeds.pads (Γ := Vec 5 Fq) A (pairAt T' L (.mask vw)) p :=
  pads_congr fun _ _ => ⟨fun _ => h.pair (.inl a) _, fun _ => h.pair (.inr a) _⟩
/-- The point of a corrupt place, of any proof. -/
theorem pointAt (x : Item Γ) : x.pointAt T L p = x.pointAt T' L p := by
  have e : Relation.points Γ.places x.p (masksAt T L x.name x.p) ⟨x.κ, x.π.leaf, x.π.later⟩ p =
      Relation.points Γ.places x.p (masksAt T' L x.name x.p) ⟨x.κ, x.π.leaf, x.π.later⟩ p := by
    rw [Relation.points, Relation.points, h.map_masks a (φ := fun q => Γ.places.point (without x.p fun U => (q U : F)) p)
      fun _ _ e => Seeds.Proof.point_congr _ fun U u => by simp only [without, e U u]]
  simp only [Item.pointAt, Item.check, e, foldsAt, h.point_without a]
theorem partAt (s : Scene Γ) (vw : Dig) (i : Place Γ) : s.partAt T L vw i p = s.partAt T' L vw i p := by
  simp only [Scene.partAt, Seeds.part, h.point_without a, h.point a, h.pads_elem a, h.pointAt a]
omit a
theorem values {x : Item Γ} (a : L.S x.p ∈ C) : x.values T L = x.values T' L := by
  simp only [Item.values, Relation.values, h.masks a]
theorem delta {x : Item Γ} (a : L.S x.p ∈ C) : x.delta T L = x.delta T' L := by
  simp only [Item.delta, Item.check, foldsAt, h.values a, h.without_elem a]
theorem pointAt_of_owner {x : Item Γ} (a : L.S x.p ∈ C) (j : Place Γ) : x.pointAt T L j = x.pointAt T' L j := by
  have e : Relation.points Γ.places x.p (masksAt T L x.name x.p) ⟨x.κ, x.π.leaf, x.π.later⟩ j =
      Relation.points Γ.places x.p (masksAt T' L x.name x.p) ⟨x.κ, x.π.leaf, x.π.later⟩ j := by
    rw [Relation.points, Relation.points, h.map_masks a (φ := fun q => Γ.places.point (without x.p fun U => (q U : F)) j)
      fun _ _ e => congrArg (Γ.places.point · j) (Seeds.Proof.without_congr fun U u => by rw [e U u])]
  simp only [Item.pointAt, Item.check, e, foldsAt, h.without_elem a]
theorem clears (s : Scene Γ) : s.Clears T L C ↔ s.Clears T' L C := by
  rw [Scene.Clears, Scene.Clears, sum_congr rfl fun q hq => by rw [h.delta (mem_filter.1 hq).2]]
theorem releasable (l : Ledger Γ) (pick) (pid : Dig) (b : Serial) (s : Scene Γ) :
    l.Releasable C T pick pid b L s ↔ l.Releasable C T' pick pid b L s :=
  and_congr_right' <| and_congr_right' <| and_congr_right' <| exists_congr fun _ => and_congr_right' <|
    forall_congr' fun _ => forall_congr' fun a => by rw [h.values a]
/-- The rules read the tapes of groups with a corrupt member only. -/
theorem allows (l : Ledger Γ) (pick) (x : Inner Γ) : l.Allows C T pick x ↔ l.Allows C T' pick x := by
  cases x
  case part => simp only [Ledger.Allows, h.clears, h.releasable]
  all_goals exact Iff.rfl
end Agree

def Alike (L : Layout Γ) (T T' : Tapes Γ) : Prop :=
  (∀ c, cellsAt T L c = cellsAt T' L c) ∧ ∀ c p q, p ≠ q → pairAt T L c p q = pairAt T' L c p q
/-- Merged tapes read only the known groups of the tapes below. -/
theorem Agree.alike (r : Lasting.OnLine Γ.row) (h : Agree C T T') (L : Layout Γ) (H : Hid Γ) : Alike L (merge C L T H) (merge C L T' H) := by
  refine ⟨fun c => funext fun U => ?_, fun c p q n => ?_⟩
  · rw [cellsAt_merge, cellsAt_merge]; split_ifs with u
    · rfl
    · exact h.cells_known u c
  · rw [pairAt_merge r, pairAt_merge r]; split_ifs with u
    · rfl
    · exact h.pair (by tauto) c
namespace Alike
theorem refl : Alike L T T := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
theorem symm (h : Alike L T T') : Alike L T' T := ⟨fun c => (h.1 c).symm, fun c p q n => (h.2 c p q n).symm⟩
variable (h : Alike L T T')
include h
theorem cells : cellsAt T L = cellsAt T' L := funext h.1
theorem pieces : piecesAt T L = piecesAt T' L := by funext x U; rw [piecesAt, piecesAt, h.1]
theorem bits : bitsAt T L = bitsAt T' L := by funext pid b k p m; rw [bitsAt, bitsAt, h.1]
theorem masks : masksAt T L = masksAt T' L := by funext n p; rw [masksAt, masksAt, h.pieces, h.bits]
theorem folds : foldsAt T L = foldsAt T' L := by funext n m; rw [foldsAt, foldsAt, h.1]
theorem key : keyAt T L = keyAt T' L := by funext vw i; rw [keyAt, keyAt, h.1]
theorem values (x : Item Γ) : x.values T L = x.values T' L := by rw [Item.values, Item.values, h.masks]
theorem check (x : Item Γ) : x.check T L = x.check T' L := by funext a b; simp only [Item.check, h.folds]
theorem delta (x : Item Γ) : x.delta T L = x.delta T' L := by rw [Item.delta, Item.delta, h.check, h.values]
theorem pointAt (x : Item Γ) : x.pointAt T L = x.pointAt T' L := by funext j; rw [Item.pointAt, Item.pointAt, h.check, h.masks]
theorem pads_elem (x : Elem Γ) (A : Finset (Place Γ)) (j : Place Γ) :
    Seeds.pads (Γ := F) A (pairAt T L (.elem x)) j = Seeds.pads (Γ := F) A (pairAt T' L (.elem x)) j :=
  pads_congr fun _ _ => ⟨fun l => h.2 _ _ _ l.ne, fun l => h.2 _ _ _ l.ne⟩
theorem pads_mask (vw : Dig) (A : Finset (Place Γ)) (j : Place Γ) :
    Seeds.pads (Γ := Vec 5 Fq) A (pairAt T L (.mask vw)) j = Seeds.pads (Γ := Vec 5 Fq) A (pairAt T' L (.mask vw)) j :=
  pads_congr fun _ _ => ⟨fun l => h.2 _ _ _ l.ne, fun l => h.2 _ _ _ l.ne⟩
theorem partAt (s : Scene Γ) (vw : Dig) (i l : Place Γ) : s.partAt T L vw i l = s.partAt T' L vw i l := by
  simp only [Scene.partAt, Seeds.part, h.1, h.pads_elem, h.pointAt]
theorem blank (C : Finset (Party Γ)) (j : Place Γ) (x : Masked Γ) : blank C T L j x = blank C T' L j x := by
  rw [Pingo.blank, Pingo.blank, h.pieces]
end Alike
end Pingo.Game
