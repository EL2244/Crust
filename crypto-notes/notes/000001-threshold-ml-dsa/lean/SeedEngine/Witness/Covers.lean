import SeedEngine.Proof.Covers
/-! Covers at work: the premises can be met among 25 preparers, a complete place shows its slots, and without an honest anchor
messages show more. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Proof

section General
variable {H R σ : Type} [Fintype H] [CommRing R] [Fintype R] [Fintype σ] (S : Covering H R σ)

/-- The listed preparers send at `p` under the label `g`, and the program writes their messages into `m`. -/
def collect (p : S.Place) (g : S.Label) : List H → (H → R) → Prog S.Send (fun _ => Option R) (H → R)
  | [], m => .ret m
  | j :: l, m => .ask ⟨p, j, g⟩ fun x => collect p g l (update m j (x.getD 0))

/-- On fixed keys, honest preparers that have not sent give their points plus covers. -/
theorem collect_real (P : S.Place → S.Label → H → R) (p g) (w : Cover.Table S) (l : List H) (nd : l.Nodup) (m : H → R) (s : S.Log)
    (h : ∀ j ∈ l, j ∉ S.corrupt ∧ s p j = none) :
    (lawWith (S.real P).answer (collect S p g l m) (w, s)).map Prod.fst =
      .pure fun j => if j ∈ l then Cover.msg P w p g j else m j := by
  induction l generalizing m s with
  | nil => simp [collect, lawWith, PMF.pure_map]
  | cons j l ih =>
    have o : s.Open ⟨p, j, g⟩ := h j (by simp)
    have ne (k : H) (hk : k ∈ l) : k ≠ j := fun e => (List.nodup_cons.1 nd).1 (e ▸ hk)
    rw [collect]
    erw [Hidden.ask_eq (Cover.real_answer P)]
    rw [Cover.ans, if_pos o]
    refine (ih nd.of_cons _ _ fun k hk => ⟨(h k (by simp [hk])).1, ?_⟩).trans (congrArg _ (funext fun k => ?_))
    · simpa [Covering.Log.note, ne k hk] using (h k (by simp [hk])).2
    · by_cases e : k = j
      · subst e; simp
      · simp [e]

/-- If no hidden key crosses a group `G` of honest preparers, the covers of the group cancel on the slots. -/
theorem group_shows (hc : ∀ B ∈ S.family, #B = Fintype.card σ + 1) (P : S.Place → S.Label → H → R) (p g) (G : Finset H)
    (hG : Disjoint G S.corrupt) (cross : ∀ B ∈ S.family, Disjoint B S.corrupt → B ⊆ G ∨ Disjoint B G) (y : H → R) :
    ((S.real P).law (collect S p g G.toList y)).map (S.slots.decode univ) =
      .pure (S.slots.decode univ fun j => if j ∈ G then P p g j else y j) := by
  refine (congrArg (PMF.map _) (Hidden.law_table fun w => collect_real S P p g w _ (nodup_toList _) y _ fun j hj =>
    ⟨disjoint_left.1 hG (mem_toList.1 hj), rfl⟩)).trans ?_
  refine (PMF.map_comp ..).trans (Eq.trans (congrArg (PMF.map · _) (funext fun w => ?_)) (PMF.map_const _ _))
  have e : (fun j => if j ∈ G.toList then Cover.msg P w p g j else y j) = fun j => (if j ∈ G then P p g j else y j) +
      ∑ B ∈ Cover.hidden S, w p g B * (if j ∈ G then S.slots.word univ B j else 0) := funext fun j => by
    by_cases a : j ∈ G <;> simp [a, Cover.msg, Cover.cover_eq]
  rw [comp_apply, e, Cover.decode_add, Cover.decode_sum _ _ _ fun B hB => ?_, add_zero, const_apply]
  obtain ⟨a, b⟩ := mem_filter.1 hB
  rcases cross B a b with c | c
  · refine (Cover.decode_congr _ fun j hj => ?_).trans (Cover.decode_word S.slots (subset_univ B) (hc B a))
    split_ifs with k
    exacts [rfl, (Cover.word_zero _ hj fun e => k (c e)).symm]
  · refine (Cover.decode_congr (m' := 0) _ fun j hj => ?_).trans (funext fun _ => by simp [Slots.decode])
    split_ifs with k
    exacts [Cover.word_zero _ hj (disjoint_right.1 c k), rfl]

/-- **A complete packed place shows its slots.** If all honest preparers send under one label, their messages and the points of
the corrupt preparers decode to the slots of the polynomial. -/
theorem complete_shows_slots {f : ℕ} (ok : S.Ok f) (P : S.Place → S.Label → H → R) (p : S.Place) (g : S.Label) :
    ((S.real P).law (collect S p g S.corruptᶜ.toList fun l => if l ∈ S.corrupt then P p g l else 0)).map (S.slots.decode univ) =
      .pure (S.slots.decode univ (P p g)) := by
  rw [group_shows S ok.2.2.2.2.1 P p g _ disjoint_compl_left fun B _ b => .inl (subset_compl_iff_disjoint_right.2 b)]
  congr 2; funext j
  by_cases a : j ∈ S.corrupt <;> simp [a]

/-- The premises on covers, where the anchor need not be honest, but each honest preparer holds a hidden key. -/
def NearlyOk (f : ℕ) : Prop := #S.corrupt ≤ f ∧ 1 ≤ Fintype.card σ ∧ 2 * f + Fintype.card σ ≤ Fintype.card H ∧
  Fintype.card σ ≤ f + 1 ∧ (∀ B ∈ S.family, #B = Fintype.card σ + 1) ∧
  (∃ O : Finset H, #O = Fintype.card σ ∧ ∀ j ∉ O, insert j O ∈ S.family) ∧
  ∀ j ∉ S.corrupt, ∃ B ∈ S.family, j ∈ B ∧ Disjoint B S.corrupt
end General

/-! ## Nine slots among 25 preparers -/

/-- The field of 256 elements is finite. -/
instance wideFintype : Fintype (GaloisField 2 8) := Fintype.ofFinite _

/-- Distinct elements of the field of 256 elements, for 25 points and nine slots. -/
def wideNode : Fin 25 ⊕ Fin 9 ↪ GaloisField 2 8 := (Embedding.nonempty_of_card_le (by
  rw [← Nat.card_eq_fintype_card (α := GaloisField 2 8), GaloisField.card 2 8 (by norm_num)]; simp)).some

/-- Their differences are units. -/
theorem wideNode_apart {a b : Fin 25 ⊕ Fin 9} (h : a ≠ b) : IsUnit (wideNode a - wideNode b) :=
  (sub_ne_zero.2 (wideNode.injective.ne h)).isUnit

/-- An anchor: nine preparers inside the group of the first 12 or the group of the last 13. -/
def WideAnchor (O : Finset (Fin 25)) : Prop := #O = 9 ∧ (O ⊆ Iio 12 ∨ O ⊆ Ici 12)

/-- 25 preparers and nine slots, with a key for each anchor and one more preparer. -/
def wideCover (C : Finset (Fin 25)) : Covering (Fin 25) (GaloisField 2 8) (Fin 9) where
  Place := Fin 2
  Label := Bool
  pts := ⟨fun j => wideNode (.inl j), fun _ _ h => wideNode_apart (by simpa)⟩
  slots := ⟨fun s => wideNode (.inr s), fun _ _ => wideNode_apart (by simp), fun _ _ h => wideNode_apart (by simpa)⟩
  corrupt := C
  family := {B | ∃ O, WideAnchor O ∧ ∃ j ∉ O, insert j O = B}

/-- **The premises can be met.** One family of keys serves each set of at most eight corrupt preparers among 25, with nine slots
in the field of 256 elements. -/
theorem wide_ok (C : Finset (Fin 25)) (h : #C ≤ 8) : (wideCover C).Ok 8 := by
  refine ⟨h, by simp, by simp, by simp, fun B hB => ?_, ?_⟩
  · obtain ⟨O, hO, j, hj, rfl⟩ := (mem_filter.1 hB).2
    rw [card_insert_of_notMem hj, hO.1, Fintype.card_fin]
  have key (G : Finset (Fin 25)) (hG : G = Iio 12 ∨ G = Ici 12) (c : 9 ≤ #(G \ C)) :
      ∃ O : Finset (Fin 25), #O = Fintype.card (Fin 9) ∧ Disjoint O C ∧ ∀ j ∉ O, insert j O ∈ (wideCover C).family := by
    obtain ⟨O, a, b⟩ := exists_subset_card_eq c
    refine ⟨O, by simp [b], disjoint_of_subset_left a sdiff_disjoint, fun j hj => mem_filter.2 ⟨mem_univ _, O, ⟨b, ?_⟩, j, hj, rfl⟩⟩
    rcases hG with rfl | rfl
    exacts [.inl (a.trans sdiff_subset), .inr (a.trans sdiff_subset)]
  have u : (Iio 12 \ C) ∪ (Ici 12 \ C) = Cᶜ := by ext j; simp [← or_and_right, lt_or_ge]
  have a := card_union_le (Iio 12 \ C) (Ici 12 \ C)
  have b := card_add_card_compl C
  rw [u] at a
  rw [Fintype.card_fin] at b
  by_cases c : 9 ≤ #(Iio 12 \ C)
  · convert key _ (.inl rfl) c; rfl
  · convert key _ (.inr rfl) (by omega); rfl

/-! ## No honest anchor -/

/-- Five preparers with points modulo 49 and one slot. Preparer 4 is corrupt and is the only anchor. The honest ones have keys in
the pairs `{0, 1}` and `{2, 3}`. -/
def splitCover : Covering (Fin 5) (ZMod 49) Unit where
  Place := Unit
  Label := Unit
  pts := ⟨fun j => j.val + 1, fun j l h => isUnit_iff_exists_inv.2 (by revert j l; decide)⟩
  slots := ⟨fun _ => 0, fun _ j => isUnit_iff_exists_inv.2 (by revert j; decide), fun _ _ h => absurd rfl h⟩
  corrupt := {4}
  family := {{0, 1}, {2, 3}, {0, 4}, {1, 4}, {2, 4}, {3, 4}}

/-- This family meets all premises but that of an honest anchor. -/
theorem split_nearlyOk : NearlyOk splitCover 1 := by
  refine ⟨by simp [splitCover], by simp, by simp, by simp, by simp [splitCover], ⟨{4}, by simp, fun j hj => ?_⟩, fun j hj => ?_⟩
  · convert (by decide : ∀ j ∉ ({4} : Finset (Fin 5)), insert j {4} ∈ splitCover.family) j hj
  · fin_cases j <;> simp_all [splitCover]

/-- **Without an honest anchor, messages show more than the slots.** Two of the first three messages under a label, which should be
uniform, show a weighted sum of the points of their senders. -/
theorem split_shows (P : Unit → Unit → Fin 5 → ZMod 49) :
    ((splitCover.real P).law (collect splitCover () () ({0, 1} : Finset (Fin 5)).toList 0)).map (splitCover.slots.decode univ) =
      .pure fun s => splitCover.pts.weight (splitCover.slots.a s) univ 0 * P () () 0 +
        splitCover.pts.weight (splitCover.slots.a s) univ 1 * P () () 1 := by
  have := group_shows splitCover split_nearlyOk.2.2.2.2.1 P () () {0, 1} (by simp [splitCover]) (by simp [splitCover]) 0
  convert this using 2
  funext s
  simp [Slots.decode, Fin.sum_univ_five]

/-- So the claim on covers fails if the anchor need not be honest. -/
theorem anchor_needed : ¬ ∀ (H R σ : Type) [Fintype H] [CommRing R] [Fintype R] [Fintype σ] (S : Covering H R σ) (f : ℕ),
    NearlyOk S f → ∀ (P : S.Place → S.Label → H → R) (α : Type) (A : Prog S.Send (fun _ => Option R) α),
    (S.real P).law A = (S.ideal (fun p g => S.slots.decode univ (P p g)) fun p g l => P p g l).law A := fun h => by
  let z := splitCover.slots.word univ {1, 2}
  have same (A : Prog splitCover.Send (fun _ => Option (ZMod 49)) (Fin 5 → ZMod 49)) :
      (splitCover.real fun _ _ => z).law A = (splitCover.real fun _ _ => 0).law A := by
    rw [h _ _ _ splitCover 1 split_nearlyOk, h _ _ _ splitCover 1 split_nearlyOk]
    congr 2 <;> funext _ _
    · exact (Cover.decode_word _ (subset_univ _) (by simp)).trans (funext fun _ => by simp [Slots.decode])
    · funext ⟨l, hl⟩
      obtain rfl : l = 4 := mem_singleton.1 hl
      exact Cover.word_zero _ (mem_univ _) (by simp)
  have a := congrArg PMF.support (((split_shows fun _ _ => z).symm.trans (congrArg _ (same _))).trans (split_shows _))
  have z0 : z 0 = 0 := Cover.word_zero _ (mem_univ _) (by simp)
  have w1 : IsUnit (splitCover.pts.weight 0 univ 1) := IsUnit.prod_iff.2 fun l hl =>
    (splitCover.slots.slot () l).mul (splitCover.pts.apart _ _ fun e => by simp [← e] at hl).ringInverse
  simp only [PMF.support_pure, Set.singleton_eq_singleton_iff, z0, Pi.zero_apply, mul_zero, zero_add] at a
  have : Nontrivial (ZMod 49) := ZMod.nontrivial_iff.2 (by norm_num)
  exact (w1.mul (Cover.word_unit splitCover.slots (B := {1, 2}) (by simp))).ne_zero (congrFun a ())

/-! ## Too many slots -/

/-- Five preparers with one corrupt and three slots modulo 11, with a key for each set of four. -/
def crowded : Covering (Fin 5) (ZMod 11) (Fin 3) where
  Place := Unit
  Label := Bool
  pts := ⟨fun j => j.val, fun j l h => isUnit_iff_exists_inv.2 (by revert j l; decide)⟩
  slots := ⟨fun s => s.val + 5, fun s j => isUnit_iff_exists_inv.2 (by revert s j; decide),
    fun s t h => isUnit_iff_exists_inv.2 (by revert s t; decide)⟩
  corrupt := {4}
  family := {B | #B = 4}

/-- **The bound `κ ≤ f + 1` is needed for one label at most.** At `f = 1` and `κ = 3` among five preparers all other premises hold, and
two disjoint pairs of honest preparers both exceed `n_h - κ = 1`. -/
theorem slot_bound_needed : (#crowded.corrupt ≤ 1 ∧ 1 ≤ Fintype.card (Fin 3) ∧ 2 * 1 + Fintype.card (Fin 3) ≤ Fintype.card (Fin 5) ∧
    (∀ B ∈ crowded.family, #B = Fintype.card (Fin 3) + 1) ∧
    ∃ O, #O = Fintype.card (Fin 3) ∧ Disjoint O crowded.corrupt ∧ ∀ j ∉ O, insert j O ∈ crowded.family) ∧
    ∃ A B : Finset (Fin 5), Disjoint A B ∧ Disjoint A crowded.corrupt ∧ Disjoint B crowded.corrupt ∧
      #crowded.corruptᶜ - Fintype.card (Fin 3) < #A ∧ #crowded.corruptᶜ - Fintype.card (Fin 3) < #B :=
  ⟨⟨by decide, by decide, by decide, by decide, {0, 1, 2}, by decide, by decide, by decide⟩, {0, 1}, {2, 3}, by decide⟩

end SeedEngine.Witness
