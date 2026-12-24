import DevicePrivacy.LedgerRules.RelatedDocuments
import DevicePrivacy.LedgerRules.PartWireForms
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Packs in txid order that match as sets match as lists. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
variable {α β : Type} {S : Term → Term → Prop} {lt lt' : Term → Term → Bool} {P : Par}
theorem lr_permL {Q : α → β → Prop} {a b : List α} (p : a.Perm b) : ∀ {l}, LR Q a l → ∃ m, LR Q b m ∧ m.Perm l := by
  induction p with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons x _ i => intro l h; cases l with
    | nil => exact nomatch h.1
    | cons y l => exact let ⟨m, u, v⟩ := i (lr_cons.1 h).2; ⟨y :: m, lr_cons.2 ⟨(lr_cons.1 h).1, u⟩, v.cons y⟩
  | swap x y r => intro l h; match l, h with
    | [], h => exact nomatch h.1
    | [_], h => exact nomatch h.1
    | c :: d :: l, h => simp only [lr_cons] at h; exact ⟨d :: c :: l, lr_cons.2 ⟨h.2.1, lr_cons.2 ⟨h.1, h.2.2⟩⟩, .swap ..⟩
  | trans _ _ i j => exact fun h => let ⟨_, u, v⟩ := i h; let ⟨m, u', v'⟩ := j u; ⟨m, u', v'.trans v⟩
theorem unwireL {Q} {f : α → Doc Term} {g : β → Doc Term} {l l'} (h : PR Q ((Doc.bag (List.map f l)).wire lt) ((Doc.bag (List.map g l')).wire lt')) :
    ∃ m, LR (fun a b => PR Q ((f a).wire lt) ((g b).wire lt')) l m ∧ m.Perm l' := by
  have pl : ∀ {l l'}, PR Q (.list l) (.list l') ↔ LR (PR Q) l l' := fun {l l'} => by
    have := pr_dl (Q := Q) (f := id) (g := id) (l := l) (l' := l'); simpa [dl] using this
  simp only [Doc.bag, Doc.wire, wire_list, toList_list, pr_set, pl, List.map_map] at h
  obtain ⟨B, u, v⟩ := lr_permL (List.mergeSort_perm _ _) h
  obtain ⟨m, x, y⟩ := lr_permL (Q := fun d b => d = (g b).wire lt') (v.trans (List.mergeSort_perm _ _)).symm (l := l')
    ⟨by simp, fun k _ _ s t => Option.some.inj (s.symm.trans (by simp [t]))⟩
  refine ⟨m, ⟨by simpa using u.1.trans x.1, fun k a b s t => ?_⟩, y⟩
  obtain ⟨d, e, r⟩ := u.get (k := k) (a := (f a).wire lt) (by simp [s]); exact x.2 k d b e t ▸ r
theorem pr_kS {a b} : PR (C2 S) (kS (symOps lt) P a) (kS (symOps lt') P b) ↔ ER (C2 S) a b :=
  ⟨fun h => pr_ent.1 (pr_cons.1 h).2, fun h => .cons (.w h.hd.m) (pr_ent.2 h)⟩
theorem kS_inj {a b} (e : kS (symOps lt) P a = kS (symOps lt) P b) : a = b := (Laws.ent a b).1 (Doc.cons.inj e).2
/-- in txid order -/
def KSrt (lt : Term → Term → Bool) (P : Par) (k : Pack Term) : Prop :=
  k.Pairwise fun a b => (Doc.cmp lt (kS (symOps lt) P a) (kS (symOps lt) P b) != .gt) = true
theorem ksrt_sort (t : StrictTotal lt) (l) : KSrt lt P (Doc.sortOn lt (kS (symOps lt) P) l) := sort_sorted t _ l
theorem KSrt.lr (o : OrdPair lt lt' (C2 S)) {k m} (h : LR (ER (C2 S)) k m) (a : KSrt lt P k) : KSrt lt' P m := by
  unfold KSrt at a ⊢; rw [List.pairwise_iff_getElem] at a ⊢
  intro i j x y l
  rw [← cmp_pr o (pr_kS.2 (h.2 i _ _ (List.getElem?_eq_getElem (h.1 ▸ x)) (List.getElem?_eq_getElem x)))
    (pr_kS.2 (h.2 j _ _ (List.getElem?_eq_getElem (h.1 ▸ y)) (List.getElem?_eq_getElem y)))]
  exact a i j _ _ l
theorem KSrt.eq (t : StrictTotal lt) {k m} (a : KSrt lt P k) (b : KSrt lt P m) (p : k.Perm m) : k = m := by
  have := sort_perm_eq t (f := kS (symOps lt) P) (fun _ _ => kS_inj) p
  rwa [Doc.sortOn, Doc.sortOn, List.mergeSort_of_pairwise a, List.mergeSort_of_pairwise b] at this
theorem KSrt.pr (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S)) {k k'} (a : KSrt lt P k) (b : KSrt lt' P k')
    (h : PR (C2 S) ((dPack k).wire lt) ((dPack k').wire lt')) : PR (C2 S) (dPack k) (dPack k') := by
  obtain ⟨m, u, v⟩ := unwireL h
  have u : LR (ER (C2 S)) k m := u.mono fun a _ b _ e => pr_ent.1 ((flat_dEnt a).wire (lt := lt) ▸ (flat_dEnt b).wire (lt := lt') ▸ e)
  exact (a.lr o u).eq t b v ▸ pr_pack.2 u
/-- sorting related lists gives related lists -/
theorem sort_lr (t0 : StrictTotal lt) (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S)) {k k'} (h : LR (ER (C2 S)) k k') :
    LR (ER (C2 S)) (Doc.sortOn lt (kS (symOps lt) P) k) (Doc.sortOn lt' (kS (symOps lt') P) k') := by
  obtain ⟨m, u, v⟩ := lr_permL (List.mergeSort_perm k _).symm h
  exact ((ksrt_sort t0 k).lr o u).eq t (ksrt_sort t k') (v.trans (List.mergeSort_perm k' _).symm) ▸ u
end DevicePrivacy.LedgerRules.Criterion
