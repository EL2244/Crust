import DevicePrivacy.LedgerRules.SortPackLists
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Blocks in txid order. -/
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits List
variable {S : Term → Term → Prop} {lt lt' : Term → Term → Bool} {P : Par}
abbrev srtB (lt : Term → Term → Bool) (P : Par) (b : Blk Term) : Blk Term := Doc.sortOn lt (kP (symOps lt) P) b
theorem srtB_perm (b) : (srtB lt P b).Perm b := mergeSort_perm ..
theorem pr_kP {a b} : PR (C2 S) (kP (symOps lt) P a) (kP (symOps lt') P b) ↔ LR (ER (C2 S)) a b := pr_set.trans (pr_dl.trans (by simp only [pr_kS]))
theorem kP_inj {a b} (e : kP (symOps lt) P a = kP (symOps lt) P b) : a = b := (map_inj_right fun _ _ => kS_inj).1 (dlist_inj (Doc.set.inj e))
def BSrt (lt : Term → Term → Bool) (P : Par) (b : Blk Term) : Prop :=
  b.Pairwise fun x y => (Doc.cmp lt (kP (symOps lt) P x) (kP (symOps lt) P y) != .gt) = true
theorem bsrt_sort (t : StrictTotal lt) (l) : BSrt lt P (srtB lt P l) := sort_sorted t _ l
theorem BSrt.lr (o : OrdPair lt lt' (C2 S)) {k m} (h : LR (LR (ER (C2 S))) k m) (a : BSrt lt P k) : BSrt lt' P m := by
  unfold BSrt at a ⊢; rw [pairwise_iff_getElem] at a ⊢
  intro i j x y l
  rw [← cmp_pr o (pr_kP.2 (h.2 i _ _ (getElem?_eq_getElem (h.1 ▸ x)) (getElem?_eq_getElem x)))
    (pr_kP.2 (h.2 j _ _ (getElem?_eq_getElem (h.1 ▸ y)) (getElem?_eq_getElem y)))]
  exact a i j _ _ l
theorem BSrt.eq (t : StrictTotal lt) {k m} (a : BSrt lt P k) (b : BSrt lt P m) (p : k.Perm m) : k = m := by
  have := sort_perm_eq t (f := kP (symOps lt) P) (fun _ _ => kP_inj) p
  rwa [Doc.sortOn, Doc.sortOn, mergeSort_of_pairwise a, mergeSort_of_pairwise b] at this
theorem srtB_lr (t0 : StrictTotal lt) (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S)) {k k'} (h : LR (LR (ER (C2 S))) k k') :
    LR (LR (ER (C2 S))) (srtB lt P k) (srtB lt' P k') := by
  obtain ⟨m, u, v⟩ := lr_permL (srtB_perm (lt := lt) (P := P) k).symm h
  exact ((bsrt_sort t0 k).lr o u).eq t (bsrt_sort t k') (v.trans (srtB_perm k').symm) ▸ u
theorem pr_dBlk {Q : Term → Term → Prop} {a b : Blk Term} : PR Q (dBlk a) (dBlk b) ↔ LR (LR (ER Q)) a b := pr_set.trans pr_blk
theorem dp_dBlk {Q : Term → Term → Prop} {a b c d : Blk Term} (p : a.Perm b) (h : LR (fun x y => DP Q (dPack x) (dPack y)) b c) (q : d.Perm c) : DP Q (dBlk a) (dBlk d) := by
  obtain ⟨m, u, v⟩ := lr_permL p.symm h
  exact .set (dp_dl u) ((v.trans q.symm).map _)
theorem BSrt.pr (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S)) {b b'} (a : BSrt lt P b) (a' : BSrt lt' P b') (k : ∀ x ∈ b, KSrt lt P x) (k' : ∀ x ∈ b', KSrt lt' P x)
    (h : PR (C2 S) ((dBlk b).wire lt) ((dBlk b').wire lt')) : PR (C2 S) (dl dPack b) (dl dPack b') := by
  obtain ⟨m, u, v⟩ := unwireL h
  have u : LR (LR (ER (C2 S))) b m := u.mono fun x p y q e => pr_pack.1 ((k x p).pr t o (k' y (v.subset q)) e)
  exact (a.lr o u).eq t a' v ▸ pr_blk.2 u
theorem pr_fn (u : BiU S) {a a' : Doc Term} (x : PR (C2 S) a a') : ∀ {b'}, PR (C2 S) a b' → a' = b' := by
  induction x with
  | w r => intro _ y; cases y with | w s => rw [(u _ _ _ _ r s).1 rfl]
  | n | nil => intro _ y; cases y; rfl
  | cons _ _ i j => intro _ y; cases y with | cons s t => rw [i s, j t]
  | set _ i => intro _ y; cases y with | set s => rw [i s]
/-- packs that are tied or sorted, in blocks that match as sets -/
theorem blk_pins (u : BiU S) (t0 : StrictTotal lt) (t : StrictTotal lt') (o : OrdPair lt lt' (C2 S)) {b b' : Blk Term}
    (k : LR (fun x y => PR (C2 S) (dPack x) (dPack y) ∨ KSrt lt P x ∧ KSrt lt' P y) b b')
    (h : PR (C2 S) ((dBlk (srtB lt P b)).wire lt) ((dBlk (srtB lt' P b')).wire lt')) : PR (C2 S) (dl dPack (srtB lt P b)) (dl dPack (srtB lt' P b')) := by
  obtain ⟨m0, x0, y0⟩ := unwireL h; obtain ⟨m, x, y⟩ := lr_permL (srtB_perm b) x0
  replace y := (y.trans y0).trans (srtB_perm b')
  let Rw (a : Pack Term) (d : Doc Term) := PR (C2 S) ((dPack a).wire lt) d
  let W (a : Pack Term) := (dPack a).wire lt'
  have key : ∀ {b b'}, LR (fun x y => PR (C2 S) (dPack x) (dPack y) ∨ KSrt lt P x ∧ KSrt lt' P y) b b' → ∀ A A' : Blk Term, (∀ x ∈ A, KSrt lt P x) → (∀ x ∈ A', KSrt lt' P x) →
      ∀ D, LR Rw (b ++ A) D → D.Perm ((b' ++ A').map W) → ∃ m, LR (LR (ER (C2 S))) (b ++ A) m ∧ m.Perm (b' ++ A') := fun k => by
    refine k.ind (M := fun b b' => ∀ A A' : Blk Term, (∀ x ∈ A, KSrt lt P x) → (∀ x ∈ A', KSrt lt' P x) →
      ∀ D, LR Rw (b ++ A) D → D.Perm ((b' ++ A').map W) → ∃ m, LR (LR (ER (C2 S))) (b ++ A) m ∧ m.Perm (b' ++ A')) (fun A A' s s' D x y => ?_) fun a a' l l' r _ i A A' s s' D x y => ?_
    · obtain ⟨m, v, z⟩ := lr_permL (Q := fun d c => d = W c) y.symm (l := A') ⟨by simp, fun k _ _ s t => Option.some.inj (s.symm.trans (by simp [t]))⟩
      refine ⟨m, ⟨x.1.trans v.1, fun j c c' e e' => ?_⟩, z⟩
      obtain ⟨d, f, g⟩ := x.get e; cases v.2 j d c' f e'
      exact pr_pack.1 ((s c (mem_of_getElem? e)).pr t o (s' c' (z.subset (mem_of_getElem? e'))) g)
    · rcases r with r | r
      · cases D with | nil => exact nomatch x.1 | cons d D =>
        cases pr_fn u (lr_cons.1 x).1 (wire_pr t o (dp_pack (pr_pack.1 r)))
        obtain ⟨m, v, z⟩ := i A A' s s' D (lr_cons.1 x).2 y.cons_inv
        exact ⟨a' :: m, lr_cons.2 ⟨pr_pack.1 r, v⟩, z.cons _⟩
      · obtain ⟨D', x', y'⟩ := lr_permL (perm_middle (a := a) (l₁ := l) (l₂ := A)).symm x
        obtain ⟨m, v, z⟩ := i (a :: A) (a' :: A') (forall_mem_cons.2 ⟨r.1, s⟩) (forall_mem_cons.2 ⟨r.2, s'⟩) D' x' ((y'.trans y).trans (perm_middle.symm.map _))
        obtain ⟨m', v', z'⟩ := lr_permL perm_middle v
        exact ⟨m', v', (z'.trans z).trans perm_middle⟩
  obtain ⟨n, v, z⟩ := key k [] [] nofun nofun (m.map W) (by simpa using x.map (f := id) (g := W) (S := Rw) fun _ _ => id) (by simpa using y.map W)
  rw [append_nil] at v z
  rw [srtB, srtB, ← sort_perm_eq t (f := kP (symOps lt') P) (fun _ _ => kP_inj) z]
  exact pr_blk.2 (srtB_lr t0 t o v)
abbrev bodL (b : Blk Term) : List (List (Body Term)) := (b.map (·.map (·.1))).filter (· != [])
/-- the order of bodies in a sorted block does not read the anchors -/
theorem BSrt.bodies (t : StrictTotal lt) {b b'} (a : BSrt lt P b) (a' : BSrt lt P b') (n : (b'.flatten.map (·.1.m (symOps lt) P)).Nodup)
    (p : (bodL b).Perm (bodL b')) : b.flatten.map (·.1) = b'.flatten.map (·.1) := by
  have f : ∀ b : Blk Term, b.flatten.map (·.1) = (bodL b).flatten := fun b => by
    rw [map_flatten, bodL]; generalize b.map _ = l; induction l with | nil => rfl | cons x _ i => cases x <;> simp [i]
  let R (x y : List (Body Term)) : Prop := ∀ u ∈ x.head?, ∀ v ∈ y.head?, lt (v.m (symOps lt) P) (u.m (symOps lt) P) = false
  have s : ∀ {b}, BSrt lt P b → (bodL b).Pairwise R := fun a => (pairwise_map.2 (a.imp fun {x y} h u mu v mv => by
    cases x; cases mu; cases y; cases mv; cases mu; cases mv
    cases e : lt _ _; rfl
    have := Bool.eq_false_iff.2 fun z => Bool.false_ne_true ((t.1 _).symm.trans (t.2.1 _ _ _ e z))
    simp [kP, kS, Doc.bag, Doc.list, Doc.cmp, e, this, Ordering.then] at h)).filter _
  rw [f, f, p.eq_of_pairwise (fun x y mx my u v => ?_) (s a) (s a')]
  have n : ((bodL b').flatten.map (·.m (symOps lt) P)).Nodup := by rw [← f, map_map]; exact n
  replace mx := p.subset mx
  have ne : ∀ {x}, x ∈ bodL b' → ∃ c r, x = c :: r := fun {x} m => by cases x; cases (mem_filter.1 m).2; exact ⟨_, _, rfl⟩
  obtain ⟨c, r, rfl⟩ := ne mx; obtain ⟨d, r', rfl⟩ := ne my
  have e : c.m (symOps lt) P = d.m (symOps lt) P := by
    rcases t.2.2 (c.m (symOps lt) P) (d.m (symOps lt) P) with e | e | e
    · exact e
    · cases (v _ rfl _ rfl).symm.trans e
    · cases (u _ rfl _ rfl).symm.trans e
  refine Classical.byContradiction fun z => ?_
  rw [map_flatten] at n
  have := pairwise_map.1 (pairwise_flatten.1 n).2
  obtain ⟨i, hi, ei⟩ := getElem_of_mem mx; obtain ⟨j, hj, ej⟩ := getElem_of_mem my
  rcases Nat.lt_trichotomy i j with l | rfl | l
  · have := pairwise_iff_getElem.1 this i j hi hj l; rw [ei, ej] at this; exact this _ (.head _) _ (.head _) e
  · exact z (ei.symm.trans ej)
  · have := pairwise_iff_getElem.1 this j i hj hi l; rw [ei, ej] at this; exact this _ (.head _) _ (.head _) e.symm
end DevicePrivacy.LedgerRules.Criterion
