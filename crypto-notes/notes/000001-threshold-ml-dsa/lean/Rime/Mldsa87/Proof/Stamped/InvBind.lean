import Rime.Mldsa87.Proof.Stamped.InvKeep
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {G : Group (Gs ρ W)} {s : State ρ W}
theorem Planned.fields {i a c} {K K' : Kept ρ W} (p : Planned G i a c K K') : K'.book.cells = K.book.cells ∧
    K'.book.stamps = K.book.stamps ∧ K'.book.made = K.book.made ∧ K'.book.pads = K.book.pads ∧ K'.met = K.met ∧
    K'.sent = K.sent ∧ K'.opened = K.opened ∧ K'.signed = K.signed ∧ K.log ⊆ K'.log ∧ K.seen ⊆ K'.seen ∧
    K.book.plans ⊆ K'.book.plans := by
  rcases p with rfl | ⟨-, sl, tr, D, -, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m),
      List.subset_append_right .., List.subset_cons_self ..⟩
theorem Planned.mem {i a c P} {K K' : Kept ρ W} (p : Planned G i a c K K') (m : P ∈ K'.book.plans) : P ∈ K.book.plans ∨
    K.book.Opens i a ∧ Slots K.book i a c.cms P.slot ∧ P.n = a.n ∧ P.S = a.S ∧ P.batch = c ∧ K' = K.planned G P := by
  rcases p with rfl | ⟨o, sl, tr, D, t, rfl⟩
  · exact .inl m
  · exact (List.mem_cons.1 m).symm.imp_right fun e => by subst e; exact ⟨o, t, rfl, rfl, rfl, rfl⟩
theorem Under.bind' (h : Under G s) {i l a c K₁} {b : Tok ρ W} (x : (s.links (i, l)).other = some (a, none)) (hc : c.cms i = a.cm)
    (p : Planned G i a c s.kept K₁) (bn : b.n = a.n) (bS : b.S = a.S) (bc : b.cm = a.cm) :
    Under G ⟨s.base, update s.links (i, l) { s.links (i, l) with other := some (b, some c) }, K₁.shows G.gid i b c⟩ := by
  obtain ⟨t1, t2, t3, t4, t5, -⟩ := h.link i l a none x
  obtain ⟨f1, f2, f3, f4, f5, -, f7, f8, f9, f10, f11⟩ := p.fields
  have np : s.kept.book.pads b.n = none := by
    rw [← Option.not_isSome_iff_eq_none, bn]; exact fun q => t5 rfl (h.pads _ q)
  have mk : (K₁.shows G.gid i b c).book.made = s.kept.book.made := f3
  have op : (K₁.shows G.gid i b c).opened = (i, b, c) :: s.kept.opened := congrArg _ f7
  have pd : (K₁.shows G.gid i b c).book.pads = update s.kept.book.pads b.n (some b.pad) := congrArg (update · _ _) f4
  have sg : (K₁.shows G.gid i b c).signed = s.kept.signed := f8
  have listed : ∀ P ∈ K₁.book.plans, ∀ j ∈ P.S.1, ∀ n, P.slot j = .inl n → (n, j, P.batch.cms j) ∈ s.kept.book.made := by
    intro P m j hj n q
    rcases p.mem m with m | ⟨-, ⟨s1, s2⟩, -, e2, e3, -⟩
    · obtain ⟨-, -, _, _, -, -, -, -, -, r⟩ := h.plans P m; exact (r j hj).1 n q
    · by_cases e : j = i
      · subst e; obtain rfl : a.n = n := Sum.inl.inj (s1.symm.trans q); rw [e3, hc]; exact t1
      · have := s2 j (e2 ▸ hj) e; rw [q] at this; rw [e3]; exact find_some this.symm
  refine ⟨fun i₁ l₁ a₁ c₁ y => ?_, mk ▸ h.madeOnce, fun n j d y => ?_, ?_, fun i₁ a₁ c₁ y => ?_, fun n y => ?_, fun q v y => ?_, ?_,
    fun P m => ?_, fun z D y => ?_, fun P m z y => ?_, sg ▸ h.signedOnce, fun i₁ a₁ c₁ e y => ?_, sg ▸ h.bind⟩
  · rw [mk, op, sg]
    rcases other_update y with ⟨e', y⟩ | ⟨e', y⟩
    · obtain ⟨rfl, rfl⟩ : b = a₁ ∧ some c = c₁ := by simpa using y
      obtain ⟨rfl, rfl⟩ : i₁ = i ∧ l₁ = l := by simpa using e'
      refine ⟨bn ▸ bc ▸ t1, bS ▸ t2, fun i' l' a' c' z q => ?_, bn ▸ t4, nofun, fun c' q => ?_⟩
      · rcases other_update z with ⟨e', -⟩ | ⟨-, z⟩
        exacts [e', t3 _ _ _ _ z (q.trans bn)]
      · obtain rfl : c = c' := by simpa using q
        exact List.mem_cons_self ..
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.link i₁ l₁ a₁ c₁ y
      have ne : a₁.n ≠ b.n := fun q => e' (t3 _ _ _ _ y (q.trans bn))
      refine ⟨a1, a2, fun i' l' a' c' z q => ?_, a4, fun q m => ?_, fun c' q => List.mem_cons_of_mem _ (a6 c' q)⟩
      · rcases other_update z with ⟨-, z⟩ | ⟨-, z⟩
        · obtain ⟨rfl, -⟩ : b = a' ∧ some c = c' := by simpa using z
          exact (ne q.symm).elim
        · exact a3 _ _ _ _ z q
      · exact (List.mem_cons.1 m).elim ne (a5 q)
  · obtain ⟨a1, a2, a3⟩ := h.made n j d (mk ▸ y)
    exact ⟨a1, a2, f9 a3⟩
  · rw [op]; exact List.nodup_cons.2 ⟨(show b.n ∉ _ from bn ▸ t5 rfl), h.openedOnce⟩
  · rw [mk, pd]
    rcases List.mem_cons.1 (op ▸ y) with q | y
    · obtain ⟨rfl, rfl, rfl⟩ : i₁ = i ∧ a₁ = b ∧ c₁ = c := by simpa using q
      exact ⟨bn ▸ bc ▸ t1, bS ▸ t2, hc.trans bc.symm, update_self ..⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h.opened i₁ a₁ c₁ y
      exact ⟨a1, a2, a3, (update_of_ne (fun q => by rw [q, np] at a4; cases a4) _ _).trans a4⟩
  · rw [op]; rw [pd] at y
    by_cases e : n = b.n
    exacts [e ▸ List.mem_cons_self .., List.mem_cons_of_mem _ (h.pads n (by rwa [update_of_ne e] at y))]
  · rw [op]
    replace y : update K₁.book.cells ((G.gid, i), b.sd) (some (b.cm, b.pad)) q = some v := y
    by_cases e : q = ((G.gid, i), b.sd)
    · subst e; rw [update_self] at y
      exact ⟨i, b, c, List.mem_cons_self .., rfl, (Option.some.inj y).symm⟩
    · rw [update_of_ne e, f1] at y
      obtain ⟨i₁, a₁, c₁, a1, a2⟩ := h.cells q v y
      exact ⟨i₁, a₁, c₁, List.mem_cons_of_mem _ a1, a2⟩
  · rcases p with rfl | ⟨o, sl, tr, D, -, rfl⟩
    exacts [h.plansOnce, List.nodup_cons.2 ⟨o.2, h.plansOnce⟩]
  · rw [mk, op]
    rcases p.mem m with m' | ⟨o, ⟨s1, s2⟩, e1, e2, e3, e4⟩
    · obtain ⟨a1, a2, j, a', a3, a4, a5, a6, a7, a8⟩ := h.plans P m'
      exact ⟨f9 a1, f9 a2, j, a', List.mem_cons_of_mem _ a3, a4, a5, a6, a7, fun j' hj => ⟨(a8 j' hj).1, fun r =>
        ⟨f10 ((a8 j' hj).2 r).1, fun mt => ((a8 j' hj).2 r).2 (f5 ▸ mt)⟩⟩⟩
    · refine ⟨e4 ▸ List.mem_cons_self .., e4 ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..), i, b, e3 ▸ List.mem_cons_self ..,
        bn.trans e1.symm, bS.trans e2.symm, e2 ▸ o.1, e1 ▸ s1, fun j hj => ⟨listed P m j hj, fun r => ⟨?_, fun _ => ?_⟩⟩⟩
      · rw [e4]; exact List.mem_append_left _ (List.mem_map_of_mem (by simp [hj, r]))
      · have := s2 j (e2 ▸ hj) fun e => by simp [e, s1] at r
        rw [Sum.getLeft?_eq_none_iff.2 r] at this
        rw [e3]; exact find_none this.symm
  · rcases fold_some (T := K₁.book.stamps) (x := z) (y := D) y with m | y
    · obtain ⟨P, m, -, -, r⟩ := mem_due.1 m; exact ⟨P, m, r⟩
    · obtain ⟨P, m, a1, a2⟩ := h.stamps z D (f2 ▸ y)
      exact ⟨P, f11 m, pd ▸ point_update a1 np, a2⟩
  · refine fold_isSome (T := K₁.book.stamps) (x := z) ?_
    by_cases e : ∃ j ∈ P.S.1, P.slot j = .inl b.n
    · obtain ⟨j, hj, q⟩ := e
      obtain rfl : j = i := (h.seat (listed P m j hj _ q) (bn ▸ t1)).1
      exact .inl ⟨P.D, mem_due.2 ⟨P, m, hj, q, y, rfl⟩⟩
    · have y' : P.point G.gid s.kept.book.pads = some z := by
        rw [pd] at y
        refine (point_congr fun j hj n q => ?_).trans y
        exact (update_of_ne (fun r : n = b.n => e ⟨j, hj, r ▸ q⟩) ..).symm
      rcases p.mem m with m' | ⟨-, ⟨s1, -⟩, -, e2, -⟩
      · exact .inr (f2 ▸ h.due P m' z y')
      · exact (e ⟨i, e2 ▸ t2, bn ▸ s1⟩).elim
  · obtain ⟨a1, a2, a3⟩ := h.signed i₁ a₁ c₁ e (sg ▸ y)
    exact ⟨op ▸ List.mem_cons_of_mem _ a1, f9 a2, a3⟩
theorem Under.stamps_ct (h : Under G s) (D mu : Dig) : ¬ (s.kept.book.stamps (.session D mu)).isSome := fun q => by
  obtain ⟨d, q⟩ := Option.isSome_iff_exists.1 q
  obtain ⟨P, -, a, -⟩ := h.stamps _ d q
  cases (point_known a).2
theorem Under.move (h : Under G s) {i l room l' notes K'} (hi : i ∉ W.C)
    (m : Move G i room (commits s.base.log) (s.links (i, l)) s.kept l' notes K') :
    Under G ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) l', K'⟩ := by
  have same {l' : Link ρ W} (q : ∀ y, l'.other = some y → (s.links (i, l)).other = some y) :
      ∀ x y, (update s.links (i, l) l' x).other = some y → (s.links x).other = some y := fun x y z => by
    rcases other_update z with ⟨e, w⟩ | ⟨-, w⟩
    exacts [e ▸ q y w, w]
  cases m with
  | idle => exact h.weaken (same fun _ => id) (Grows.refl _).lasts rfl (by simp)
  | offer u K' gr => exact h.weaken (same fun _ => id) gr.lasts rfl (by simp)
  | void => exact h.weaken (same fun _ => id) (Grows.refl _).lasts rfl (by simp)
  | drop K' gr => exact h.weaken (same nofun) gr.lasts rfl (by simp)
  | commit u' a K' _ an hS gr => exact (h.commit hi an hS).weaken (fun _ _ => id) gr.lasts (e := []) rfl (by simp)
  | bind a c K₁ sd pad e hc p => exact h.bind' e hc p rfl rfl rfl
  | sign a c e K₁ K' notes x gr lc st la hn =>
    have h₁ := h.weaken (s' := { s with kept := K₁ }) (fun _ _ => id) gr.lasts (e := []) rfl (by simp)
    exact (h₁.sign x (lc.resolve_left (h.stamps_ct _ _)) st hn).weaken (fun _ _ => id) la (e := []) rfl (by simp)
end Rime.Mldsa87.Share
